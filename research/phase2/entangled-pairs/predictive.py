"""Preregistered future-change forecast for fixed pairs of Rule 30 columns."""
import argparse
import json
import math
import random
from pathlib import Path

import numpy as np


ANCHORS = (-240, -209, -175, -144, -111, -79, -48, -17,
           0, 31, 62, 95, 127, 158, 191, 224)
GAPS = (1, 4, 16, 64, 256, 1024, 2048)
LAGS = (1, 2, 4, 8, 16, 32, 64)
SITES = sorted({i + s * d for i in ANCHORS for d in GAPS for s in (-1, 0, 1)})
INDEX = {site: i for i, site in enumerate(SITES)}
PAST = 5
FUTURE = max(GAPS) + 1
NFIT = NVAL = 2048
NTEST = 8192
STARTS = (16384, 22528, 32768)
FAIR_SEED = 0x30_2026_1207


def window(first, length, seed=None):
    """Record the necessary initial cones, with zero outside the retained cone."""
    stop = first + length + FUTURE
    left, right = min(SITES), max(SITES)
    width = right - left + 1
    nbytes = (width + 7) // 8
    offset = stop + 1 - left
    row = (1 << offset if seed is None else
           random.Random(seed).getrandbits(width + 2 * stop + 3))
    mask = (1 << (8 * nbytes)) - 1
    buf = bytearray()
    for t in range(stop):
        if t >= first - PAST:
            bits = (row >> (offset + left)) & mask
            buf.extend(bits.to_bytes(nbytes, "little"))
        row = (row << 1) ^ (row | (row >> 1))
    packed = np.frombuffer(buf, dtype=np.uint8).reshape(-1, nbytes)
    traces = np.unpackbits(packed, bitorder="little", axis=1)
    return traces[:, np.array(SITES) - left].T.copy()


def words(source, stride, phase, first, n):
    i = PAST
    now = source[i:i+n]
    change = now ^ source[i-1:i-1+n]
    earlier = source[i-stride:i-stride+n] ^ source[i-stride-1:i-stride-1+n]
    clocks = ((np.arange(n, dtype=np.int32) + first) % phase).astype(np.uint8)
    return now + 2 * change + 4 * earlier + 8 * clocks


def outcomes(target, lag, n):
    i = PAST + lag
    return target[i:i+n] ^ target[i-1:i-1+n]


def learn(codes, y, size):
    counts = np.bincount(codes, minlength=size)
    ones = np.bincount(codes, weights=y, minlength=size)
    return (2 * ones > counts).astype(np.uint8)


def select(fit, val, firsts):
    winners = []
    for d in GAPS:
        delays = sorted(set([u for u in LAGS if u <= d] + [d, d+1]))
        for direction in (1, -1):
            best = None
            for x in ANCHORS:
                y = x + direction*d
                for stride in (1, 4):
                    for phase in (1, 4):
                        wf = words(fit[INDEX[x]], stride, phase, firsts[0], NFIT)
                        wv = words(val[INDEX[x]], stride, phase, firsts[1], NVAL)
                        for lag in delays:
                            yf = outcomes(fit[INDEX[y]], lag, NFIT)
                            yv = outcomes(val[INDEX[y]], lag, NVAL)
                            tab = learn(wf, yf, 8*phase)
                            base = learn(wf//8, yf, phase)
                            good = int(np.count_nonzero(tab[wv] == yv))
                            simple = int(np.count_nonzero(base[wv//8] == yv))
                            score = (good-simple, good)
                            if best is None or score > best[0]:
                                best = (score, dict(source=x, target=y, gap=d, lag=lag,
                                    stride=stride, phase=phase, table=tab.tolist(),
                                    baseline=base.tolist(), val_correct=good, val_base=simple))
            winners.append(best[1])
    return winners


def evaluate(model, source, target, start, n, rotation=False):
    w = words(source[INDEX[model["source"]]], model["stride"], model["phase"], start, n)
    y = outcomes(target[INDEX[model["target"]]], model["lag"], n)
    pred = np.array(model["table"], dtype=np.uint8)[w]
    base = np.array(model["baseline"], dtype=np.uint8)[w//8]
    hit = int(np.count_nonzero(pred == y))
    out = dict(n=n, correct=hit, base=int(np.count_nonzero(base == y)),
               joint=np.bincount(2*pred+y, minlength=4).tolist())
    if rotation:
        a = np.fft.rfft(pred.astype(float)*2-1)
        b = np.fft.rfft(y.astype(float)*2-1)
        dots = np.rint(np.fft.irfft(a.conj()*b)).astype(int)
        assert dots[0] == 2*hit-n
        # Shift by multiples of four so even the period-four predictor retains its phase.
        out["rotations_as_good_including_observed"] = int(np.count_nonzero(dots[::4] >= dots[0]))
        out["rotations"] = n//4
    return out


def summarize(results):
    return {key: sum(r[key] for r in results) for key in ("n", "correct", "base")}


def run():
    singleton = [window(a,n) for a,n in zip(STARTS, (NFIT,NVAL,NTEST))]
    fair = [window(PAST+3, n, FAIR_SEED+i) for i,n in enumerate((NFIT,NVAL))]
    sm = select(singleton[0], singleton[1], STARTS[:2])
    fm = select(*fair, (PAST+3, PAST+3))
    for m in sm:
        m["test"] = evaluate(m, singleton[2], singleton[2], STARTS[2], NTEST, True)
    calibration = []
    for replicate in range(4):
        a = window(PAST+3, NTEST, FAIR_SEED+2+2*replicate)
        b = window(PAST+3, NTEST, FAIR_SEED+3+2*replicate)
        for m in fm:
            for key,tgt in (("test",a), ("independent",b)):
                m.setdefault(key, []).append(evaluate(m,a,tgt,PAST+3,NTEST))
        x=ANCHORS[0]
        path = a[INDEX[x],PAST:PAST+NTEST]
        calibration.append(int(np.count_nonzero(path == outcomes(a[INDEX[x+1]],1,NTEST))))
    for m in fm:
        m["test_total"] = summarize(m["test"])
        m["independent_total"] = summarize(m["independent"])
        hit = m["independent_total"]["correct"]
        n = m["independent_total"]["n"]
        # One-sided union bound over 14 prespecified held-out selections; only for the independent null.
        m["independent_family_hoeffding"] = min(1, len(fm)*math.exp(-2*n*max(0,hit/n-.5)**2))
    return dict(anchors=ANCHORS, gaps=GAPS, fixed_control_east_1=calibration,
                fit=NFIT, validation=NVAL, holdout=NTEST, starts=STARTS,
                singleton=sm, fair=fm)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(run(), separators=(",",":"))+"\n",encoding="utf-8")
