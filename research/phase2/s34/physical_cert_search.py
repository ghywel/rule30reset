"""Recover the two compact width-16 certificates and the short one-hole cover.

Run either 'substrings' or 'holes' as the single argument. The substring pass
scans every contiguous restriction of the six S34 calendars, allowing up to
five extra east sites. The hole pass tests local windows of at most thirteen
sites in decreasing target bands 45 through 27. Every reported positive
checks all cyclic components for a rigid *adjacent* pair.
"""
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "modulus-two"))
from claudeM5_two_certs import permit
from survivor_extensions import extend
from survivor_frames import calendars
from survivor_joint_replay import components, edges_for, half_states, rigid_columns


def spin(word):
    return tuple(2 if bit == 2 else 1 - bit for bit in word)


def normalize(word):
    return min(word, spin(word))


def rigid_pairs(width, nodes, masks):
    edges = edges_for(width, nodes, masks)
    for part in components(edges):
        cols = set(rigid_columns(nodes, edges, part, width))
        if not any(j+1 in cols for j in cols):
            return False
    return True


def padded_rigid(word, padding):
    width = len(word)
    cut = width // 2
    left, right = half_states(word[:cut]), half_states(word[cut:])
    nodes = [(p, a + (b << cut) + (extra << width)) for p in range(2)
             for a in left[p] for b in right[p] for extra in range(1 << padding)]
    masks = [permit(word,p) | (((1 << padding)-1) << width) for p in range(2)]
    return rigid_pairs(width+padding, nodes, masks)


def substrings():
    full = calendars()[23]
    for width in range(4, 24):
        words = defaultdict(list)
        for i, calendar in enumerate(full):
            for j in range(24-width):
                word = calendar[j:j+width]
                words[normalize(word)].append((i, j, word[0]))
        for word, sites in words.items():
            # A surviving physical component cannot have a rigid adjacent pair.
            # This pretest only skips cases whose graph has such an obstruction
            # to the stronger free-strip certificate.
            earliest = extend(word, "east", 5)
            if earliest is None:
                continue
            for padding in range(earliest, 6):
                if padded_rigid(word, padding):
                    print(width, "".join(map(str,word)), padding, sites)
                    break


@cache
def hole_rigid(word):
    middle = word.index(2)
    left = half_states(word[:middle])
    right = half_states(word[middle+1:])
    nodes = [(p, a + (bit << middle) + (b << (middle+1))) for p in range(2)
             for a in left[p] for b in right[p] for bit in range(2)]
    masks = [permit(word,p) | (1 << middle) for p in range(2)]
    return rigid_pairs(len(word), nodes, masks)


def windows(word, length):
    mid = word.index(2)
    for j in range(max(0, mid-length+2), min(mid, len(word)-length+1)):
        yield normalize(word[j:j+length])


def contains_forced_east(word):
    prefix = (0,)*7 + (1,) + (0,)*7
    return any(normalize(word[j:j+15]) == prefix for j in range(len(word)-15))


def holes():
    menus = {n: tuple(w for w in menu if not contains_forced_east(w))
             for n, menu in calendars().items()}
    active = set()
    for width in range(45, 26, -1):
        cases = {normalize(left+(2,)+right) for n in range(width-23, 23)
                 for left in menus[n] for east in menus[width-n-1]
                 for right in (east, spin(east))}
        pending = {w for w in cases if not any(short in active for length in range(3,14)
                                               for short in windows(w,length))}
        added = set()
        for length in range(3,14):
            hits = defaultdict(set)
            for word in pending:
                for short in windows(word,length):
                    hits[short].add(word)
            for short, matched in sorted(hits.items(), key=lambda pair: (-len(pair[1]),pair[0])):
                if pending.intersection(matched) and hole_rigid(short):
                    pending.difference_update(matched)
                    active.add(short)
                    added.add(short)
            if not pending:
                break
        print(width, len(cases), len(pending),
              sorted("".join(map(str,v)) for v in added), flush=True)


if __name__ == "__main__":
    {"substrings": substrings, "holes": holes}[sys.argv[1]]()
