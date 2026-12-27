"""Render the research overlay on the exact S65 kit source, using integer certificates."""
from hashlib import sha256
from pathlib import Path
import sys

from check import WAVE, edge, phases, tables, require
from price import dictionary

HERE = Path(__file__).resolve().parent


def base():
    patch = HERE.parent / 's65/assembly/kit/s65-kit.patch'
    part = next(p for p in patch.read_text().split('diff --git ')
                if 'Rule30BulkLowerDensity.lean b' in p[:200])
    text = ''.join(r[1:] for r in part.splitlines(True)
                   if r.startswith('+') and not r.startswith('+++'))
    require(sha256(text.encode()).hexdigest() ==
            '2ff970a3b7443727723c4cdac53a360f61432a597d0613baa769170be5f551d1', 'base changed')
    return text


def table(name, v, bits):
    require(max(v) < 1 << bits and min(v) >= 0, 'packing overflow')
    out = f'private def {name} : Nat → Nat\n'
    for i in range(0, len(v), 1024):
        x = sum(t << (bits*j) for j, t in enumerate(v[i:i+1024]))
        out += f'  | {i//1024} => 0x{x:x}\n'
    return out + '  | _ => 0'


def search(name, chunks):
    """Balanced literal lookup. All indices occurring in a patch are in range."""
    def branch(offset, vals):
        if len(vals) == 1:
            return hex(vals[0])
        n = len(vals)//2
        left, right = branch(offset, vals[:n]), branch(offset+n, vals[n:])
        return f'(if i < {offset+n} then {left} else {right})'

    return f'private def {name} (i : Nat) : Nat :=\n  {branch(0, chunks)}'


def fast_tables(name, values, bits):
    if len(values) <= 1024:
        return table(name, values, bits)
    require(min(values) >= 0 and max(values) < 1 << bits, 'packing overflow')
    chunks = [sum(v << (bits*j) for j, v in enumerate(values[i:i+1024]))
              for i in range(0, len(values), 1024)]
    return search(name, chunks)


def blocks(f, n):
    width = min(512, n)
    names = []
    lines = []
    for i in range(0, n, width):
        name = f'{f}_at_{i}'
        names.append(name)
        lines.append(f'private theorem {name} : RangeOK {f} {i} {width} := by decide +kernel')
    while len(names) > 1:
        names = [f'(joinOK {x} {y} rfl)' for x, y in zip(names[::2], names[1::2])]
    return '\n'.join(lines) + f'\n\nprivate theorem {f}_ok : ∀ j : Fin {n}, {f} j.val := allOK {names[0]}'


def render(linear=False, caps_only=False):
    lookup = table if linear else fast_tables
    src = base()
    raw = (HERE/'Caps.lean.in').read_text() + "\n"
    if caps_only:
        # The four stability bounds and the attaining wave stand on their own.
        raw = raw[:raw.index('-- TABLE vertical')] + raw[raw.index('-- TABLE vert5'):]
        raw = raw[:raw.index('/-- Number of windows')] + raw[raw.index('/-- The wave with nine'):]
        raw = raw[:raw.index('-- E3 INSERT AFTER PAIRS')]+ '-- E3 INSERT AFTER PAIRS\n'
    for c in ([5, 7, 8, 9] if caps_only else [5, 7, 8, 9, 'both']):
        if c == 'both':
            _, _, *v = map(int, (HERE/'nine.txt').read_text().split())
            w, good = 16, dictionary()
            parts = [('vertical', v[:65536], 12), ('horizontal', v[65536:], 13)]
        else:
            _, _, a, b = tables(c)
            w, good = WAVE[c][0], phases(c)
            bits = max(max(a), max(b)).bit_length()
            parts = [(f'vert{c}', a, bits), (f'horiz{c}', b, bits)]
        for name, values, bits in parts:
            raw = raw.replace(f'-- TABLE {name}\n', lookup(name, values, bits)+'\n')
        mask = sum(1 << edge(r, s) for r, s in good)
        if w == 16 and not linear:
            chunks = [(mask >> (8192*j)) % (1 << 8192) for j in range(32)]
            code = search('maskData', chunks).replace('private def maskData', 'def nineWaveMask')
            start = raw.index('/-- A unit for each patch')
            end = raw.index('/-- A credit of 2160', start)
            raw = raw[:start] + code + '''\n\n/-- A unit for each patch outside the two waves. -/
def outsideBoth (r s : Nat) : Nat :=
  let index := 4 * r + 2 * (s >>> 15) + s % 2
  if (nineWaveMask (index / 8192)).testBit (index % 8192) then 0 else 1

''' + raw[end:]
        else:
            raw = raw.replace(f'@mask{w}@', hex(mask))
        raw = raw.replace(f'-- CHECK valid{c}\n', blocks(f'valid{c}', 2**w)+'\n')
    first, tail = raw.split('-- E3 INSERT AFTER WAVES\n')
    waves, pairs = tail.split('-- E3 INSERT AFTER PAIRS\n')
    i = src.index('/-- Integer potentials on patches')
    j = src.index('/-- No `L` adjacent zeros', i)
    src = src[:i] + first + src[j:]
    for where, text in [('/-! ### West of two', waves), ('/-! ### Inside a settled', pairs)]:
        i = src.index(where)
        src = src[:i] + text + src[i:]
    return src


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--linear', action='store_true', help='original table lookup')
    parser.add_argument('--caps-only', action='store_true', help='omit the unconditional price law')
    args = parser.parse_args()
    sys.stdout.write(render(args.linear, args.caps_only))
