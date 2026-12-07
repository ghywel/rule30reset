"""Read two endpoint bits per line, west then east; predict the next eastern bit."""
import argparse
import gzip
from pathlib import Path
import sys


class StripForecast:
    """Use only endpoint observations. None means there is no forecast yet."""

    def __init__(self, gap, memory=11, candidates=False, black_only=None):
        if gap < 1:
            raise ValueError("gap must be positive")
        self.gap = gap
        self.mask = (1 << gap) - 2
        self.interior = 0 if gap == 1 else None
        if black_only not in (None, "certain", "majority"):
            raise ValueError("black-only policy must be certain or majority")
        self.black_only = black_only
        self.candidates = range(0, 1 << gap, 2) if (candidates or black_only) and gap > 1 else None
        self.previous = None
        self.west_during_black = []
        self.history = self.length = 0
        self.required_east = None
        self.memory = memory
        if black_only:
            return
        if memory == 11:
            self.table = gzip.decompress(Path(__file__).with_name("predictive-adjacent-table11.bin.gz").read_bytes())
        elif memory == 5:
            self.table = Path(__file__).with_name("predictive-adjacent-table.bin").read_bytes()
        else:
            raise ValueError("available memory lengths are 5 and 11")
        if len(self.table) != 4**memory:
            raise ValueError("incomplete adjacent majority table")

    def _known(self, west, east):
        if self.required_east is not None and east != self.required_east:
            raise ValueError("endpoint stream violates a determined Rule 30 update")
        row = self.interior | west | (east << self.gap)
        neighbour = (row >> (self.gap - 1)) & 1
        self.interior = ((row << 1) ^ (row | (row >> 1))) & self.mask
        self.required_east = 1-neighbour if east else None
        if self.black_only:
            return self.required_east
        self.history = (4*self.history + 2*neighbour + east) & (len(self.table)-1)
        self.length += 1
        if self.required_east is not None or self.length < self.memory:
            return self.required_east
        code = self.table[self.history]
        if code == 0:
            raise ValueError("impossible adjacent history")
        return int(code == 2)  # The exact table codes a tie as 3. Predict white in a tie.

    def _filter(self, west, east):
        if self.previous is not None:
            old_west, old_east = self.previous
            edges = old_west | (old_east << self.gap)
            survivors = set()
            for interior in self.candidates:
                neighbour = (interior >> (self.gap-1)) & 1
                if old_east and east == neighbour:
                    continue
                row = interior | edges
                survivors.add(((row << 1) ^ (row | (row >> 1))) & self.mask)
            if not survivors:
                raise ValueError("endpoint stream is inconsistent with every interior")
            if len(survivors) == 1:
                self.interior = survivors.pop()
                self.candidates = None
                return self._known(west, east)
            self.candidates = survivors
        self.previous = west, east
        if not self.black_only or not east:
            return None
        if isinstance(self.candidates, range):
            # At the first observation half the interiors give each next bit.
            return 0 if self.black_only == "majority" else None
        black_votes = sum(1 - ((v >> (self.gap-1)) & 1) for v in self.candidates)
        total = len(self.candidates)
        if self.black_only == "certain" and 0 < black_votes < total:
            return None
        return int(2*black_votes > total)

    def observe(self, west, east):
        if west not in (0, 1) or east not in (0, 1):
            raise ValueError("endpoint colours must be 0 or 1")
        if self.interior is not None:
            return self._known(west, east)
        if self.candidates is not None:
            return self._filter(west, east)
        if not east:
            self.west_during_black.clear()
            return None
        self.west_during_black.append(west)
        if len(self.west_during_black) < self.gap:
            return None
        # At the first tick of the run, the last interior cell is white.
        self.interior = sum(1 << i for i in range(1,self.gap) if (self.gap-i) % 2 == 0)
        result = None
        for observed in self.west_during_black:
            result = self._known(observed, 1)
        self.west_during_black.clear()
        return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("gap", type=int)
    ap.add_argument("--memory", type=int, choices=(5,11), default=11)
    ap.add_argument("--candidates", action="store_true",
                    help="start with every possible interior (2^(gap-1) states) and filter until unique")
    ap.add_argument("--black-only", choices=("certain", "majority"),
                    help="predict only on black eastern ticks, using all candidates; certain abstains on disagreement")
    args = ap.parse_args()
    decoder = StripForecast(args.gap, args.memory, candidates=args.candidates, black_only=args.black_only)
    for line in sys.stdin:
        fields = line.split()
        if fields:
            if len(fields) != 2:
                raise ValueError("expected WEST EAST, one tick per line")
            prediction = decoder.observe(*map(int,fields))
            print("?" if prediction is None else prediction)
