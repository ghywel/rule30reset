#!/usr/bin/env python3
"""claudeCloud_toy_summary.py OUTDIR

Reads the outputs of claudeCloud_toy_run.sh and prints one JSON summary: class totals per family,
the rules that are both rich and slaved, and the checks named in the registration (K129).
"""
import sys, csv, glob, json, collections, os

PERM = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

def read(pattern):
    rows, counts = [], collections.Counter()
    for fn in sorted(glob.glob(pattern)):
        with open(fn) as f:
            head = None
            for line in f:
                parts = line.rstrip('\n').split('\t')
                if parts[0] == '#count':
                    counts[tuple(parts[2:6])] += int(parts[6])
                elif parts[0] == 'fam':
                    head = parts
                else:
                    rows.append(dict(zip(head, parts)))
    return rows, counts

def cls(r):
    if int(r['per']) > 0: return 'periodic'
    rich = 2 * int(r['words']) >= int(r['wordmax'])
    if int(r['slaveL']) > 0: return 'slaved-rich' if rich else 'slaved-sparse'
    return 'rich' if rich else 'sparse'

def s3_to_p3(code):
    a = [int(ch) for ch in code[:3]]; k = [0, int(code[3]), int(code[4])]
    out = ''
    for c in range(3):
        for r in range(3):
            out += str(PERM.index(tuple((a[c] * (l + r) + k[c]) % 3 for l in range(3))))
    return out

def totals(counts):
    t = collections.Counter()
    for (kind, sym, west, c), n in counts.items(): t[c] += n
    return dict(t)

def table(counts):
    return [{'kind': k[0], 'mirror': k[1], 'west': k[2], 'class': k[3], 'rules': n} for k, n in sorted(counts.items())]

def main(out):
    S = {}
    for fam, pat in (('E8', 'E8.tsv'), ('X4', 'X4.tsv'), ('S3', 'S3.tsv'), ('Q5', 'Q5.tsv'), ('L3', 'L3.part?.tsv')):
        rows, counts = read(os.path.join(out, pat))
        S[fam] = {'rules': len(rows), 'totals': totals(counts), 'table': table(counts),
                  'slaved_rich': [{'code': r['code'], 'mirror': r['sym'], 'two_sided': r['rperm'], 'linear': r['linear'],
                                   'window': [int(r['slaveA']), int(r['slaveB'])]} for r in rows if cls(r) == 'slaved-rich']}
        if fam in ('S3', 'Q5'):
            S[fam]['periodic'] = sum(int(r['per']) > 0 for r in rows)
            S[fam]['pair_periodic'] = sum(int(r['pairper']) > 0 for r in rows)
            S[fam]['windows'] = dict(collections.Counter('%s,%s' % (r['slaveA'], r['slaveB']) for r in rows))
            S[fam]['rich'] = sum(2 * int(r['words']) >= int(r['wordmax']) for r in rows)
            S[fam]['rich_nonlinear'] = sum(2 * int(r['words']) >= int(r['wordmax']) and r['linear'] == '0' for r in rows)
            S[fam]['words_rich_min_max'] = [min([int(r['words']) for r in rows if 2 * int(r['words']) >= int(r['wordmax'])] or [0]),
                                            max([int(r['words']) for r in rows if 2 * int(r['words']) >= int(r['wordmax'])] or [0])]
            S[fam]['density_rich_min_max'] = [min([float(r['dens']) for r in rows if 2 * int(r['words']) >= int(r['wordmax'])] or [0]),
                                              max([float(r['dens']) for r in rows if 2 * int(r['words']) >= int(r['wordmax'])] or [0])]
        if fam == 'E8':
            r30 = [r for r in rows if r['code'] == '30'][0]
            S['rule30'] = {k: r30[k] for k in ('per', 'dens', 'quiet', 'words', 'wordmax', 'slaveL', 'H')}
        if fam == 'S3': s3rows = rows
    s3_rich_codes = set(s3_to_p3(r['code']) for r in s3rows if cls(r) == 'slaved-rich')
    rows, counts = read(os.path.join(out, 'X5.part?.tsv'))
    S['X5'] = {'rules': sum(counts.values()), 'totals': totals(counts), 'table': table(counts),
               'slaved_rich': [r['code'] for r in rows if cls(r) == 'slaved-rich']}
    rows1, counts1 = read(os.path.join(out, 'P3s1.part?.tsv'))
    rows2, counts2 = read(os.path.join(out, 'P3s2.part?.tsv'))
    sr2 = [r for r in rows2 if cls(r) == 'slaved-rich']
    S['P3'] = {'rules': sum(counts1.values()), 'stage1_totals': totals(counts1), 'stage1_table': table(counts1),
               'stage1_listed': len(rows1), 'stage2_rules': len(rows2), 'stage2_totals': totals(counts2), 'stage2_table': table(counts2),
               'stage2_slaved_rich': len(sr2),
               'stage2_slaved_rich_in_mirror_family': sum(r['code'] in s3_rich_codes for r in sr2),
               'mirror_rich_rules_found': len(s3_rich_codes & set(r['code'] for r in sr2)), 'mirror_rich_rules': len(s3_rich_codes),
               'stage2_slaved_rich_outside_mirror': [{k: r[k] for k in ('idx', 'code', 'rperm', 'sym', 'westA', 'westB', 'dens', 'quiet', 'words', 'wordmax', 'slaveL', 'slaveA', 'slaveB')}
                                                     for r in sr2 if r['code'] not in s3_rich_codes][:200]}
    # the registered checks
    C = {}
    C['C1'] = (S['S3']['periodic'] == 0 and S['Q5']['periodic'] == 0 and S['S3']['windows'] == {'0,1': 72} and S['Q5']['windows'] == {'0,1': 144})
    C['C2'] = (S['S3']['rich'] == 56 and S['Q5']['rich'] == 120)
    l3 = S['L3']['slaved_rich']
    C['C3'] = (len(l3) == 6 and all(r['mirror'] == '1' and r['linear'] == '0' for r in l3))
    C['C4'] = (S['P3']['stage2_slaved_rich'] == S['P3']['mirror_rich_rules'] == S['P3']['mirror_rich_rules_found'] == 56)
    C['C5'] = (len(S['X4']['slaved_rich']) == 0 and len(S['X5']['slaved_rich']) == 0)
    r = S['rule30']
    C['C6'] = (r['per'] == '0' and r['slaveL'] == '0' and 2 * int(r['words']) >= int(r['wordmax']) and 0.33 <= float(r['H']) <= 0.45)
    S['checks'] = C
    print(json.dumps(S, indent=1))

if __name__ == '__main__':
    main(sys.argv[1])
