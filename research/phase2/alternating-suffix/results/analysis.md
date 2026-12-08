## Controls (each must read zero)

| run | done line found | missing history | control failures | bad black-end steps | stderr step messages |
|---|---|---|---|---|---|
| F1 | yes | 0 | 0 | 0 | 0 |
| F2 | yes | 0 | 0 | 0 | 0 |
| F3 | yes | 0 | 0 | 0 | 0 |
| F4 | yes | 0 | 0 | 0 | 0 |
| F5 | yes | 0 | 0 | 0 | 0 |
| F6 | yes | 0 | 0 | 0 | 0 |
| F7 | yes | 0 | 0 | 0 | 0 |
| F8 | yes | 0 | 0 | 0 | 0 |
| S | yes | 0 | 0 | 0 | 0 |

All controls zero: yes

## The single cell's centre column: run lengths against the coin-toss law

| colour | runs | mean length | bins (last is a tail) | chi-square | degrees of freedom | p |
|---|---|---|---|---|---|---|
| black | 4,193,897 | 2.0014 | 20 | 37.49 | 19 | 0.007 |
| white | 4,193,897 | 1.9990 | 20 | 30.01 | 19 | 0.052 |

| length | black runs | coin-toss expectation | ratio |
|---|---|---|---|
| 1 | 2,094,555 | 2,096,948.5 | 0.999 |
| 2 | 1,049,242 | 1,048,474.2 | 1.001 |
| 3 | 524,530 | 524,237.1 | 1.001 |
| 4 | 263,539 | 262,118.6 | 1.005 |
| 5 | 130,861 | 131,059.3 | 0.998 |
| 6 | 65,578 | 65,529.6 | 1.001 |
| 7 | 32,635 | 32,764.8 | 0.996 |
| 8 | 16,419 | 16,382.4 | 1.002 |
| 9 | 8,371 | 8,191.2 | 1.022 |
| 10 | 4,092 | 4,095.6 | 0.999 |
| 11 | 1,971 | 2,047.8 | 0.962 |
| 12 | 1,030 | 1,023.9 | 1.006 |
| 13 | 545 | 512.0 | 1.065 |
| 14 | 251 | 256.0 | 0.981 |
| 15 | 139 | 128.0 | 1.086 |
| 16 | 55 | 64.0 | 0.859 |
| 17 | 43 | 32.0 | 1.344 |
| 18 | 15 | 16.0 | 0.938 |
| 19 | 17 | 8.0 | 2.125 |
| 20 | 4 | 4.0 | 1.000 |
| 21 | 1 | 2.0 | 0.500 |
| 22 | 3 | 1.0 | 3.000 |
| 23 | 1 | 0.5 | 2.000 |

## Fair rows: black runs against the exact law N(T-600-k)2^-(k+2) (a control)

| length | seeds | mean observed/expected | standard error | z |
|---|---|---|---|---|
| 1 | 8 | 1.00000 | 0.00001 | +0.13 |
| 2 | 8 | 0.99998 | 0.00003 | -0.64 |
| 3 | 8 | 1.00004 | 0.00002 | +1.61 |
| 4 | 8 | 1.00001 | 0.00003 | +0.35 |
| 5 | 8 | 1.00002 | 0.00006 | +0.38 |
| 6 | 8 | 1.00007 | 0.00012 | +0.58 |
| 7 | 8 | 0.99998 | 0.00009 | -0.22 |
| 8 | 8 | 0.99979 | 0.00019 | -1.11 |
| 9 | 8 | 0.99972 | 0.00031 | -0.90 |
| 10 | 8 | 0.99966 | 0.00025 | -1.38 |
| 11 | 8 | 1.00021 | 0.00034 | +0.62 |
| 12 | 8 | 0.99961 | 0.00075 | -0.53 |
| 13 | 8 | 0.99998 | 0.00099 | -0.02 |
| 14 | 8 | 0.99988 | 0.00176 | -0.07 |
| 15 | 8 | 0.99794 | 0.00182 | -1.13 |
| 16 | 8 | 0.99912 | 0.00359 | -0.25 |
| 17 | 8 | 1.00688 | 0.00509 | +1.35 |
| 18 | 8 | 1.00230 | 0.00469 | +0.49 |
| 19 | 8 | 1.00884 | 0.00995 | +0.89 |
| 20 | 8 | 1.01237 | 0.01651 | +0.75 |

Largest |z| over lengths 1-20: 1.61

## Records at the centre (each run longer than every earlier run of its colour)

| colour | first tick | length | log2(first tick) - 1 |
|---|---|---|---|
| white | 292 | 10 | 7.2 |
| black | 1,053 | 9 | 9.0 |
| white | 1,269 | 12 | 9.3 |
| black | 4,646 | 10 | 11.2 |
| black | 6,531 | 13 | 11.7 |
| white | 11,109 | 14 | 12.4 |
| black | 22,711 | 16 | 13.5 |
| white | 26,216 | 15 | 13.7 |
| white | 32,198 | 19 | 14.0 |
| black | 37,260 | 21 | 14.2 |
| black | 731,772 | 22 | 18.5 |
| black | 1,174,512 | 23 | 19.2 |
| white | 2,810,107 | 20 | 20.4 |
| white | 5,241,994 | 22 | 21.3 |

## Stripe lineages: the single cell's centre against fair rows

| lengths | quantity | centre runs | single cell, centre | fair rows (seeds) | z | single cell, columns -64..64 |
|---|---|---|---|---|---|---|
| 10-11 | birth/L (registered) | 6063 | 0.5091 ± 0.0047 | 0.5062 ± 0.0001 (8) | +0.62 | 0.5053 |
| 10-11 | lock share (registered) | 6063 | 0.5354 ± 0.0035 | 0.5371 ± 0.0001 (8) | -0.48 | 0.5378 |
| 10-11 | two share | 6063 | 0.1335 ± 0.0016 | 0.1325 ± 0.0000 (8) | +0.67 | 0.1324 |
| 10-11 | launch share (registered) | 6063 | 0.4899 ± 0.0064 | 0.5001 ± 0.0001 (8) | -1.60 | nan |
| 10-11 | end speed | 6063 | 2.4086 ± 0.0128 | 2.4132 ± 0.0003 (8) | -0.36 | 2.4161 |
| 12-15 | birth/L (registered) | 1965 | 0.4907 ± 0.0073 | 0.4942 ± 0.0002 (8) | -0.47 | 0.4918 |
| 12-15 | lock share (registered) | 1965 | 0.5930 ± 0.0066 | 0.5921 ± 0.0002 (8) | +0.14 | 0.5942 |
| 12-15 | two share | 1965 | 0.1138 ± 0.0024 | 0.1131 ± 0.0001 (8) | +0.29 | 0.1127 |
| 12-15 | launch share (registered) | 1965 | 0.5033 ± 0.0113 | 0.5000 ± 0.0001 (8) | +0.30 | nan |
| 12-15 | end speed | 1965 | 2.5998 ± 0.0245 | 2.5947 ± 0.0008 (8) | +0.21 | 2.6021 |
| 16+ | birth/L (registered) | 139 | 0.4524 ± 0.0221 | 0.4575 ± 0.0008 (8) | -0.23 | 0.4579 |
| 16+ | lock share (registered) | 139 | 0.6636 ± 0.0239 | 0.6584 ± 0.0009 (8) | +0.21 | 0.6590 |
| 16+ | two share | 139 | 0.0918 ± 0.0077 | 0.0926 ± 0.0003 (8) | -0.11 | 0.0921 |
| 16+ | launch share (registered) | 139 | 0.6115 ± 0.0415 | 0.5005 ± 0.0009 (8) | +2.68 | nan |
| 16+ | end speed | 139 | 2.8378 ± 0.0888 | 2.8189 ± 0.0031 (8) | +0.21 | 2.8200 |

Registered comparisons: 9; all |z| <= 3: yes

Fair runs analysed: 14,272,291; single-cell band runs analysed: 1,048,667

Figures written: census.svg, record-stripe.svg (record run lineage 7 ticks)

Summary: controls pass; registered lineage comparisons pass
