"""Offline view of the Rule 30 single-seed tally. No browser-side data access."""

from html import escape
from math import copysign, log10

import projection


def _signed(x):
    return ('+' if x > 0 else '−' if x < 0 else '') + f'{abs(x):,}'


def _plot(windows):
    if not windows:
        return '<p class="empty">The first point appears after 65,536 rows.</p>'

    def scale(d):
        return copysign(log10(1 + abs(d)), d)

    start, end = windows[0]['n'], windows[-1]['n']
    low = min(0, min(w['d'] for w in windows))
    high = max(0, max(w['d'] for w in windows))
    bottom, top = scale(low), scale(high)
    if bottom == top:
        bottom, top = -1, 1

    def y(d):
        return 17 + 126 * (top - scale(d)) / (top - bottom)

    def x(n):
        return 112 + 550 * (n - start) / (end - start) if end > start else 387

    # Leave space for the entire signed lead as it grows into trillions.
    extra = max(0, 8 * max(len(_signed(low)), len(_signed(high))) - 94)
    parts = [f'<svg class="plot" viewBox="{-extra} 0 {680+extra} 178" role="img" '
             'aria-label="Cumulative lead at completed window endpoints on a signed logarithmic scale">']
    for d in dict.fromkeys((0, high, low)):
        if d and abs(y(d) - y(0)) < 15:
            continue
        color = '#929e99' if d == 0 else '#e2e7e3'
        parts.append(f'<path d="M112 {y(d):.2f}H662" stroke="{color}"/>'
                     f'<text x="103" y="{y(d)+4:.2f}" text-anchor="end">{_signed(d)}</text>')
    coords = ' '.join(f'{x(w["n"]):.2f},{y(w["d"]):.2f}' for w in windows)
    parts.append(f'<polyline points="{coords}" fill="none" stroke="#126e65" stroke-width="2" '
                 'stroke-linejoin="round" vector-effect="non-scaling-stroke"/>')
    for n, anchor in ([(end, 'middle')] if start == end else [(start, 'start'), (end, 'end')]):
        parts.append(f'<text x="{x(n):.2f}" y="170" text-anchor="{anchor}">{n:,} rows</text>')
    # Preserve every point in the trace. Bound the number of hover targets.
    stride = max(1, (len(windows) + 499) // 500)
    for i in sorted(set(range(0, len(windows), stride)) | {len(windows)-1}):
        n, d = windows[i]['n'], windows[i]['d']
        radius = 4 if i == len(windows)-1 else (3 if len(windows) < 60 else 1.5)
        parts.append(f'<circle cx="{x(n):.2f}" cy="{y(d):.2f}" r="{radius}" fill="#126e65">'
                     f'<title>{n:,} rows · {_signed(d)} cells</title></circle>')
    return ''.join(parts) + '</svg>'


_STYLE = """
*{box-sizing:border-box}
body{margin:0;background:#f5f6f2;color:#192d2e;font:15px/1.45 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;font-variant-numeric:tabular-nums}
main{max-width:1160px;margin:auto;padding:24px}
header,footer,.line{display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap}
header{padding-bottom:18px;border-bottom:1px solid #d8dfd9}
.brand{display:flex;align-items:center;gap:10px;font-size:17px;font-weight:680}
small,p,footer{color:#526466;font-size:14px}
small{display:block} p{margin:5px 0}
h1,h2{margin:0;line-height:1.2;letter-spacing:-.025em}
h1{font-size:clamp(28px,3.4vw,42px);font-weight:650;overflow-wrap:anywhere}
h2{font-size:19px}
.hero{padding:21px 0}.hero p{margin-top:7px}
.badge{display:inline-block;padding:6px 12px;border-radius:20px;background:#dceee7;color:#09574c;font-weight:620}
.hit{background:#ffe4ab;color:#713f00}
section,.stats{background:white;border:1px solid #dce2de;border-radius:14px}
.stats,.grid{display:grid;gap:14px}
.stats{grid-template-columns:repeat(3,1fr);padding:14px 0;gap:0}
.stats div{padding:0 22px}.stats div+div{border-left:1px solid #dce2de}
strong{display:block;font-size:25px;font-weight:620;line-height:1.2;letter-spacing:-.02em}
.grid{grid-template-columns:minmax(0,1.65fr) minmax(300px,1fr);margin:14px 0}
section{min-width:0;padding:20px}
.plot{display:block;width:100%;margin:12px 0 6px;fill:#526466;font-size:13px}
.plot circle:hover{fill:#c65b22;stroke:#c65b22;stroke-width:4px}
.empty{padding:42px 0;text-align:center}
.gap{padding:14px 0;border-bottom:1px solid #e2e7e3}
.gap:last-of-type{margin-bottom:12px}
table{border-collapse:collapse;width:100%;font-size:14px;white-space:nowrap}
td,th{text-align:right;padding:7px 0 7px 10px;border-bottom:1px solid #e2e7e3}
th{color:#526466;font-weight:500}td:first-child,th:first-child{text-align:left;padding-left:0}
tr:last-child td{border:0}tr.tie{color:#713f00;background:#fff3d6}
.scroll{overflow-x:auto;margin-top:9px}
a{color:#095f58;text-underline-offset:3px}nav{display:flex;flex-wrap:wrap;gap:14px}
footer{padding:6px 0}
@media(max-width:800px){main{padding:16px}.grid{grid-template-columns:1fr}.stats div{padding:0 12px}}
@media(max-width:500px){main{padding:12px}section{padding:15px}.stats div{padding:0 9px}small{font-size:13px}strong{font-size:21px}.plot{min-width:530px}.hero{padding:18px 0}}
"""


def render(state, events, windows):
    """Render a single consistent snapshot. The caller publishes it by atomic rename."""
    n, d, ties = state['n'], state['d'], state['ties']
    leader = 'Black' if d > 0 else 'White'
    headline = (f'{leader} leads by {abs(d):,} cell' + ('s' if abs(d) != 1 else '')
                if d else 'Exactly equal' if n else 'Waiting for the first row')
    label = ('Exact tie now' if n and d == 0 else 'Exact tie recorded' if ties
             else 'No exact tie yet' if n else 'No rows counted')
    parity = 'Even' if n % 2 == 0 else 'Odd'
    stamp = escape(str(state['when']).replace('T', ' ', 1))
    status = escape(str(state['status']))
    engine = escape(state.get('engine',''))
    if engine:
        status += ' · ' + engine
    stats = ''.join(f'<div><strong>{state[key]:,}</strong><small>{name}</small></div>'
                    for key, name in [('crosses', 'Direct crossings'), ('near', 'Near misses'),
                                      ('ties', 'Exact ties')])

    def rows_label(count):
        return f"{count:,} row" + ("" if count == 1 else "s")

    def gap(key, name):
        best = state[key]
        detail = (f'<strong>{_signed(best[1])}</strong><small>At {rows_label(best[0])}</small>'
                  if best else '<small>None yet</small>')
        return f'<div class="line gap"><b>{name} heights</b><div>{detail}</div></div>'

    names = {'cross': 'Crossing', 'near': 'Near miss', 'tie': 'Exact tie'}
    rows = ''.join(f'<tr class="{e["kind"]}"><td>{names[e["kind"]]}</td><td>{e["n"]:,}</td>'
                   f'<td>{_signed(e["previous"])}</td><td>{_signed(e["d"])}</td></tr>'
                   for e in reversed(events[-7:]))
    if not rows:
        rows = '<tr><td colspan="4">No events recorded yet</td></tr>'
    pairing = (f'<p>Pair one black cell with one white cell across the whole pyramid. '
               f'That makes {(n*n-abs(d))//2:,} pairs. '
               f'{(abs(d)*100/(n*n)):.9f}% of the cells remain unpaired.</p>' if n else '')
    icon = ''.join(f'<rect x="{(4-t+j)*4}" y="{t*4}" width="3.5" height="3.5"/>'
                   for t, row in enumerate(['1','111','11001','1101111','110010001'])
                   for j, cell in enumerate(row) if cell == '1')
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<noscript><meta http-equiv="refresh" content="20"></noscript>
<script>setTimeout(function(){{location.reload()}},20000)</script>
<title>Rule 30 · Population watch</title>
<style>{_STYLE}</style></head><body><main>
<header><div class="brand"><svg width="36" height="20" fill="#126e65" aria-hidden="true">{icon}</svg>
Rule 30 · Population watch</div><small>{status} · {state['rate']:,.0f} rows/s · Updated {stamp}</small></header>
<div class="hero"><div class="line"><h1>{headline}</h1>
<span class="badge{' hit' if ties else ''}">{label}</span></div>
<p>{rows_label(n)} including the founder · {parity} height · {n*n:,} cell{"s" if n != 1 else ""} counted</p></div>
<div class="stats">{stats}</div>
{projection.panel(state, windows)}
<div class="grid"><section><h2>Measured history</h2>
<p>Black minus white across the entire pyramid, sampled every 65,536 rows.</p>
<div class="scroll">{_plot(windows)}</div>
<small>Above zero, black leads. Below zero, white leads. A signed log scale compresses large leads.
The line joins samples and can miss events between them.</small></section>
<section><h2>Closest without a tie</h2>
{gap('best_even','Even')}{gap('best_odd','Odd')}
<p>Only even heights can tie. The first N rows contain N² cells, an odd total whenever N is odd.</p>
</section></div>
<div class="grid"><section><h2>Latest events</h2><div class="scroll"><table>
<thead><tr><th>Event</th><th>Rows</th><th>Prior lead</th><th>New lead</th></tr></thead>
<tbody>{rows}</tbody></table></div></section>
<section><h2>How to read this</h2>
<p>The count starts with one black cell. Every row adds the full width between its two black edges, including the edges.</p>
{pairing}
<p>A crossing jumps from one leader to the other. A near miss is a lead of 1 to 100 cells.
A single height can count as both.</p>
<p>A tie is exactly zero. The next row has odd width and must break the tie.</p></section></div>
<footer><span>CSV files</span><nav><a href="crossovers.csv">Crossings</a><a href="near-misses.csv">Near misses</a>
<a href="ties.csv">Ties</a><a href="windows.csv">Windows</a></nav><span>Reloads every 20 seconds</span></footer>
</main></body></html>"""
