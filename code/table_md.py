"""Print the selected-n Markdown table for WRITEUP.md from results/table.tsv."""
import os
from math import comb
here = os.path.dirname(os.path.abspath(__file__))
rows = {}
for l in open(os.path.join(here, '../results/table.tsv')):
    p = l.rstrip('\n').split('\t')
    if p[0].isdigit(): rows[int(p[0])] = p
def sci(x):
    e = len(str(x)) - 1
    return '%.1f·10^%d' % (x / 10**e, e) if x >= 10**6 else '{:,}'.format(x)
print('| n | f(n) | odd ℓ up to | sets of size f(n)+1 | \\|F_n\\| | cycle searches | seconds |')
print('|---|---|---|---|---|---|---|')
for n in [36, 48, 60, 72, 84, 96, 100, 110, 115, 120, 123, 124, 125, 126, 127]:
    if n not in rows: continue
    p = rows[n]; f = int(p[1])
    print('| %d | %d | %s | %s | %s | %s | %s |' % (n, f, p[2], sci(comb(n, f + 1)), '{:,}'.format(int(p[3])), '{:,}'.format(int(p[4])), p[6]))
