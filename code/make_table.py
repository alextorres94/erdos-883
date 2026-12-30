"""Collect the per-n results from the run logs into results/table.tsv."""
import re, glob, os
here = os.path.dirname(os.path.abspath(__file__))
rows = {}
def parse(path, prog):
    for line in open(path):
        m = re.match(r'(?:robust\S* \S* \S* \S* )?n=(\d+) f=(\d+) \|A\|=(\d+) k<=(\d+)', line)
        if not m: continue
        n = int(m.group(1))
        get = lambda key: (re.search(key + r'=([0-9.]+)', line) or [None, None])[1]
        cases = get('cases') or get('canonical')
        rows[n] = dict(n=n, f=int(m.group(2)), kmax=int(m.group(4)), cases=int(cases),
                       checks=int(get('cyclechecks')), fails=int(get('FAILS')),
                       time=float(get('time') or 0), prog=prog)
parse(os.path.join(here, '../results/log_upset_only.txt'), 'v883 (Lemmas 1,3)')
for p in sorted(glob.glob(os.path.join(here, '../results/log_verify883_*.txt'))):
    parse(p, 'verify883 (Lemmas 1-3)')
with open(os.path.join(here, '../results/table.tsv'), 'w') as out:
    out.write('n\tf(n)\tmax_odd_len\tcases\tcycle_searches\tFAILS\tseconds\tprogram\n')
    for n in sorted(rows):
        r = rows[n]; kodd = r['kmax'] if r['kmax'] % 2 else r['kmax'] - 1
        out.write('%d\t%d\t%d\t%d\t%d\t%d\t%.1f\t%s\n' % (n, r['f'], kodd, r['cases'], r['checks'], r['fails'], r['time'], r['prog']))
print(len(rows), 'rows; n from', min(rows), 'to', max(rows), '; total FAILS =', sum(r['fails'] for r in rows.values()))
