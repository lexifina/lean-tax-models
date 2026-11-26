# probe which kernel company fields move the CIT (1200) of each model, both years
import json, subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
COVER = os.path.expanduser('global/loopholes/cover')
meta = json.load(open(f'{COVER}/data/meta.json'))
def line(i, year, co):
    return json.dumps({"id": i, "year": year, "entity": "company", "company": co})
def run(cc):
    m = meta[cc]; exe = m['exe']; fx = m.get('fx') or 1
    if not os.path.exists(exe): return cc, {"error": "no exe"}
    U = lambda usd: int(usd * fx)
    base = {"turnover": U(5e6), "profit": U(1e6), "employees": 50, "assets": U(4e6)}
    variants = {
      "base": {},
      "exemptIncome": {"exemptIncome": U(3e5)},
      "addBacks": {"addBacks": U(3e5)},
      "divPart": {"dividendsReceived": U(3e5), "participationBp": 10000},
      "div0": {"dividendsReceived": U(3e5), "participationBp": 0},
      "lossesForward": {"lossesForward": U(3e5)},
      "turnoverSmall": {"turnover": U(5e4), "employees": 2},
      "profitUp": {"profit": U(1.3e6)},
    }
    res = {}
    for y in m.get('years', [2025]):
        if y not in (2025, 2026): continue
        lines = [line(k, y, {**base, **v}) for k, v in variants.items()]
        try:
            r = subprocess.run(['nice', '-n', '10', exe, '--global'], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=120)
        except Exception as e:
            res[y] = {"error": str(e)}; continue
        out = {}
        for l in r.stdout.splitlines():
            try: j = json.loads(l)
            except Exception: continue
            out[j.get('id')] = (j.get('byOecd') or {}).get('1200', 0) if 'error' not in j else 'ERR'
        res[y] = out
    return cc, res
ccs = sorted(k for k in meta if len(k) <= 5)
with ThreadPoolExecutor(4) as ex:
    allr = dict(ex.map(run, ccs))
json.dump(allr, open(f'{COVER}/CXE/_probe_fields.json', 'w'), indent=0)
# summary
summ = {}
for cc, r in allr.items():
    y = r.get(2026) or r.get(2025) or {}
    if not isinstance(y, dict) or 'base' not in y: summ[cc] = 'ERR'; continue
    b = y['base']
    flags = []
    for k in ['exemptIncome', 'addBacks', 'divPart', 'div0', 'lossesForward', 'turnoverSmall', 'profitUp']:
        v = y.get(k)
        flags.append(k + ('=' if v == b else ('<' if isinstance(v, int) and isinstance(b, int) and v < b else '>')))
    summ[cc] = (b, flags)
for cc in sorted(summ): print(cc, summ[cc])
