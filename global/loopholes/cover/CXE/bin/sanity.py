import json
rows=[json.loads(l) for l in open('evidence.jsonl')]
bad=[]
for r in rows:
    e=r['base_change_expected']; d=e['addBack']-e['exempt']; ch=r['change']
    credit = r['concept'] in ('rd','don','turn','loan') or r['concept'].startswith('alias')
    if r.get('error'): bad.append((r['cc'],r['concept'],r['year'],'ERROR',str(r['error'])[:80])); continue
    if ch is None: bad.append((r['cc'],r['concept'],r['year'],'no 1200')); continue
    if not credit and d!=0 and (ch==0 or (ch>0)!=(d>0)): bad.append((r['cc'],r['concept'],r['year'],'base',d,'cit change',ch))
    if credit and ch==0 and d==0: bad.append((r['cc'],r['concept'],r['year'],'credit-type no change'))
print(len(rows),'evidence rows;',len(bad),'flagged')
for b in bad: print(*b)
