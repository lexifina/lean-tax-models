# a company line with entityKind cooperative but no concept key must equal the plain line (before moving cooperative to "model")
import json, subprocess, sys
meta=json.load(open('../data/meta.json'))
res={}
for cc in sys.argv[1:]:
    m=meta[cc]; fx=m.get('fx') or 1; U=lambda u:int(u*fx)
    co={"turnover":U(5e6),"profit":U(1e6),"employees":50}
    ls=[]
    for y in [y for y in m['years'] if y in (2025,2026)]:
        ls.append(json.dumps({"id":f"p{y}","year":y,"entity":"company","company":co}))
        ls.append(json.dumps({"id":f"p{y}","year":y,"entity":"company","entityKind":"cooperative","company":co}))
    out=subprocess.run([m['exe'],'--global'],input='\n'.join(ls)+'\n',capture_output=True,text=True,timeout=300).stdout.splitlines()
    same=all(out[i]==out[i+1] for i in range(0,len(out),2))
    res[cc]=same
print(res)
