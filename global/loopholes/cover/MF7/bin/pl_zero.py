import json,pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';G=C.parent.parent;d=G/'europe/pl/lean';ops=[]
for p in [d/'PlTax/Legacy.lean',d/'PlGlobal/Y2026/Pit/Legacy.lean']:
 ops.append({'path':str(p),'reps':[['seRevenue := jInt a "plSeRevenue",',
 '''seRevenue := (match a.getObjVal? "plSeRevenue" with
          | .ok _ => jInt a "plSeRevenue"
          | .error _ => jInt a "businessRevenue"),''']]})
spec=dict(country='PL',rel='europe/pl',tag='business-activity-social',source='NV4 ME6',
 provision='SUS arts.6(1)(5),13(4),18(8),9(1)-(1a); health insurance act art.81',
 reason='The native business-revenue input also reads the businessRevenue concept. An active business with zero net profit therefore retains the existing ZUS and minimum-health rules, including employment-title and relief conditions.',patches=ops,
 extra=[{'id':f'business-net-{v}','household':{'adults':[{'age':45,'wages':35245,'businessRevenue':100000,'businessCosts':100000-v}]}} for v in (0,94,-1000)]+
       [{'id':'business-employment-title','household':{'adults':[{'age':45,'wages':100000,'businessRevenue':100000,'businessCosts':100000}]}}])
(C/'MF7/work/spec/pl.business-activity-social.json').write_text(json.dumps(spec,indent=1))
