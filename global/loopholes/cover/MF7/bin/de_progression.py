import json,pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';d=C.parent.parent/'europe/de/lean';ops=[]
for pre in ('DeTax','DeGlobal/Y2026/Pit'):
 p=d/pre/'Assess.lean'
 ops.append({'path':str(p),'reps':[
 ['  pension : Int := 0\n  deriving Repr','  pension : Int := 0\n  progressionIncome : Int := 0 -- EStG §32b, outside taxable income\n  deriving Repr'],
 ['  let tarif (x : Int) : Int := if u.joint then P.tarif.estSplit x else P.tarif.est x',
  '''  let ordinaryTarif (x : Int) : Int := if u.joint then P.tarif.estSplit x else P.tarif.est x
  let progression := (u.members.map (fun (a, _) => a.progressionIncome)).foldl (· + ·) 0
  -- EStG §32b(2): the special rate uses this assessment's own base; §31 then compares the resulting taxes.
  let tarif (x : Int) : Int :=
    if progression == 0 then ordinaryTarif x else
    let combined := x + progression
    if x ≤ 0 || combined ≤ 0 then 0 else x * ordinaryTarif combined / combined''']]})
 p=d/pre/'Legacy.lean';s=p.read_text()
 # These files both use their namespace's numInt/field helpers.
 ops.append({'path':str(p),'reps':[['    pension := field j "pension" }',
 '''    pension := field j "pension",
    progressionIncome :=
      let p := field j "deProgressionIncome"
      if j.getObjValD "deProgressionAssetPurchaseLoss" == Json.bool true &&
          j.getObjValD "pre2013ProgressionRule" != Json.bool true then max 0 p else p }''']]})
p=d/'DeGlobal/Cover.lean';s=p.read_text();a=s.index('def unit0 (pj');b=s.index('/-! ## Bürgergeld',a)
ops.append({'path':str(p),'reps':[[s[a:b],
 '/- EStG §32b is applied inside the native assessment tariff, before the §31 comparison. No second assessment is booked here. -/\n\n'],
 [' ++ pvCharges Y args g','']]})
extra=[{'id':f'progression-{v}','household':{'adults':[{'age':45,'wages':66700,'deProgressionIncome':v},{'age':43,'wages':33350}],'married':True,'children':[{'age':5},{'age':10}]}} for v in (0,1999,2000,4000,4247,4251,6000,10000)]
spec=dict(country='DE',rel='europe/de',tag='progression-assessment',source='NV4 ME3',provision='EStG §§31,32a,32b(2)',
 reason='The special rate is calculated from the assessment unit’s own taxable-income base plus progression income. Child-allowance and capital-income comparisons and surtaxes use that same tariff; the independent Cover rerun is removed.',patches=ops,extra=extra,
 trigger="'deProgressionIncome' in str(j)")
(C/'MF7/work/spec/de.progression-assessment.json').write_text(json.dumps(spec,indent=1))
