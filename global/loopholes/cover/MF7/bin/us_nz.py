import pathlib,json,sys
C=pathlib.Path(".") / 'global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
G=pathlib.Path(R.G)
def out(cc,tag,rel,ops,extra,prov,reason,source,trigger):
 (C/'MF7/work/spec'/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,tag=tag,rel=rel,patches=ops,extra=extra,provision=prov,reason=reason,source=source,trigger=trigger),indent=1))
p=G/'americas/us/lean/UsGlobal/States.lean'
old='''    [flatCharge .cit "California hiring credit" (-(bp w (if old then 5000 else 3500))) (level := .state)'''
new='''    let assessed := sumInts ((prev.filter (fun ch => ch.tax == "California corporation franchise tax")).map (·.due))
    let used := min (pos (assessed - 800)) (bp w (if old then 5000 else 3500))
    [flatCharge .cit "California hiring credit" (-used) (level := .state)'''
ops=[{'path':str(p),'reps':[['def companyCharges (g : CanonGlobal) : List Charge :=','def companyCharges (g : CanonGlobal) (prev : List Charge) : List Charge :='],[old,new],['run := fun _ g _ =>\n      if !keyed g then [] else','run := fun _ g prev =>\n      if !keyed g then [] else'],['then companyCharges g else statePit g','then companyCharges g prev else statePit g'],
 ['["state and local optional inputs:', '(if has (co g) "caHiringCredit" then ["1200 incomplete: California hiring-credit eligibility, dated carryovers, zone limitation and alternative-minimum-tax limits require further facts; current use is capped at California tax above the minimum"] else []) ++\n  ["state and local optional inputs:']]}]
out('US','state-credit-utilisation','americas/us',ops,[{'id':f'hiring-{profit}-{old}','entity':'company','company':{'profit':profit,'caHiringCredit':{'qualifiedWages':1000000,'enterpriseZoneRulesBefore2014':old}}} for profit in [0,100000,2000000] for old in [False,True]],
 'California R&TC sections23622.7,23626,23153; FTB 2025 Form3805Z current-use/minimum-tax limits read',
 'The hiring credit can reduce only the California franchise tax actually assessed, above the statutory minimum. It cannot offset federal tax or create a current refund. Carryover, hiring eligibility, zone and AMT details remain explicitly incomplete; this transaction is a utilisation ceiling, not full credit certification.', 'AJ2 item5',"'caHiringCredit' in str(j)")
p=G/'asiapac/nz/lean/NzTax/Basic.lean'
old='''  let wages := xs.any fun x => x.wages > 0
  let w := if y2024 then wff2024 n nb0 nb12 fsi work wages tax else wff p n nb0 nb12 fsi work wages tax'''
new='''  -- ITA2007 ME1: 20 hours for a sole parent, 30 combined hours for a couple, as employees.
  let hours := sumInts ((arrField c.raw "adults").toList.map (fun a =>
    if intField a "wages" > 0 then pos (intField a "weeklyWorkHours") else 0))
  let required := if c.adults.length >= 2 then 30 else 20
  let wages := xs.any (fun x => x.wages > 0) && hours >= required
  let weeks := clamp 0 52 ((c.int? "mftcQualifyingWeeks").getD 52)
  let w0 := if y2024 then wff2024 n nb0 nb12 fsi work wages tax else wff p n nb0 nb12 fsi work wages tax
  -- Annual income is treated as a steady weekly rate, as elsewhere in this annual model.
  let w := { w0 with mftc := w0.mftc * weeks / 52 }'''
ops=[{'path':str(p),'reps':[[old,new],['"MFTC hours test (20/30 hours) assumed met by any salary or wage earner",','"MFTC requires employee weeklyWorkHours (20 sole parent/30 couple); mftcQualifyingWeeks defaults52, with annual income treated as a steady weekly rate",']]}]
out('NZ','mftc-work-period','asiapac/nz',ops,[{'id':f'mftc-{h}-{w}','household':{'adults':[{'age':35,'wages':20000,'weeklyWorkHours':h}],'children':[{'age':4}],'mftcQualifyingWeeks':w}} for h in [0,19,20,30] for w in [0,26,52]],
 'Income Tax Act2007 sectionME1,20/30 employee hours and qualifying weeks; existing MFTC statutory scope',
 'MFTC no longer assumes its hours condition from any positive annual wage. Explicit employee hours must meet the sole-parent/couple threshold, and the credit is restricted to qualifying weeks. Partial-year calculation uses the declared steady annual-income rate; variable within-year income remains outside this annual model.', 'AJ3 eligibility LC-097',"True")