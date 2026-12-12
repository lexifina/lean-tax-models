import json,pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';G=C.parent.parent;d=G/'europe/de/lean';ops=[]
for p in [d/'DeTax/Social.lean',d/'DeGlobal/Y2026/Pit/Social.lean']:
 s=p.read_text();old='  let selfMain := selfEmp > 12 * P.familienversicherungMonat ∧ wages ≤ 12 * P.minijobMonat ∧ pension ≤ 0'
 new='''  -- SGB V §5(5): employment does not establish compulsory KV/PV when self-employment is the main activity.
  -- Income is the model's activity proxy in the absence of work-time facts.
  let selfMain := selfEmp > 12 * P.familienversicherungMonat ∧
    (wages ≤ 12 * P.minijobMonat ∨ selfEmp > wages) ∧ pension ≤ 0'''
 reps=[[old,''],['  -- wages\n',new+'\n  -- wages\n'],
 ['(rv, av, kv, kvBasis, pv, rvEmp, kvBase, if regular then 0 else 2)',
  '(rv, av, if selfMain then 0 else kv, if selfMain then 0 else kvBasis, if selfMain then 0 else pv, rvEmp, if selfMain then 0 else kvBase, if regular then 0 else 2)'],
 ['let seBase := min (max (ct selfEmp) P.mindestBemessungJahrC)',
  'let seBase := min (max (ct (selfEmp + (if wages > 12 * P.minijobMonat then wages else 0))) P.mindestBemessungJahrC)']]
 ops.append({'path':str(p),'reps':reps})
for p in [d/'DeGlobal/Social.lean',d/'DeGlobal/Y2026/Social.lean']:
 s=p.read_text()
 old='    contribs.map fun (c, o, st) =>'
 new='''    -- SGB V §5(5), SGB XI §20: the side employment carries RV/AV, not compulsory KV/PV.
    (contribs.filter (fun (c, _, _) => !(a.selfEmployment > a.wages && a.pension ≤ 0) ||
      (c.name != c1.name && c.name != c2.name))).map fun (c, o, st) =>'''
 ops.append({'path':str(p),'reps':[[old,new]]})
spec=dict(country='DE',rel='europe/de',tag='main-self-employment',source='NV4 ME2; NV5 item 2',
 provision='SGB V §§5(5),240; SGB XI §§20,57; SGB IV §20',
 reason='A side job above the minijob threshold no longer removes voluntary health/care contributions when self-employment remains the main activity. That employment carries RV/AV and insolvency contributions, while compulsory employee/employer KV/PV is excluded. Relative income is the stated activity proxy.',patches=ops,
 extra=[{'id':f'side-job-{v}','household':{'adults':[{'age':45,'wages':v,'selfEmployment':133400}]}} for v in (6672,6678,7236,7242,20000)])
(C/'MF7/work/spec/de.main-self-employment.json').write_text(json.dumps(spec,indent=1))
