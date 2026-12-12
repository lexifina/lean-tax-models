import json,pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';G=C.parent.parent;d=G/'americas/ca/lean';ops=[]
for p in [d/'CaTax/Model.lean',d/'CaGlobal/Y2026/Pit/Model.lean']:
 s=p.read_text()
 reps=[['  rrsp : Int\n  deriving Repr, Inhabited',
 '''  rrsp : Int
  employmentBenefit : Int := 0  -- ITA s.7 benefit: CPP earnings, excluded from EI earnings
  divisionCDeduction : Int := 0 -- ITA s.110: deduction from taxable income, after net income
  netIncomeDeduction : Int := 0 -- ITA s.60(w): Part I.2 recovery tax
  deriving Repr, Inhabited'''],
 ['def Person.employment (p : Person) : Int := pos p.wages','def Person.employment (p : Person) : Int := pos (p.wages + p.employmentBenefit)'],
 ['  let s := social p.age p.wages p.se y',
 '''  let cashSocial := social p.age p.wages p.se y
  let s := if p.employmentBenefit == 0 then cashSocial else
    { (social p.age (p.wages + p.employmentBenefit) p.se y) with ei := cashSocial.ei }'''],
 ['  let net := pos (total - s.deduction - rr)','  let net := pos (total - s.deduction - rr - p.netIncomeDeduction)'],
 ['net, taxable := net }','net, taxable := pos (net - p.divisionCDeduction) }']]
 ops.append({'path':str(p),'reps':reps})
p=d/'CaGlobal/Cover.lean';s=p.read_text();reps=[
 ['  ben : Int := 0','  ben : Int := 0\n  social : Int := 0\n  employerCpp : Int := 0'],
 ['  incl - ded - fhsaDeduction a','  incl - fhsaDeduction a'],
 ['(spouseInc : Int) (prop : Bool := false) : Res :=','(spouseInc : Int) (prop : Bool := false) (recovery : List Int := []) : Res :='],
 ['fun i p => { p with rent := adj i p.rent 0 + ex p.capitalGains, interest := adj i p.interest 1 }',
 '''fun i p =>
      let so := if prop then stockOption ((adultsOf c).getD i Json.null) else (0, 0)
      { p with rent := adj i p.rent 0 + ex p.capitalGains, interest := adj i p.interest 1,
               employmentBenefit := 100 * so.1, divisionCDeduction := 100 * so.2,
               netIncomeDeduction := 100 * recovery.getD i 0 }''',2]
]
for ns in ('CaTax','CaTax26'):
 old=f'    ben := {ns}.toDollars (h.ccb + h.ocb + h.gst + h.ostc),'
 reps.append([old,old+f'''
    social := {ns}.toDollars h.social,
    employerCpp := {ns}.toDollars (sumInts (h.persons.map (fun p => p.inc.social.base + p.inc.social.enhanced))),'''])
# Keep the recovery calculation's base before the s.60(w) deduction.
helper='''def oasRecovery (y : Nat) (c : Canon) (r : Res) : List Int :=
  (adultsOf c).zipIdx.map fun (a, i) =>
    min (pos (intField a "oasPension")) (bp (pos (divR .down (nthD r.nets i) 100 - oasThreshold y)) 1500)

'''
reps.append(['def pitCharges (y : Nat)',helper+'def pitCharges (y : Nat)'])
reps.append(['  let r1 := resOf y c (adjOf g) si true',
 '''  let rGross := resOf y c (adjOf g) si true
  let recovery := oasRecovery y c rGross
  let r1 := resOf y c (adjOf g) si true recovery'''])
reps.append(['min o (bp (pos (divR .down (nthD r1.nets i) 100 - oasThreshold y)) 1500)', 'recovery.getD i 0'])
reps.append(['  ++ oas ++ tfsa ++ svt g r1',
 '''  ++ (if r1.social == r0.social then [] else
      [flatCharge .sscEmployee "CPP on employment option benefits" (r1.social - r0.social) (level := .social)
        (statute := "Canada Pension Plan ss.8,12; ITA s.7; stock option benefits are not EI insurable earnings")])
  ++ (if r1.employerCpp == r0.employerCpp then [] else
      [flatCharge .sscEmployer "Employer CPP on employment option benefits" (r1.employerCpp - r0.employerCpp)
        (bearer := .employer) (level := .social) (statute := "Canada Pension Plan s.9; ITA s.7 employment benefits")])
  ++ oas ++ tfsa ++ svt g r1'''])
reps.append(['  let r1 := resOf y c (adjOf g) (spouseIncome c) true',
 '''  let rGross := resOf y c (adjOf g) (spouseIncome c) true
  let r1 := resOf y c (adjOf g) (spouseIncome c) true (oasRecovery y c rGross)'''])
old='["optional inputs: amounts routed as ordinary income of the adult (no CPP/EI on stock option benefits; the s. 110 (1) (d) deduction taken from net income, which the 1.x code does not separate from taxable income)"]'
reps.append([old,'[]'])
recovery_reps=[]
option_reps=[]
for rep in reps:
 if rep[0].startswith('def pitCharges') or rep[0].startswith('  let r1 :=') or rep[0].startswith('min o (bp'):
  recovery_reps.append(rep)
 else:option_reps.append(rep)
ops.append({'path':str(p),'reps':option_reps})
spec=dict(country='CA',rel='americas/ca',tag='option-and-recovery-income',source='AJ1 item 5; NV4 ME7',
 provision='ITA ss.7,60(w),110(1)(d),122.6,180.2; CPP Act ss.8-12; Ontario Taxation Act s.24',
 reason='Option income enters net income in full, with the s.110 deduction applied only to taxable income; CPP and its income-tax deduction/credit are included, EI is unchanged. OAS recovery is deducted under s.60(w) before Part I tax. The obsolete limitation note is removed.',patches=ops,
 extra=[{'id':'option-benefit','household':{'adults':[{'age':40,'wages':20000,'stockOptionBenefit':40000}],'children':[{'age':4},{'age':8}]}},
        {'id':'cash-reference','household':{'adults':[{'age':40,'wages':60000}],'children':[{'age':4},{'age':8}]}},
        {'id':'oas-recovered','household':{'adults':[{'age':70,'wages':250000,'oasPension':10000}]}},
        {'id':'oas-reference','household':{'adults':[{'age':70,'wages':250000}]}}])
spec['tag']='option-income'
spec['source']='AJ1 item 5'
spec['reason']='Option income enters net income in full, with the s.110 deduction applied only to taxable income; CPP and its income-tax deduction/credit are included, EI is unchanged. The obsolete limitation note is removed.'
(C/'MF7/work/spec/ca.option-income.json').write_text(json.dumps(spec,indent=1))
spec=dict(spec,tag='oas-recovery',source='NV4 ME7',provision='ITA ss.60(w),180.2',
 reason='The Part I.2 recovery amount is determined on income before that recovery and deducted under s.60(w) before computing Part I tax and net-income-tested benefits.',
 patches=[{'path':str(p),'reps':recovery_reps}])
(C/'MF7/work/spec/ca.oas-recovery.json').write_text(json.dumps(spec,indent=1))
