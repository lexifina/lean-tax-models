import json,pathlib,sys
C=pathlib.Path(".") / 'global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
d=pathlib.Path(R.G)/'europe/pt/lean';ns='PtGlobal';ops=[]
old='def ptSimpl (a : Json) : Bool := num a "businessRevenue" ≤ 200000'
new='''/-- CIRS art.28(2),(3),(6): prior-period eligibility and cessation effective in the following period. -/
def ptSimpl (a : Json) : Bool :=
  if flag a "businessAccountingElected" then false else
  let prior := if has a "priorYearBusinessRevenue" then num a "priorYearBusinessRevenue" else num a "businessRevenue"
  let earlier := num a "secondPriorYearBusinessRevenue"
  if str a "priorYearBusinessRegime" == "entry" then prior ≤ 200000
  else !(prior > 250000 || (prior > 200000 && earlier > 200000))'''
for p in [d/ns/'HouseholdConcepts.lean',C/'CXH/specs/PT.lean']:
 ops.append({'path':str(p),'reps':[[old,new],
 ['else pos (num a "businessRevenue" - num a "businessCosts"),',
  'else if has a "businessCosts" then pos (num a "businessRevenue" - num a "businessCosts") else 0,']]})
main=d/ns/'Main.lean';src=main.read_text();i,j=R.main_arg(src)
decl='''/- CIRS art.28 requires prior-year facts; art.32 requires the accounting costs. -/
def businessRegimeCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (let ads := (TaxKernel.arrField g.household.raw "adults").toList
       (if ads.any (fun a => PtGlobal.HouseholdConcepts.num a "businessRevenue" > 0 &&
             !PtGlobal.HouseholdConcepts.has a "priorYearBusinessRevenue") then
         ["1100 incomplete: prior-year business revenue is missing; current revenue is a stated stand-in for regime continuity"] else []) ++
       (if ads.any (fun a => PtGlobal.HouseholdConcepts.num a "businessRevenue" > 0 &&
             !PtGlobal.HouseholdConcepts.ptSimpl a && !PtGlobal.HouseholdConcepts.has a "businessCosts") then
         ["1100 incomplete: organized-accounting business costs are missing; no business profit is computed"] else [])) }

def datedBusinessRegimeCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessRegimeCoverage d.base, years := d.years.map businessRegimeCoverage }

'''
dest=src[:i]+f'(datedBusinessRegimeCoverage {src[i:j]})'+src[j:];dest=dest.replace('def main (args',decl+'def main (args',1)
ops.append({'path':str(main),'reps':[[src,dest]]})
extra=[]
for prior,earlier in [(190000,190000),(210000,190000),(210000,210000),(250001,190000)]:
 for revenue in (199999,200001):
  extra.append({'id':f'history-{prior}-{earlier}-{revenue}','household':{'adults':[{'age':45,'businessRevenue':revenue,'businessCosts':50000,'priorYearBusinessRevenue':prior,'secondPriorYearBusinessRevenue':earlier}]}})
extra.append({'id':'accounts-costs-missing','household':{'adults':[{'age':45,'businessRevenue':300000,'priorYearBusinessRevenue':300000}]}})
spec=dict(country='PT',rel='europe/pt',tag='business-regime-history',source='NV5 item 3',provision='CIRS art.28(2),(3),(6),art.32',
 reason='Regime cessation depends on the preceding periods, not a current-year threshold crossing. A single prior period must exceed 250000, or both preceding periods exceed 200000. Missing prior facts are disclosed; missing organized-accounting costs give an explicit incomplete limitation.',patches=ops,extra=extra,
 trigger="'businessRevenue' in str(j)")
(C/'MF7/work/spec/pt.business-regime-history.json').write_text(json.dumps(spec,indent=1))
