import json,pathlib,sys
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
for cc,rel,ns,provision in [('CA','americas/ca','CaGlobal','ITA ss.6(1)(a),122.5,122.6'),('NZ','asiapac/nz','NzGlobal','Income Tax Act 2007 CE 1,CE 5,MB 1')]:
 d=pathlib.Path(R.G)/rel/'lean';main=d/ns/'Main.lean';src=main.read_text();i,j=R.main_arg(src)
 code=f'''import {ns}.HouseholdConcepts

namespace {ns}.EmploymentBenefits
open TaxKernel TaxKernel.Global Lean
open {ns}.HouseholdConcepts

/- {provision}: employment benefits enter the income used to assess family benefits. -/
def withIncome (rs : List {ns}.HouseholdConcepts.Rule) (c : Canon) : Canon :=
  let h := rs.foldl (fun h r =>
    if r.who != .adult || !(r.acts.any (fun a => match a with | .add "wages" _ => true | _ => false)) then h else
    (arr c.raw "adults").zipIdx.foldl (fun h (p, i) =>
      if has p r.key then mapIdx h "adults" i (fun a => addI a "wages" (r.taxable p c.raw)) else h) h) c.raw
  if h == c.raw then c else
  match parseCanon h with
  | .ok c' => {{ c' with id := c.id, year := c.year }}
  | .error _ => c

def wrap (m : GlobalModel) : GlobalModel :=
  {{ m with pit := fun args c =>
      let j := m.pit args c
      let rs := if c.year ≥ 2026 then rules26 else rules25
      let c' := withIncome rs c
      if c'.raw == c.raw then j else
      j.setObjVal! "benefits" (toJson (intField (m.pit args c') "benefits")) }}

def dated (d : DatedModel) : DatedModel :=
  {{ d with base := wrap d.base, years := d.years.map wrap }}
end {ns}.EmploymentBenefits
'''
 new=src[:i]+f'({ns}.EmploymentBenefits.dated {src[i:j]})'+src[j:]
 new=f'import {ns}.EmploymentBenefits\n'+new
 spec=dict(country=cc,rel=rel,tag='employment-benefits',source='NV4 ME8; NV5 item 4',provision=provision,
  reason='Income-tested benefits are recomputed with all adult concept rules adding taxable wages, including employer housing. The existing tax and contribution calculations are retained.',
  patches=[{'path':str(d/ns/'EmploymentBenefits.lean'),'text':code},{'path':str(main),'reps':[[src,new]]}],
  trigger="'employerHousingValue' in str(j) or 'companyCarListPrice' in str(j) or 'employerPensionContribution' in str(j)",
  extra=[{'id':'cash-pay','household':{'adults':[{'age':40,'wages':60000}],'children':[{'age':4},{'age':8}]}},
         {'id':'housing-pay','household':{'adults':[{'age':40,'wages':30000,'employerHousingValue':30000}],'children':[{'age':4},{'age':8}]}}])
 (C/'MF7/work/spec'/f'{cc.lower()}.employment-benefits.json').write_text(json.dumps(spec,indent=1))
