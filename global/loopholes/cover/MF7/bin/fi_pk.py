import json,pathlib,sys
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
G=pathlib.Path(R.G)
def write(cc,tag,rel,patches,extra,provision,reason,source,trigger):
 (C/'MF7/work/spec'/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,tag=tag,rel=rel,patches=patches,extra=extra,provision=provision,reason=reason,source=source,trigger=trigger),indent=1))
p=G/'europe/fi/lean/FiGlobal/Cover.lean'
cap='''/-- Laki 938/2014 section 10; Kela maximum recognized costs for the largest municipality group.
The input may supply a lower applicable local limit, but cannot enlarge the statutory ceiling. -/
def largestHousingLimit (persons : Nat) : Int :=
  if persons <= 1 then 563 else if persons == 2 then 808 else if persons == 3 then 1019
  else 1188 + 148 * (persons - 4 : Int)

'''
write('FI','housing-limit','europe/fi',[{'path':str(p),'reps':[['def allowance (c : Canon)',cap+'def allowance (c : Canon)'],['let cost := min (pos (intField h "monthly")) (intField h "maximum" 563)','let cap := largestHousingLimit (c.adults.length + c.children.length)\n  let cost := min (pos (intField h "monthly")) (min cap (pos (intField h "maximum" 563)))']]}],
 [{'id':f'max-{n}-{v}','household':{'adults':[{'age':40,'wages':0}],'children':[{'age':8} for _ in range(n-1)],'housingCosts':{'monthly':10000,'maximum':v}}} for n in [1,2,3,4,5] for v in [0,563,1000000]],
 'Laki yleisesta asumistuesta 938/2014 section 10; official Kela housing-allowance-income-and-assets table',
 'The supplied housing-cost maximum is bounded by the statutory largest municipality-group ceiling for household size (563/808/1019/1188 plus 148 for each further member), and by zero. Existing allowance income/rate rules are unchanged; this transaction only corrects the input ceiling.', 'NV5 item 8',"'housingCosts' in str(j)")
helper='''/-- ITO section 90(4): qualifying minor-child asset income belongs to the transferor.
The explicit zero-based parent index controls. Absent that fact, higher earned income is a disclosed proxy. -/
def childAttributedInterest (c : Canon) (i : Nat) : Int :=
  let ranked := (c.adults.zipIdx).foldl (fun best (a, n) =>
    if a.wages + a.selfEmployment + a.pension > best.2 then (n, a.wages + a.selfEmployment + a.pension) else best) (0, (0 : Int))
  let kids := (TaxKernel.arrField c.raw "children").toList
  sumInts (kids.map fun k =>
    let idx := TaxKernel.intField k "transferorAdultIndex" (Int.ofNat ranked.1)
    if TaxKernel.intField k "age" < 18 && idx == Int.ofNat i then
      pos (TaxKernel.intField k "childInvestmentIncome") else 0)

'''
ops=[]
p=G/'asiapac/pk/lean/PkTax/Basic.lean';ops.append({'path':str(p),'reps':[['def compute (c : Canon)',helper+'def compute (c : Canon)'],['pod := share c.interest i,','pod := share c.interest i + childAttributedInterest c i,']]})
p=G/'asiapac/pk/lean/PkGlobal/Y2026/Pit.lean';ops.append({'path':str(p),'reps':[['pod := share c.interest i,','pod := share c.interest i + childAttributedInterest c i,']]})
for p in [G/'asiapac/pk/lean/PkGlobal/HouseholdConcepts.lean',C/'CXH/specs/PK.lean']:
 ops.append({'path':str(p),'reps':[['taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit]',
 'taxable := fun _ _ => 0, acts := [.add "interest" .pit] -- Parent attribution is computed once by the native income model.']]})
main=G/'asiapac/pk/lean/PkGlobal/Main.lean';src=main.read_text();i,j=R.main_arg(src)
decl='''/- Missing asset-transfer facts require a stated attribution assumption. -/
def parentAttributionCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if (TaxKernel.arrField g.household.raw "children").toList.any (fun k =>
         TaxKernel.intField k "age" < 18 && TaxKernel.intField k "childInvestmentIncome" > 0 &&
         (TaxKernel.intField k "transferorAdultIndex" (-1) < 0 ||
          TaxKernel.intField k "transferorAdultIndex" >= Int.ofNat g.household.adults.length)) then
        ["1100 grade C: minor-child asset income needs a valid transferorAdultIndex; absent input uses the parent with highest earned income"] else []) }
def datedParentAttributionCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := parentAttributionCoverage d.base, years := d.years.map parentAttributionCoverage }

'''
new=src[:i]+f'(datedParentAttributionCoverage {src[i:j]})'+src[j:];new=new.replace('def main (args',decl+'def main (args',1)
ops.append({'path':str(main),'reps':[[src,new]]})
extra=[]
for v in [4999999,5000000,5000001,8000000]:
 for idx in [None,0,1]:
  k={'age':10,'childInvestmentIncome':v}
  if idx is not None:k['transferorAdultIndex']=idx
  extra.append({'id':f'child-{v}-{idx}','household':{'adults':[{'age':40,'wages':2400000},{'age':40,'wages':600000}],'children':[k]}})
extra += [{'id':'adult-child','household':{'adults':[{'age':40,'wages':2400000},{'age':40,'wages':600000}],'children':[{'age':18,'childInvestmentIncome':8000000}]} }]
write('PK','child-parent-attribution','asiapac/pk',ops,extra,'Income Tax Ordinance 2001 sections 90(4),7B(3)(b); held official FBR consolidated act section 90 read',
 'Qualifying minor-child investment income is attributed in full to the transferor before applying the individual profit-on-debt threshold. It is no longer halved across parents. The transferor index overrides the disclosed higher-earner fallback; adult children retain their independent computation.', 'NV5 item 9',"'childInvestmentIncome' in str(j)")