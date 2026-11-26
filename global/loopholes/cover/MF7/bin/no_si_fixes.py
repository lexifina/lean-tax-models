import json,pathlib
C=pathlib.Path(".") / 'global/loopholes/cover';G=C.parent.parent;W=C/'MF7/work/spec'
def save(cc,rel,tag,patches,reason,extra,trigger,provision,source):
 (W/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,rel=rel,tag=tag,patches=patches,reason=reason,extra=extra,trigger=trigger,provision=provision,source=source),indent=1))
p=G/'europe/no/lean/NoGlobal/Cover.lean';s=p.read_text();start=s.index('def forAssets');end=s.index('def wrapFam',start)
new='''/-- Skatteloven §4-19(2)-(3): common asset/debt pool for a single person or jointly assessed spouses.
The supported allocation here is primary/secondary dwellings, listed shares and bank deposits.
Unlisted-company underlying values, business categories and foreign-property allocation remain outside this path. -/
def debtPoolSupported (g : CanonGlobal) : Bool :=
  (g.household.adults.length ≤ 1 || g.household.married) &&
  g.assets.all (fun a => a.kind == .home || a.kind == .listedShares || a.kind == .deposits)

def forAssets (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD "assets")
  if js.length != g.assets.length then g else
  let assets := (g.assets.zip js).map fun (a, j) =>
    if has j "marketValue" then let v := pos (intField j "marketValue"); { a with value := v, assessed := formuesverdi a.kind j v } else a
  let debt := isum (assets.map (fun a => pos a.debt))
  let total := isum (assets.map (fun a => pos a.value))
  let shares := isum ((assets.zip js).map fun (a, j) =>
    if a.kind == .listedShares && has j "marketValue" then pos a.value else 0)
  let reduction := if debtPoolSupported g && total > 0 then debt * shares * 2000 / (total * 10000) else 0
  -- WealthTax consumes the aggregate debt only. Store the adjusted pool once, without per-record rounding.
  { g with assets := if reduction == 0 then assets else
      assets.zipIdx.map (fun (a, i) => { a with debt := if i == 0 then pos (debt - reduction) else 0 }) }

'''
oldnote='formuesverdi from marketValue: primary home 25 % to NOK 10 million and 70 % above, shares and business assets 80 %; the debt reduction of § 4-19 not applied'
newnote='formuesverdi from marketValue: primary home 25 % to NOK 10 million and 70 % above; listed shares 80 %. Section 4-19 debt allocation is implemented for domestic dwellings, listed shares and deposits in a single-person or joint-spouse pool. Incomplete for other categories: unlisted-company underlying values, business asset classification, foreign property and separate-owner allocation require further facts.'
assets=[{'kind':'home','marketValue':4800000,'value':4800000,'debt':1800000},{'kind':'listedShares','marketValue':1000000,'value':1000000},{'kind':'deposits','value':2200000}]
extra=[]
for idx in range(3):
 x=json.loads(json.dumps(assets))
 for j,a in enumerate(x):a['debt']=1800000 if j==idx else 0
 extra.append({'id':f'debt-location-{idx}','household':{'adults':[{'age':45}]},'assets':x})
extra.append({'id':'official-example','household':{'adults':[{'age':45}]},'assets':[{**x,'value':200000} if x['kind']=='deposits' else x for x in assets]})
save('NO','europe/no','share-debt-allocation',[{'path':str(p),'reps':[[s[start:end],new],[oldnote,newnote]]}],
 'Debt is allocated using the full value of domestic dwellings, listed shares and deposits; only the listed-share fraction is reduced by 20 percent. The primary-home valuation discount does not reduce its debt deduction. The correction is confined to single-person and jointly assessed spouse pools; other asset categories remain incomplete.',extra,"'marketValue' in str(j)",
 'Skatteloven §§4-12(1),4-19(1)-(3), current provision last amended2023; applies2025/2026',
 'AJ3; Lovdata official §4-19 body and Skatteetaten valuation-discount worked example, saved MF7/work/sources/no-law419 and no-debt')
p=G/'europe/si/lean/SiGlobal/Y2026/Pit/Years.lean';s=p.read_text()
cb='''/-- GOV.SI, Otroski dodatek, applications from 1 February / entitlement from 1 March 2026;
Pravice velikih druzin: annual three/four-child amounts510.35/620.16 euros. Source copies MF7/work/sources.
Reference-period income, renewal dates and eligibility remain explicit limitations of Basic.compute. -/
def cb2026 : CBT :=
  { limits := [24149, 40250, 48301, 56350, 71112, 85867, 110020, 132828],
    prim := [[14769, 16245, 17724], [12626, 13958, 15282], [9624, 10756, 11885], [7591, 8661, 9751],
             [6206, 7242, 8272], [3932, 4921, 5905], [2952, 3932, 4921], [2570, 3553, 4535]],
    sec7 := [3725, 4707, 6414], sec8 := [2957, 3941, 5153], lf3 := 51035, lf4 := 62016 }

'''
ops=[{'path':str(p),'reps':[['/-- The table in force from 1 March of year `y` (2022-2025). -/',cb+'/-- The table in force from 1 March of year `y` (2022-2026). -/'],
 ['  if y = 2022 then cb2022 else if y = 2023 then cb2023 else if y = 2024 then cb2024 else cb2025','  if y = 2026 then cb2026 else if y = 2022 then cb2022 else if y = 2023 then cb2023 else if y = 2024 then cb2024 else cb2025'],
 ['if y = 2025 then cb2024 else cbFor y','if y = 2025 then cb2024 else if y = 2026 then cb2025 else cbFor y']]}]
p=G/'europe/si/lean/SiGlobal/Y2026/Pit/Basic.lean'
ops.append({'path':str(p),'reps':[['OZP from 1 March 2026, child benefit Sklep from 1 March 2026, minimum wage','OZP from 1 March 2026, minimum wage'],
 ['tax year 2026: FURS Lestvica 2026 (schedule and allowances);','tax year 2026: child-benefit 2026 tables from GOV.SI apply March-December and2025 tables January-February under the stationary annual illustration; incomplete for application/renewal dates and the July2026 lone-parent definition. FURS Lestvica2026 (schedule and allowances,A);']]})
p=G/'europe/si/lean/SiGlobal/Y2026/Model.lean'
ops.append({'path':str(p),'reps':[['OZP from 1. 3. 2026, child benefit Sklep from 1. 3. 2026, minimum wage','child benefit: official2026 March tables, January-February2025 tables; reference-income and application history remain incomplete. OZP from 1.3.2026, minimum wage']]})
extra=[]
for n in [1,2,3,4]:
 for wage in [0,20000,40000,60000,100000]:
  extra.append({'id':f'benefit-{n}-{wage}','household':{'married':True,'adults':[{'age':45,'wages':wage},{'age':43}],'children':[{'age':10} for _ in range(n)]}})
save('SI','europe/si','child-benefit-table-2026',ops,
 'The2026 key uses official2026 limits and monthly child-benefit amounts from March, with2025 amounts for January-February, plus the official2026 annual large-family amounts.2025 calculations are unchanged. Application/renewal dates, prior-year income, assets and the July2026 lone-parent definition remain incomplete; the annual result remains a stationary illustration.',extra,
 "j.get('year')==2026 or j.get('household',{}).get('year')==2026",
 'ZUPJS22; ZUTPG3; ZSDP-1 77; GOV.SI 2026 child-benefit and large-family tables',
 'NV6 SI; new/r5/NV6/work/sources/si_benefit.html.gz (official GOV.SI200); MF7/work/sources/si-largefamily-correct (official GOV.SI200)')
print('Prepared NO and SI specs')