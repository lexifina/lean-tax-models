import pathlib,json,sys
C=pathlib.Path(".") / 'global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
G=pathlib.Path(R.G)
def spec(cc,tag,rel,ops,extra,prov,reason,source,trigger):
 (C/'MF7/work/spec'/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,tag=tag,rel=rel,patches=ops,extra=extra,provision=prov,reason=reason,source=source,trigger=trigger),indent=1))
p=G/'europe/sk/lean/SkGlobal/Y2026/Pit/Params.lean'
new='''/-- Socialna poistovna official table effective 1 January 2026; 2024 average wage EUR 1524. -/
def seSocialMin2026 : Int := 91440
def seSocialMax2026 : Int := 1676400
/-- Ordinary July 2026 reassessment: special base applies above EUR 2876.90 through EUR 9144;
see Socialna poistovna, Poistne SZCO od 1 jula 2026 a mikroodvod. -/
def seMicroThreshold2026 : Int := 287690
def seOrdinaryThreshold2026 : Int := 914400
def seMicroBase2026 : Int := 39624

'''
ops=[{'path':str(p),'reps':[['def seCoef : Int := 1486',new+'def seCoef : Int := 1486']]}]
p=G/'europe/sk/lean/SkGlobal/Y2026/Pit/Social.lean'
ops.append({'path':str(p),'reps':[['min (max ((pos profit * 1000) / (seCoef * 12)) socMinMonthly) (pos (socMaxMonthly - eeVz))','min (max ((pos profit * 1000) / (seCoef * 12)) seSocialMin2026) (pos (seSocialMax2026 - eeVz))'],
 ['if seThreshold < receipts then 12 * seSocialMonth (seVzMonthly profit eeVz) else 0',
 '''-- Existing-business, stable-receipts case; ordinary reassessment on 1 July.
  let full := seSocialMonth (seVzMonthly profit eeVz)
  let first := if seThreshold < receipts then 6 * full else 0
  let later := if receipts > seOrdinaryThreshold2026 then 6 * full
    else if receipts > seMicroThreshold2026 then
      6 * seSocialMonth (min seMicroBase2026 (pos (seSocialMax2026 - eeVz))) else 0
  first + later''']]})
main=G/'europe/sk/lean/SkGlobal/Main.lean';src=main.read_text();i,j=R.main_arg(src)
decl='''/- Calendar-year 2026 social contributions require a business history for non-stationary cases. -/
def socialHistoryCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.household.year == 2026 && g.household.adults.any (fun a => a.selfEmployment != 0) then
        ["2100 incomplete: 2026 self-employed social contributions assume an existing business, stable prior-year receipts and profit, and ordinary July reassessment; starts, interruptions and extended filing periods require history"] else []) }
def datedSocialHistoryCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := socialHistoryCoverage d.base, years := d.years.map socialHistoryCoverage }

'''
newsrc=src[:i]+f'(datedSocialHistoryCoverage {src[i:j]})'+src[j:];newsrc=newsrc.replace('def main (args',decl+'def main (args',1)
ops.append({'path':str(main),'reps':[[src,newsrc]]})
spec('SK','social-calendar-2026','europe/sk',ops,[{'id':f'social-{v}','household':{'adults':[{'age':45,'selfEmployment':v}]}} for v in [0,2876,2877,7000,8580,8581,9144,9145,20000,400000]],
 'Act 461/2003 social-insurance bases; official Socialna poistovna tables January 2026 and July 2026 reassessment guidance',
 'The 2026 social base floor/ceiling is 914.40/16764 per month. In the existing-business steady case, January-June retains the 8580 receipts test, while July-December uses the official 2876.90 insurance threshold and 9144 normal-base threshold, with special monthly base 396.24 below the latter. Missing business history is explicitly incomplete. The 2025 model and health-insurance parameters are unchanged.', 'NV5 item 7 plus official 2026 source clarification',"j.get('year',j.get('household',{}).get('year')) == 2026")
p=G/'europe/de/lean/DeGlobal/Cover.lean'
old='let net := pos (isum (as.map (fun a => num a "wages" + num a "selfEmployment")) - jsonIncomeTax pj - num pj "employeeSocial") / 12'
new='''let allIncome := isum (as.map (fun a => num a "wages" + num a "selfEmployment" + num a "pension")) +
    pos (num h "interest") + pos (num h "dividends") + pos (num h "rentalIncome") + pos (num h "capitalGains")
  let net := pos (allIncome - jsonIncomeTax pj - num pj "employeeSocial") / 12'''
old2='''      let u := m.unsupported args g
      if erbOverride g then'''
new2='''      let u := m.unsupported args g ++
        (if flag g.household.raw "buergergeldClaim" then
          ["1100 incomplete: basic-support asset eligibility, dated asset allowances and local reasonable housing costs are not fully computed"] else [])
      if erbOverride g then'''
spec('DE','basic-support-income','europe/de',[{'path':str(p),'reps':[[old,new],[old2,new2]]}],
 [{'id':f'support-{key}-{v}','household':dict({'adults':[{'age':40,'wages':0}],'buergergeldClaim':True,'buergergeldHousingCosts':12000},**{key:v})} for key in ['interest','dividends','rentalIncome','capitalGains'] for v in [0,100000]],
 'SGB II sections 9,11; official text retrieved 200. Sections 12 and22 require effective-date and local facts still open.',
 'The basic-support income test now includes capital receipts, rent and pensions before deducting income tax and social contributions. Earned-income disregards remain limited to wages/business income. Every claim is explicitly incomplete pending the dated asset and reasonable-housing assessment; this is a partial correction, not a complete eligibility implementation.', 'NV4 ME4',"j.get('household',j).get('buergergeldClaim') is True")
spec('DE','foundation-record-kind','europe/de',[{'path':str(p),'reps':[['if flag r "deErbersatzsteuer" then','if flag r "deErbersatzsteuer" && t.kind == .inheritance && str r "relation" != "unrelated" && str r "relation" != "" then']]}],
 [{'id':f'foundation-{kind}-{rel}-{flag}','household':{'adults':[{'age':50}]},'transfers':[{'kind':kind,'relation':rel,'value':1000000,'deErbersatzsteuer':flag}]} for kind in ['gift','inheritance'] for rel in ['child','unrelated'] for flag in [False,True]],
 'ErbStG sections 1(1)4,15(2); official section15 retrieved 200',
 'The periodic family-foundation assessment flag cannot recategorize a lifetime endowment or a transfer to an unrelated recipient. Such records retain the normal gift/inheritance calculation for their stated relationship.', 'AJ1 item 9',"'deErbersatzsteuer' in str(j)")