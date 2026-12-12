import json,pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';G=C.parent.parent;W=C/'MF7/work/spec';W.mkdir(exist_ok=True)
def save(cc,rel,tag,patches,source,provision,reason,extra,trigger):
 (W/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,rel=rel,tag=tag,patches=patches,source=source,provision=provision,reason=reason,extra=extra,trigger=trigger),indent=1))
def patch(path,a,b):return {'path':str(path),'reps':[[a,b]]}

for cc,rel,ns,old,new,tag,source,provision,reason,extra,trigger in [
 ('NL','europe/nl','NlGlobal','taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .pit]',
  'taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income]', 'housing-social','NV4 ME9',
  'Wet LB art.13; Wfsv art.16; Zvw arts.42-43',
  'Individually taxed employer housing is included in the employee and employer social-insurance bases as well as income tax.',
  [{'id':'housing-income','household':{'adults':[{'age':45,'wages':30000,'employerHousingValue':30000}]}}],
  "'employerHousingValue' in str(j)"),
 ('NZ','asiapac/nz','NzGlobal','taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .pit]',
  'taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income]', 'housing-acc','NV5 item 6',
  'Income Tax Act 2007 CE 1(1B), RD 3; Accident Compensation Act 2001 s.11',
  'Employer accommodation is a PAYE income payment and enters the ACC earnings base, subject to the existing annual cap.',
  [{'id':'housing-income','household':{'adults':[{'age':45,'wages':30000,'employerHousingValue':30000}]}}],
  "'employerHousingValue' in str(j)"),
 ('CZ','europe/cz','CzGlobal',
  'taxable := fun h _ => min (num h "homeLoanInterest") 150000, acts := [.deduct],\n    against := ["wages", "selfEmployment", "pension", "rentalIncome*7000", "incomes:rent*7000"]',
  'taxable := fun h _ => min (num h "homeLoanInterest") 150000, acts := [.alias "czMortgageInterest"]', 'mortgage-base','NV4 ME5',
  'ZDP §15(3)-(4), §35c(4)',
  'Mortgage interest uses the native tax-base deduction; gross employment income and the child-bonus eligibility threshold remain intact.',
  [{'id':f'interest-{v}','household':{'adults':[{'age':45,'wages':194914}],'children':[{'age':8}],'homeLoanInterest':v}} for v in (70071,70129)],
  "'homeLoanInterest' in str(j)"),
 ('DE','europe/de','DeGlobal','taxable := fun a _ => num a "terminationPayment", acts := [.spread "wages" 5]',
  'taxable := fun a _ => num a "terminationPayment", acts := [.spread "rentalIncome" 5]', 'termination-income','NV4 ME1',
  'EStG §24 Nr.1(a), §34(1); SGB IV §8',
  'The one-fifth tariff increment enters ordinary non-wage taxable income; it cannot become minijob wages or attract wage deductions.',
  [{'id':f'termination-{v}','household':{'adults':[{'age':45,'terminationPayment':v}]}} for v in (36154,36187,100000)],
  "'terminationPayment' in str(j)")]:
 paths=[G/rel/'lean'/ns/'HouseholdConcepts.lean', C/'CXH/specs'/f'{cc}.lean']
 save(cc,rel,tag,[patch(p,old,new) for p in paths],source,provision,reason,extra,trigger)

path=G/'europe/ie/lean/IeGlobal/Cover.lean'
old='''     (statute := "TCA 1997 s. 118 (5), (5H) as amended by FA 2024 (no BIK up to 100 % of the emoluments from that employer)")]'''
new=old+'''
  ++ (let er := num (Y.pit args h') "employerSocial" - num (Y.pit args h) "employerSocial"
      if er == 0 then [] else
      [flatCharge .sscEmployer "Employer PRSI on employer PRSA contributions above emoluments" er
        (bearer := .employer) (level := .social) (base := isum (xs.map (fun (a, _) => excess a)))
        (statute := "Social Welfare Consolidation Act 2005 ss.13-14; TCA 1997 s.118(5H): taxable benefits in kind enter Class A reckonable earnings")])'''
save('IE','europe/ie','prsa-employer',[patch(path,old,new)],'AJ1 item 6','TCA 1997 s.118(5H); Social Welfare Consolidation Act 2005 ss.13-14',
 'The existing annual Class A payroll calculation is recomputed with the taxable PRSA excess, and its employer contribution delta is booked once.',
 [{'id':f'prsa-{v}','household':{'adults':[{'age':45,'wages':50000,'employerPrsaContribution':v}]}} for v in (0,50000,100000)],
 "'employerPrsaContribution' in str(j)")

path=G/'asiapac/au/lean/AuGlobal/Cover.lean'
save('AU','asiapac/au','trust-default',[{'path':str(path),'reps':[
 ['(`presentEntitlementBp`, default all)','(`presentEntitlementBp`, default zero)'],
 ['min 10000 (intField c "presentEntitlementBp" 10000)','min 10000 (pos (intField c "presentEntitlementBp" 0))']]}],
 'AJ1 item 2','ITAA 1936 ss.97,99A; ITRA 1986 s.12',
 'Absent present entitlement leaves the ordinary trust net income assessable to the trustee at the existing 47 percent rate. The absent input now agrees with explicit zero.',
 [{'id':'trust-absent','entity':'company','entityKind':'trust','company':{'profit':100000}},
  {'id':'trust-zero','entity':'company','entityKind':'trust','company':{'profit':100000,'presentEntitlementBp':0}},
  {'id':'trust-full','entity':'company','entityKind':'trust','company':{'profit':100000,'presentEntitlementBp':10000}}],
 "j.get('entityKind')=='trust'")
print('Prepared source corrections: AU, NL, NZ, CZ, DE, IE')
