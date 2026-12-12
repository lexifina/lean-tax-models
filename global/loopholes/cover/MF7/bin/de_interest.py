import json,pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';G=C.parent.parent;ops=[]
for pre in ['DeTax','DeGlobal/Y2026/Pit']:
 p=G/'europe/de/lean'/pre/'Assess.lean'
 ops.append({'path':str(p),'reps':[
 ['  progressionIncome : Int := 0 -- EStG §32b, outside taxable income','  progressionIncome : Int := 0 -- EStG §32b, outside taxable income\n  tariffInterest : Int := 0 -- net capital income governed by EStG §32d(2)(1), euros'],
 ['    let sum := e19 + e18 + e22 + rentShareC + capShareC','    let ordinaryCapital := ct a.tariffInterest\n    let sum := e19 + e18 + e22 + rentShareC + capShareC + ordinaryCapital'],
 ['(e18 + rentShareC + capShareC) (o.g || o.gAlte)','(e18 + rentShareC + capShareC + ordinaryCapital) (o.g || o.gAlte)']]})
 p=G/'europe/de/lean'/pre/'Legacy.lean'
 ops.append({'path':str(p),'reps':[['    pension := field j "pension",','    pension := field j "pension",\n    -- EStG §32d(2)(1): no §20(9) allowance; actual earning expenses under §9 remain deductible.\n    tariffInterest := field j "tariffInterest" - max 0 (field j "tariffInterestExpenses"),']]})
p=G/'europe/de/lean/DeGlobal/Cover.lean'
ops.append({'path':str(p),'reps':[['  let allIncome := isum (as.map (fun a => num a "wages" + num a "selfEmployment" + num a "pension")) +','  let allIncome := isum (as.map (fun a => num a "wages" + num a "selfEmployment" + num a "pension" +\n    num a "tariffInterest" - pos (num a "tariffInterestExpenses"))) +']]})
extra=[]
for amount,cost in [(0,0),(66700,0),(66700,20000),(1000,2000)]:
 extra.append({'id':f'tariff-interest-{amount}-{cost}','household':{'adults':[{'age':45,'wages':50000,'tariffInterest':amount,'tariffInterestExpenses':cost}]}})
for i in [0,1]:
 ads=[{'age':45,'wages':100000},{'age':45,'wages':20000}];ads[i]['tariffInterest']=66700
 extra.append({'id':f'tariff-owner-{i}','household':{'adults':ads,'married':False}})
spec=dict(country='DE',rel='europe/de',tag='tariff-interest-income',patches=ops,extra=extra,
 source='AJ2 item9; official EStG §32d body held in AJ2_source_de_32d.gz',provision='EStG §§32d(2)(1)(b),20(9),9; payer expenses connected with German taxable income',
 reason='Qualifying capital income enters its actual recipient’s ordinary tariff base after actual expenses, outside the flat-rate capital pool and saver allowance. Native assessment, child comparisons and surtaxes remain integrated; earned social-insurance bases are unchanged. Composer payer/ownership classification is a separate following transaction.',
 trigger="'tariffInterest' in str(j)")
(C/'MF7/work/spec/de.tariff-interest-income.json').write_text(json.dumps(spec,indent=1))