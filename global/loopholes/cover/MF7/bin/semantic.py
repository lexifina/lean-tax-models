import json,pathlib,subprocess,copy
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';W=C/'MF7/work';M=json.loads((C/'data/meta.json').read_text());results=[]
def run(cc,y,rows):
 raw=''.join(json.dumps(dict(r,id=f'check-{i}',year=y))+'\n' for i,r in enumerate(rows))
 p=subprocess.run(['nice','-n','10',M[cc]['exe'],'--global'],input=raw,text=True,capture_output=True,check=True)
 out=[json.loads(x) for x in p.stdout.splitlines()];assert len(out)==len(rows)
 return out
def check(name,cc,y,rows,predicate,explanation):
 os=run(cc,y,rows);ok=predicate(os);results.append(dict(name=name,country=cc,year=y,pass_=bool(ok),compares=explanation,inputs=rows,outputs=os));print(name,y,ok,[o.get('total') for o in os],flush=True)
for y in [2025,2026]:
 check('oas-full-recovery','CA',y,[{'household':{'adults':[{'age':70,'wages':250000,'oasPension':v}]}} for v in [0,10000]],lambda o:o[1]['total']-o[0]['total']==10000,'Full Part I.2 recovery adds exactly the pension; independent expectation from section60(w) deduction, not another patch output.')
 check('positive-gain-flag','UK',y,[{'household':{'adults':[{'age':45,'wages':50000}]},'disposals':[{'kind':'unlistedShares','proceeds':150000,'cost':50000,'heldMonths':60,'shareLossReliefClaim':v}]} for v in [False,True]],lambda o:o[0]['total']==o[1]['total'],'A loss-relief flag cannot change tax on a positive gain.')
 check('fund-categories','PL',y,[{'entity':'company','entityKind':'fund','company':dict({'profit':100000},**v)} for v in [{},{'exemptCategoryIncome':40000},{'fundRulesBefore2017':True}]],lambda o:[x['total'] for x in o]==[19000,11400,0],'Independent 19% times 100000/60000/0 taxable bases.')
 check('housing-cap','FI',y,[{'household':{'adults':[{'age':40}],'housingCosts':{'monthly':1000000,'maximum':v}}} for v in [563,1000000]],lambda o:o[0]['benefits']==o[1]['benefits'],'Oversized supplied maximum equals the official one-person maximum563.')
 check('transferor-attribution','PK',y,[{'household':{'adults':[{'age':40,'wages':2400000},{'age':40,'wages':600000}],'children':[dict({'age':10,'childInvestmentIncome':8000000},**v)]}} for v in [{},{'transferorAdultIndex':0},{'transferorAdultIndex':1}]],lambda o:o[0]['total']==o[1]['total'] and o[1]['total']!=o[2]['total'],'Default agrees with actual higher-earner transferor; identifying the other parent changes that individual assessment.')
 check('ordinary-aggregation','IN',y,[{'household':{'adults':[{'age':45,'wages':5000000}],'rentalIncome':1000000},'incomes':[{'kind':'reitDistribution','component':'repayment','amount':700000,'issuePrice':0}]},{'household':{'adults':[{'age':45,'wages':5000000}],'interest':1400000}}],lambda o:o[0]['total']==o[1]['total'],'Rent less statutory30% plus REIT ordinary income equals one ordinary base of1400000; tests the correct registered REIT input kind.')
 check('progression-monotonic','DE',y,[{'household':{'married':True,'adults':[{'age':40,'wages':66700,'deProgressionIncome':v},{'age':40,'wages':33350}],'children':[{'age':4},{'age':8}]}} for v in [0,1999,2000,4000,4247,4251,6000,10000]],lambda o:all(a['total']<=b['total'] for a,b in zip(o,o[1:])),'Statutory positive progression-income monotonicity across both reported branch thresholds.')
 check('severance-benefit-income','NL',y,[{'household':{'adults':[{'age':40,'wages':w,'severanceToOwnCompany':s}],'children':[{'age':4},{'age':8}]}} for w,s in [(20000,50000),(70000,0)]],lambda o:o[0]['benefits']==o[1]['benefits'],'Taxable severance and equal assessed cash income give equal household benefits.')
 (W/'checks/semantic.json').write_text(json.dumps(results,indent=1))
assert all(x['pass_'] for x in results),[x['name'] for x in results if not x['pass_']]