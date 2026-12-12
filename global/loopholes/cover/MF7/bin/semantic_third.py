import json,pathlib,subprocess,copy,gzip
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';W=C/'MF7/work';M=json.loads((C/'data/meta.json').read_text());results=[]
def run(cc,y,rows):
 p=subprocess.run(['nice','-n','10',M[cc]['exe'],'--global'],input=''.join(json.dumps(dict(r,id=f'check-{i}',year=y))+'\n' for i,r in enumerate(rows)),text=True,capture_output=True,check=True)
 out=[json.loads(x) for x in p.stdout.splitlines()];assert len(out)==len(rows);return out
def record(name,cc,y,ok,rows,outputs,expl):
 results.append(dict(name=name,country=cc,year=y,pass_=bool(ok),inputs=rows,outputs=outputs,compares=expl));print(name,y,bool(ok),flush=True)
oldLimits=[23514,39192,47031,54869,69242,83610,107128,129336]
newLimits=[24149,40250,48301,56350,71112,85867,110020,132828]
oldPrimary=[[14381,15818,17258],[12294,13591,14880],[9371,10473,11573],[7391,8433,9495],[6043,7052,8055],[3829,4792,5750],[2874,3829,4792],[2502,3460,4416]]
newPrimary=[[14769,16245,17724],[12626,13958,15282],[9624,10756,11885],[7591,8661,9751],[6206,7242,8272],[3932,4921,5905],[2952,3932,4921],[2570,3553,4535]]
def monthly(lim,pri,secs,p,n,age):
 cls=sum(x<p for x in lim)
 if cls==8:return 0
 row=secs[cls-6] if age>=15 and cls>=6 else pri[cls]
 return sum(row[min(i,2)] for i in range(n))
for y in [2025,2026]:
 spec=json.loads((W/'spec/no.share-debt-allocation.json').read_text());rows=spec['extra'];out=run('NO',y,rows)
 exp=6850 if y==2025 else 5450
 record('share-debt-pool','NO',y,[o['byOecd'].get('4200',0) for o in out]==[exp,exp,exp,0],rows,out,'Official mixed-asset example with deposits raised to2.2m:8m gross assets,4.2m taxable values, debt reduction1.8m*1m/8m*20%=45000; net wealth2445000, tax6850/5450. Moving the secured-debt record does not change the statutory pool.')
 rows=[]
 for wage in [0,50000]:
  for gross,cost in [(66700,0),(66700,20000),(1000,2000)]:
   rows += [{'household':{'adults':[{'age':45,'wages':wage,'tariffInterest':gross,'tariffInterestExpenses':cost}]}},{'household':{'adults':[{'age':45,'wages':wage}],'rentalIncome':gross-cost}}]
 out=run('DE',y,rows)
 record('tariff-interest-ordinary-assessment','DE',y,all(out[i]['total']==out[i+1]['total'] and out[i]['benefits']==out[i+1]['benefits'] for i in range(0,len(out),2)),rows,out,'Qualifying interest net of actual expenses matches an equal independent ordinary non-wage income base for an adult45, including a net loss. It must not consume the saver allowance or become wage/social income.')
 if y==2026:
  rows=[]
  for age in [10,16]:
   for n in [1,2,3,4]:
    for wage in range(0,200001,5000):rows.append({'household':{'married':True,'adults':[{'age':45,'wages':wage},{'age':43}],'children':[{'age':age} for _ in range(n)]}})
  out=run('SI',y,rows);fail=[];classes=set()
  for i,(r,o) in enumerate(zip(rows,out)):
   d=o['pit']['detail'];p=d['incomePerPersonMonthlyCents'];n=len(r['household']['children']);age=r['household']['children'][0]['age'];classes.add(sum(x<p for x in newLimits)+1)
   j=monthly(oldLimits,oldPrimary,[[3627,4583,6245],[2879,3837,5018]],p,n,age)
   m=monthly(newLimits,newPrimary,[[3725,4707,6414],[2957,3941,5153]],p,n,age)
   lf=62016 if n>=4 else 51035 if n==3 else 0
   expected=(2*j+10*m+lf+50)//100
   if d['childBenefitJanFebMonthlyCents']!=j or d['childBenefitMonthlyCents']!=m or o['benefits']!=expected:fail.append(dict(row=i,expected=[j,m,expected],got=[d['childBenefitJanFebMonthlyCents'],d['childBenefitMonthlyCents'],o['benefits']]))
  record('dated-benefit-tables','SI',y,not fail and classes==set(range(1,10)),rows,out,'328 household cases, 984 assertions: independently transcribed official GOV.SI tables by both school bands and child ranks; 2months old +10months new plus510.35/620.16 annual large-family amount. All8 classes and above-ceiling covered. Uses reported net-income base solely to isolate table/calendar correctness, not to certify prior-year income or eligibility.')
  print('SI details',len(rows),len(rows)*3,sorted(classes),fail[:3])
(W/'checks/semantic-third.json').write_text(json.dumps(results,indent=1));assert all(x['pass_'] for x in results),'semantic assertion failed'