import pathlib,json,fcntl,sys,copy,gzip,hashlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';sys.path.insert(0,str(C/'MF7/bin'));import comp_cycle as H
regs=[]
def add(k,r,t,cl,cc,desc,unit=None,values=None):
 d=dict(key=k,record=r,type=t,**{'class':cl},substitutes_for=None,unit=unit,read_by=cc,since='cover-mf7',by='MF7',description=desc)
 if values is not None:d['values']=values
 regs.append(d)
add('priorYearBusinessRevenue','adult','amount','business-income',['PT'],'Gross business receipts of the immediately preceding tax period; CIRS article28 eligibility/continuity.','local currency/prior year')
add('secondPriorYearBusinessRevenue','adult','amount','business-income',['PT'],'Gross receipts of the second preceding tax period for the two-consecutive-period test in CIRS28(6).','local currency/year')
add('priorYearBusinessRegime','adult','enum','regime-election',['PT'],'entry selects the article28(2) entry threshold; simplified selects continued-regime testing under28(6).',values=['entry','simplified'])
add('businessAccountingElected','adult','flag','regime-election',['PT'],'The taxpayer has a binding organized-accounting election under CIRS28; this selects organized accounting.')
add('transferorAdultIndex','child','count','person-attribute',['PK'],'Zero-based index of the adult who transferred the asset producing minor-child investment income, ITO90(4). Absent: disclosed higher-earner attribution assumption.')
add('exemptCategoryIncome','company','amount','capital-income',['PL'],'Part of fund profit identified as exempt income under CIT17(1)(57), excluding its enumerated taxable categories.','PLN/year')
add('weeklyWorkHours','adult','count','person-attribute',['NZ'],'Weekly employee hours for MFTC qualification under ITA2007 ME1; positive employee earnings and20 sole-parent/30 combined couple hours required.','hours/week')
add('mftcQualifyingWeeks','household','count','regime-election',['NZ'],'Number of weeks meeting MFTC conditions, bounded0..52; absent52 once employee-hours conditions are met. Annual income is treated as a steady weekly rate.','weeks/year')
for record in ['flow','transfers[]']:
 add('estateId',record,'enum','transfer',['UK','PH'],'Identity of the death estate. Multiple inheritance records/years require distinct estates until single-estate aggregation is supported.',values=[])
add('tariffInterest','adult','amount','capital-income',['DE'],'Gross interest qualifying for ordinary tariff assessment under EStG32d(2)(1); distinct from the flat-rate household interest pool. Composer derives domestic substantial-shareholder qualification from company payer, at least10percent ownership and deductible expense.','EUR/year')
add('tariffInterestExpenses','adult','amount','capital-income',['DE'],'Actual expenses attributable to tariffInterest under EStG9 and32d(2)(1); unlike flat-rate capital income,20(9) does not exclude the deduction.','EUR/year')
with (C/'locks/composer.lock').open('a') as cl, (C/'registry/.lock').open('a') as rl:
 fcntl.flock(cl,fcntl.LOCK_EX);fcntl.flock(rl,fcntl.LOCK_EX)
 source=(C/'bin/compose.py').read_text();mod=H.load(source,'registry_check');rows=[json.loads(x) for x in (C/'CP/regress/scen.jsonl').read_text().splitlines() if x.strip()]
 assert len(rows)==1025
 stable=H.sha_exes();before=mod.compose_all(copy.deepcopy(rows),year=2026,jobs=2,explain=True,lines=True)
 path=C/'registry/inputs.jsonl';existing=[json.loads(x) for x in path.read_text().splitlines() if x.strip()]
 new=[]
 for r in regs:
  same=[x for x in existing if x.get('key')==r['key'] and x.get('record')==r['record']]
  if any(set(r['read_by'])<=set(x.get('read_by',[])) for x in same):continue
  if same:r['extends']=True
  new.append(r)
 with path.open('a') as f:
  for r in new:f.write(json.dumps(r)+'\n')
 after=mod.compose_all(copy.deepcopy(rows),year=2026,jobs=2,explain=True,lines=True)
 assert stable==H.sha_exes(),'concurrent executable update'
 changed=[rows[i].get('id') for i,(a,b) in enumerate(zip(before,after)) if json.dumps(a,separators=(',',':'))!=json.dumps(b,separators=(',',':'))]
 result=dict(appended=len(new),entries=new,CP_lines=len(rows),CP_changed=changed,scope='Registry metadata only; current composer/source and stable executables before and after append.')
 (C/'MF7/work/checks/registry-interest.json').write_text(json.dumps(result,indent=2))
 assert not changed,changed
 print(json.dumps(result),flush=True)