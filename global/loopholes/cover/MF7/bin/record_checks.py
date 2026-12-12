import json,pathlib,sys
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
G=pathlib.Path(R.G)
def write(cc,tag,rel,ops,extra,provision,reason,trigger):
 (C/'MF7/work/spec'/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,tag=tag,rel=rel,patches=ops,extra=extra,provision=provision,reason=reason,source='AJ1 item 9' if cc!='PL' else 'AJ1 item 4',trigger=trigger),indent=1))
p=G/'europe/lu/lean/LuGlobal/Cover.lean'
write('LU','reserve-eligibility','europe/lu',[{'path':str(p),'reps':[['if has c "equalisationReserve" then min','if has c "equalisationReserve" && (flagged g "reinsurance" || strField g.raw "entityKind" == "reinsurer") then min']]}],
 [{'id':f'reserve-{k}','entity':'company','entityKind':k,'company':{'profit':100000,'equalisationReserve':{'addition':50000,'maximum':50000}}} for k in ['company','reinsurer']],
 'LIR art.167(1)1 (technical provisions of insurance/reinsurance undertakings); RGD 5 December 2007; registry scope reinsurance company',
 'The equalisation provision deduction requires an identified reinsurance undertaking (entityKind reinsurer or company.flags reinsurance). An ordinary company can no longer claim the deduction by supplying the amount alone.',"'equalisationReserve' in str(j)")
p=G/'americas/us/lean/UsGlobal/CapitalX.lean'
write('US','contract-record-kind','americas/us',[{'path':str(p),'reps':[['if jb j "section1256Contract" then','if jb j "section1256Contract" && (d.kind == .listedShares || d.kind == .other) then']]}],
 [{'id':f'contract-{k}-{flag}','household':{'adults':[{'age':45,'wages':300000}]},'disposals':[{'kind':k,'proceeds':300000,'cost':100000,'heldMonths':3,'section1256Contract':flag}]} for k in ['home','realEstate','business','listedShares','other'] for flag in [False,True]],
 '26 USC section 1256(b)(1)-(2), official GovInfo text retrieved 200',
 'Section 1256 classification is limited to financial-contract records. Home, real-property and business-asset records retain their ordinary disposal classification regardless of the contract flag; financial-contract witnesses preserve 60/40 treatment.',"'section1256Contract' in str(j)")
p=G/'europe/pl/lean/PlGlobal/Cover.lean'
write('PL','fund-income-category','europe/pl',[{'path':str(p),'reps':[['(pos (intField (co g) "taxableCategoryIncome"))','(pos (intField (co g) "taxableCategoryIncome" (pos (g.company.profit - pos (intField (co g) "exemptCategoryIncome")))))']]}],
 [{'id':f'fund-{mode}','entity':'company','entityKind':'fund','company':dict({'profit':100000},**v)} for mode,v in [('current',{}),('historical',{'fundRulesBefore2017':True}),('exempt',{'exemptCategoryIncome':100000}),('mixed',{'exemptCategoryIncome':40000}),('explicit',{'taxableCategoryIncome':20000})]],
 'Polish CIT Act art.17(1)(57), taxable category exclusions and historical pre-2017 exemption',
 'An unclassified fund operating profit is the default taxable-category base. Explicit exempt-category income reduces that base; an explicit taxableCategoryIncome continues to control. The existing pre-2017 rule flag exempts the whole base only when selected.',"j.get('entityKind') == 'fund'")