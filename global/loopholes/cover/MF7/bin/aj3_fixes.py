import json,pathlib,re
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';G=C.parent.parent;W=C/'MF7/work/spec'
def save(cc,rel,tag,ops,provision,reason,extra):
 (W/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,rel=rel,tag=tag,patches=ops,source='AJ3 concrete defects',provision=provision,reason=reason,extra=extra),indent=1))
p=G/'europe/uk/lean/UkGlobal/Cover.lean'
save('UK','europe/uk','share-loss-flag',[{'path':str(p),'reps':[
 ['flag r "spreadBet" || flag r "shareLossReliefClaim" || flag r "deeplyDiscountedSecurity"',
  'flag r "spreadBet" || (flag r "shareLossReliefClaim" && d.gain < 0) || flag r "deeplyDiscountedSecurity"']]}],
 'ITA 2007 ss.131-132; TCGA 1992 ss.1,16(2)',
 'A share-loss-relief election cannot remove a positive chargeable gain. Negative eligible share losses retain their existing income-relief path.',
 [{'id':f'share-{v}-{flag}','household':{'adults':[{'age':45,'wages':60000}]},'disposals':[{'kind':'unlistedShares','proceeds':v,'cost':100000,'heldMonths':36,'shareLossReliefClaim':flag}]} for v in (20000,200000) for flag in (False,True)])
ops=[]
for path,which,allow,band in [(G/'europe/no/lean/NoGlobal/Wealth.lean','p6formue',3520000,37880000),
                            (G/'europe/no/lean/NoGlobal/Y2026/Wealth.lean','formue26',3800000,39200000)]:
 s=path.read_text();new=s.replace('(0, 1000)', '(0, 100)').replace(', 1100)', ', 110)')
 new=new.replace(f'{{ {which} with allowance := {allow} }}', f'{{ {which} with allowance := {allow}, sched := Schedule.ofList [(0, 100), ({band}, 110)] }}')
 new=re.sub(r'^  \+\+ \(if g.household.married then \["4200 spouses:.*\n','',new,flags=re.M)
 new=re.sub(r'(#guard[^\n]* == )(\d+)',lambda m:m.group(1)+str(int(m.group(2))//10),new)
 ops.append({'path':str(path),'reps':[[s,new]]})
save('NO','europe/no','wealth-rate-units',ops,'Stortingets skattevedtak 2025 and 2026 §§2-1,2-3; kernel basis-point convention',
 'The combined wealth rates are 100/110 basis points (1/1.1 percent), with both allowance and upper-band threshold doubled for jointly assessed spouses. The obsolete spouse-band limitation note is removed.',
 [{'id':f'deposit-{v}-{married}','household':{'adults':[{'age':45}]+([{'age':43}] if married else []),'married':married},'assets':[{'kind':'deposits','value':v}]} for v in (1760000,2760000,2900000,30000000,50000000) for married in (False,True)])
ops=[]
for pre in ('','UsGlobal/Y2026/Pit/'):
 root=G/'americas/us/lean'/pre
 ops += [{'path':str(root/'TaxCode/Individual/Household.lean'),'reps':[
   ['  netRentalIncome : Int := 0','  niitExcludedPlanGain : Int := 0 -- IRC 1411(c)(5), IRS Form 8960 line 5b: plan-security NUA\n  netRentalIncome : Int := 0']]},
 {'path':str(root/'TaxCode/Individual/A/AGI.lean'),'reps':[
   ['max 0 (h.taxableInterest + h.ordinaryDividends + max 0 (h.shortTermGains + h.longTermGains))',
    'max 0 (h.taxableInterest + h.ordinaryDividends + max 0 (h.shortTermGains + h.longTermGains - max 0 h.niitExcludedPlanGain))']]},
 {'path':str(root/'Compare/Us.lean'),'reps':[
   ['      pensions := sumP (fun p => p.pension + Compare.Extra.pos p.x.lumpSumEmployerStockBasis),',
    '''      niitExcludedPlanGain := sumP (fun p => if p.x.employerStockSoldSameYear then
        Compare.Extra.pos (p.x.lumpSumEmployerStockValue - p.x.lumpSumEmployerStockBasis) else 0),
      pensions := sumP (fun p => p.pension + Compare.Extra.pos p.x.lumpSumEmployerStockBasis),''']]}]
save('US','americas/us','plan-security-niit',ops,'IRC 1411(c)(5); IRS Form 8960 instructions, line 5b worksheet item (e)',
 'Net unrealized appreciation in employer securities distributed from a qualified plan retains capital-gains treatment but is excluded from the NIIT net-gain component.',
 [{'id':f'plan-sale-{flag}','household':{'adults':[{'age':65,'wages':300000,'lumpSumEmployerStockValue':400000,'lumpSumEmployerStockBasis':100000,'employerStockSoldSameYear':flag}]}} for flag in (False,True)])
print('Prepared AJ3 UK, NO and US corrections')
