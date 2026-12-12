import json,pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';G=C.parent.parent;d=G/'americas/us/lean';ops=[]
for pre in ('','UsGlobal/Y2026/Pit/'):
 p=d/pre/'TaxCode/Individual/Household.lean'
 ops.append({'path':str(p),'reps':[['  otherIncome : Int := 0','  otherIncome : Int := 0\n  netRentalIncome : Int := 0       -- IRC 32(i)(2)(C): net rents and royalties\n  netPassiveIncome : Int := 0      -- IRC 32(i)(2)(E): passive income outside the other categories']]})
 p=d/pre/'TaxCode/Individual/D/EarnedIncome.lean';s=p.read_text();a=s.index('/-- §32(i)(2) disqualified');b=s.index('def disqualifiedIncome',a)
 doc='/-- IRC §32(i)(2): interest, dividends, net capital gains, net rents and royalties, and net passive income. Other ordinary income has a separate statutory character. -/\n'
 ops.append({'path':str(p),'reps':[[s[a:b],doc],['+ pos h.otherIncome','+ pos h.netRentalIncome + pos h.netPassiveIncome']]})
 p=d/pre/'Compare/Us.lean'
 ops.append({'path':str(p),'reps':[
 ['      otherIncome := rents + sumP passThrough',
  '''      netRentalIncome := rents + Compare.Extra.residenceRentTaxable hx,
      netPassiveIncome := sumP passiveBusiness + (if hx.oilGasWorkingInterest then 0 else Compare.Extra.pos og),
      otherIncome := rents + sumP passThrough'''],
 ['{ h0 with otherIncome := h0.otherIncome + Compare.Extra.rentalOnReturn hx rep mfs (A.agi h0) }',
  '''{ h0 with otherIncome := h0.otherIncome + Compare.Extra.rentalOnReturn hx rep mfs (A.agi h0),
            netRentalIncome := h0.netRentalIncome + Compare.Extra.rentalOnReturn hx rep mfs (A.agi h0) }''']]})
spec=dict(country='US',rel='americas/us',tag='eitc-investment',source='NV5 item 1',provision='26 USC 32(i)(2)(A)-(E)',
 reason='The EITC investment-income test uses separately identified rental and passive income. HSA distributions and other ordinary income retain their AGI treatment without becoming investment income.',patches=ops,
 extra=[{'id':f'hsa-{v}','household':{'adults':[{'age':40,'wages':24506,'hsaNonMedicalDistributions':v}],'children':[{'age':8}]}} for v in (12199,12201)] +
       [{'id':f'rent-{v}','household':{'adults':[{'age':40,'wages':24506}],'rentalIncome':v,'children':[{'age':8}]}} for v in (12199,12201)])
(C/'MF7/work/spec/us.eitc-investment.json').write_text(json.dumps(spec,indent=1))
