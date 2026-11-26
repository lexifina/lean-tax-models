import json,pathlib,sys
C=pathlib.Path(".") / 'global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
G=pathlib.Path(R.G);d=G/'asiapac/ph/lean'
def write(tag,ops,extra,provision,reason,source,trigger):
 (C/'MF7/work/spec'/f'ph.{tag}.json').write_text(json.dumps(dict(country='PH',tag=tag,rel='asiapac/ph',patches=ops,extra=extra,provision=provision,reason=reason,source=source,trigger=trigger),indent=1))
main=d/'PhGlobal/Main.lean'
write('other-disposal-coverage',[{'path':str(main),'reps':[['g.disposals.any (fun d => d.kind == .business)','g.disposals.any (fun d => !(d.kind == .home || d.kind == .realEstate || d.kind == .land || d.kind == .listedShares || d.kind == .unlistedShares))'],['household business disposals require business-sale income, asset classification and relief rules not computed by this model','household disposals outside listed/unlisted shares and real property require ordinary-income classification and section39 holding-period rules not computed by this model']]}],
 [{'id':f'disposal-{kind}','household':{'adults':[{'age':45}]},'disposals':[{'kind':kind,'proceeds':8000000,'cost':2000000,'heldMonths':24}]} for kind in ['other','business','listedShares','unlistedShares','home']],
 'NIRC sections24(A),32(A),39(B)',
 'The coverage disclosure now includes every unsupported disposal class, rather than business assets alone. Taxes on supported shares and real property are unchanged. Ordinary/capital classification and holding-period computation remain open and explicitly incomplete.', 'NV4 ME10',"bool(j.get('disposals'))")
ops=[]
for p in [d/'PhGlobal/HouseholdConcepts.lean',C/'CXH/specs/PH.lean']:
 ops.append({'path':str(p),'reps':[
 ['bp (num a "companyCarListPrice") 1000, acts := [.levy .pit .employer .central "Fringe benefit tax (vehicle)" 5385]',
  '(pos (bp (num a "companyCarListPrice") 1000) * 100) / 65, acts := [.levy .pit .employer .central "Fringe benefit tax (vehicle)" 3500]'],
 ['bp (num a "employerHousingValue") 5000, acts := [.levy .pit .employer .central "Fringe benefit tax (housing)" 5385]',
  '(pos (bp (num a "employerHousingValue") 5000) * 100) / 65, acts := [.levy .pit .employer .central "Fringe benefit tax (housing)" 3500]']]})
ops.append({'path':str(main),'reps':[['       else []) }','''       else []) ++
      (if (TaxKernel.arrField g.household.raw "adults").toList.any (fun a =>
          TaxKernel.intField a "employerHousingValue" > 0 || TaxKernel.intField a "companyCarListPrice" > 0) then
        ["1100 incomplete: fringe-benefit valuation assumes a qualifying managerial or supervisory employee and the stated housing/vehicle category; eligibility and other categories require further facts"] else []) }''']]})
write('fringe-gross-up',ops,[{'id':f'fringe-{key}-{v}','household':{'adults':[{'age':45,key:v}]}} for key in ['employerHousingValue','companyCarListPrice'] for v in [0,16000000,80000000]],
 'NIRC section33 as amended by RA10963 section10; held official TRAIN PDF OCR page07 read (35 percent and divisor65 percent)',
 'The monetary benefit is grossed up with exact division by65 percent, then charged at35 percent. This removes the 5385-bp approximation. Employer incidence is retained. Eligibility and the assumed RR3-98 valuation category are explicitly incomplete pending full category facts/official regulation verification.', 'NV6 Philippines',"'employerHousingValue' in str(j) or 'companyCarListPrice' in str(j)")