import json,pathlib,re,sys
C=pathlib.Path.home()/'cmp20/global/loopholes/cover'
sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
W=C/'MF7/work/spec';W.mkdir(exist_ok=True)
for cc in 'PL PH AO AT CN DE DZ ID JP KE KR LK LU MA ML NE NL PK SK TH TN TW VN'.split():
    exe=pathlib.Path(R.META[cc]['exe']);d=pathlib.Path(str(exe).split('/.lake/')[0]);rel=str(d.parent.relative_to(pathlib.Path(R.G)))
    main=next(d.glob('*Global/Main.lean'));src=main.read_text();i,j=R.main_arg(src);old=src[i:j]
    declaration='''/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

'''
    new=src[:i]+f'(datedBusinessDisposalCoverage {old})'+src[j:]
    new=new.replace('def main (args',declaration+'def main (args',1)
    spec={'country':cc,'tag':'business-coverage','rel':rel,'source':'NV5 item 5; PH also NV4 ME10',
      'provision':'Country business-sale and asset-disposal income rules: coverage limitation made explicit; no rate or exemption is asserted',
      'reason':'A household business disposal now carries an explicit 1100 grade C limitation. Tax amounts do not change; these lines must not be interpreted as a statutory zero. Full disposal computation remains open.',
      'patches':[{'path':str(main),'reps':[[src,new]]}],
      'trigger':"any(d.get('kind')=='business' for d in j.get('disposals',[])) and j.get('entity')!='company'",
      'extra':[{'id':'business-gain','household':{'adults':[{'age':45}]},'disposals':[{'kind':'business','proceeds':8000000,'cost':2000000,'heldMonths':60}]},
               {'id':'business-loss','household':{'adults':[{'age':45}]},'disposals':[{'kind':'business','proceeds':10000,'cost':20000}]},
               {'id':'business-company','entity':'company','company':{'profit':100000},'disposals':[{'kind':'business','proceeds':20000,'cost':10000}]}]}
    (W/f'{cc.lower()}.coverage.json').write_text(json.dumps(spec,indent=1))
print('Prepared 23 coverage specifications')
