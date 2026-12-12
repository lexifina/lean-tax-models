import json,pathlib,sys
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';sys.path.insert(0,str(C/'MF3/bin'));import relayer as R
G=pathlib.Path(R.G)
def write(cc,tag,rel,ops,extra,provision,reason,source,trigger,gen=False):
 (C/'MF7/work/spec'/f'{cc.lower()}.{tag}.json').write_text(json.dumps(dict(country=cc,tag=tag,rel=rel,patches=ops,extra=extra,provision=provision,reason=reason,source=source,trigger=trigger,gen=gen),indent=1))
p=C/'MF/work/cfg/in.json';old=p.read_text();d=json.loads(old)
f=d['fixes'][0];f['kind']='lean';f['code']='''(let r := pct 7000 (pos (h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))));
 let c := InGlobal.Cover.withInterest g.household (InGlobal.Cover.otherIncome g);
 if r > 0 then [flatCharge .pit "Income tax on income from house property"
   (jsonIncomeTax (m.pit args (InGlobal.Cover.withInterest c r)) - jsonIncomeTax (m.pit args c))
   (event := "household rent") (statute := "Income-tax Act sections 22-24,56: ordinary taxable income aggregated before slab, surcharge and cess") (base := r)] else [])'''
d['doc'] += '\nHouse-property income is included in the same ordinary-income slab calculation as optional other-source income; reporting shows its marginal contribution after those sources.'
extra=[]
for wage in [500000,1200000,5000000]:
 for mode in ['rent','reit','both','equivalent']:
  hh={'adults':[{'age':45,'wages':wage}]};rec=[]
  if mode in ['rent','both']:hh['rentalIncome']=1000000
  if mode in ['reit','both']:rec=[{'kind':'reitRepayment','amount':700000,'issuePrice':0}]
  if mode=='equivalent':hh['interest']=1400000
  extra.append({'id':f'ordinary-{wage}-{mode}','household':hh,'incomes':rec})
write('IN','ordinary-income-aggregation','asiapac/in',[{'path':str(p),'reps':[[old,json.dumps(d,indent=1)+'\n']]}],extra,'Income-tax Act sections 22-24(a),56; single slab/surcharge/cess on total ordinary taxable income',
 'House-property income is added after optional ordinary-source income in the same native income-tax assessment. The marginal rent charge uses interest/ordinary-income classification rather than creating salary and an employee standard deduction. Separate reporting no longer duplicates lower bands for the two inputs.', 'AJ3 item 3',"'rentalIncome' in str(j) or any(x.get('kind')=='rent' for x in j.get('incomes',[]))",True)
p=G/'americas/br/lean/BrGlobal/Cover.lean'
write('BR','pension-transfer-kind','americas/br',[{'path':str(p),'reps':[['if boolField t "pensionPlan" then','if boolField t "pensionPlan" && strField t "kind" == "inheritance" then']]}],
 [{'id':f'plan-{kind}-{flag}','household':{'adults':[{'age':40}]},'transfers':[{'kind':kind,'value':1000000,'relation':'child','donorState':'SP','pensionPlan':flag}]} for kind in ['gift','inheritance'] for flag in [False,True]],
 'STF Tema 1214, RE 1363013, death-benefit scope; official STF theme page retrieved 200',
 'The private-pension death-benefit exclusion applies only to inheritance records. A lifetime gift retains its ordinary Sao Paulo ITCMD treatment even if pensionPlan is set.', 'AJ1 item 9',"'pensionPlan' in str(j)")
p=G/'europe/nl/lean/NlGlobal/Cover.lean'
old='''  { m with families := m.families.map overrideF ++ [extraFamily Y (m.families.filter (·.name == "2200/3000 employer contributions"))] }'''
new='''  { m with
      route := fun g =>
        let c := m.route g
        let xs := (adults g).zipIdx.filter (fun (a, _) => has a "severanceToOwnCompany" && !(flag a "pre2014StamrechtRule" || lawBeforeD g "2014-04-01"))
        let h' := xs.foldl (fun acc (a, i) => addAdult acc i "wages" (pos (num a "severanceToOwnCompany"))) c.raw
        { c with raw := c.raw.setObjVal! "_assessedSeveranceHousehold" (if xs.isEmpty then Json.null else h') },
      pit := fun args c =>
        let pj := m.pit args c
        match parseCanon (c.raw.getObjValD "_assessedSeveranceHousehold") with
        | .error _ => pj
        | .ok adj =>
          let adjusted := m.pit args { adj with id := c.id, year := c.year }
          pj.setObjVal! "benefits" (toJson (num adjusted "benefits")),
      families := m.families.map overrideF ++ [extraFamily Y (m.families.filter (·.name == "2200/3000 employer contributions"))] }'''
write('NL','severance-benefit-income','europe/nl',[{'path':str(p),'reps':[[old,new]]}],
 [{'id':f'severance-{x}-{before}','household':{'adults':[{'age':40,'wages':20000,'severanceToOwnCompany':x,'pre2014StamrechtRule':before}],'children':[{'age':4},{'age':8}]}} for x in [0,50000,150000] for before in [False,True]],
 'Awir articles 7-8; Wet op het kindgebonden budget: assessed-income benefit test; existing Wet LB severance inclusion',
 'Income-tested benefits are recomputed with the same taxable severance used by the existing income-tax increment. The historical eligibility gate remains unchanged in this transaction; the separate January/April transition issue remains open.', 'AJ2 item 2',"'severanceToOwnCompany' in str(j)")