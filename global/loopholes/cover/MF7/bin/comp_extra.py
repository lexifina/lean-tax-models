import copy,fcntl,gzip,json,os,pathlib,sys
sys.path.insert(0,str(pathlib.Path(__file__).parent));import comp_cycle as H
C,W=H.C,H.W
TAG=sys.argv[1]
WHY={
 'royalty-character':'Unsupported royalty receipts retain their legal character: the composer rejects them instead of silently converting them into self-employment. An explicit business-income character remains available when the facts establish it.',
 'transparent-assets':'Assets of a transparent entity pass to its identified domestic owners in their ownership shares, including through ownership chains. Monetary asset attributes scale with the share. Cross-border asset ownership requires a source-property assessment and is explicitly rejected pending that support.',
 'estate-identity':'Multiple UK/PH inheritance records or years require distinct estateId values. Fragments of one estate are rejected because the composer cannot yet aggregate a single death estate across recipients or years. A genuine separate estate remains expressible with a distinct identity.'}
PROV={'royalty-character':'Polish PIT Act articles 10(1)(7),18; source-character preservation', 'transparent-assets':'NSW Land Tax Management Act 1956, ownership assessment; AJ1 asset attribution requirement', 'estate-identity':'UK IHTA 1984 sections 4,7,Schedule 1; PH NIRC section 86(A)(1), one allowance per estate'}
WHY['stable-errors']='Expected validation failures have a stable message without a Python traceback, so unrelated source layout changes do not alter scenario results.'
PROV['stable-errors']='Deterministic composer validation output'
WHY['trust-entitlement']='An AU trust derives present entitlement from represented beneficiary shares and passes ordinary income to resident beneficiaries once. An explicit entitlement percentage controls the allocated fraction; the trustee model taxes the balance. Non-resident or unrepresented beneficiaries and trust disposal character require further assessment support and are explicitly rejected.'
PROV['trust-entitlement']='ITAA1936 sections97,98(3),99A; resident beneficiary and residual trustee assessment'
WHY['de-shareholder-interest']='Domestic interest paid by a German company to an identified shareholder holding at least10percent enters that adult’s tariffInterest, when the flow is a deductible business expense. The ordinary-income assessment retains actual earning expenses and does not apply the saver allowance. Cross-border PE attribution and related persons without direct ownership require further facts.'
PROV['de-shareholder-interest']='EStG §32d(2)(1)(b), last sentence: §20(6),(9) do not apply; §9 actual earning expenses'
def patch(s):
 if TAG=="de-shareholder-interest":
  return H.replace(s,'        if R.treat == "household":\n            if kind in ("sale", "contributionInKind") and f.get("asset") and exe_of(R.cc) and probe(R.cc, Y, "disp"):','        if R.treat == "household":\n            if kind == "interest" and char == "interest" and R.cc == "DE" and P is not None and \\\n                    P.cc == "DE" and P.kind == "company" and P.treat in ("opaque", "model") and \\\n                    stake >= 1000 and ded == "deductible":\n                # EStG §32d(2)(1)(b): at least10% shareholder, expense connected with German taxable income.\n                t = R.afields.setdefault(dst[1], {})\n                t["tariffInterest"] = int(t.get("tariffInterest", 0)) + g_amt\n                R.notes.append(f"flow {i}: shareholder interest {g_amt} enters the recipient\'s ordinary tariff base (EStG32d(2)(1)(b))")\n            elif kind in ("sale", "contributionInKind") and f.get("asset") and exe_of(R.cc) and probe(R.cc, Y, "disp"):')
 if TAG=='trust-entitlement':
  s=H.replace(s, 'def pass_through(D, sc, nodes, alias, notes, Y):\n', 'def pass_through(D, sc, nodes, alias, notes, Y):\n    # ITAA1936 ss97/99A: entitlement is included by represented beneficiaries;\n    # the trust model assesses the unallocated portion.\n    for n in list(nodes.values()):\n        if n.cc != "AU" or n.kind != "trust" or n.treat != "model":\n            continue\n        co = n.spec.setdefault("company", {})\n        total = sum(share for _, share in n.owners)\n        if total < 0 or total > 10000 or any(share < 0 for _, share in n.owners):\n            raise ValueError("trust beneficiary shares must total between 0 and 10000 basis points")\n        pe = min(10000, max(0, int(co.get("presentEntitlementBp", total))))\n        co["presentEntitlementBp"] = pe\n        if pe and not total:\n            raise ValueError("positive trust entitlement requires represented beneficiaries")\n        if n.spec.get("disposals") and pe:\n            raise ValueError("trust capital disposals require beneficiary character and credit attribution")\n        ordinary = int(co.get("profit", 0)) + n.add.get("profit", 0)\n        items = [("selfEmployment", ordinary)]\n        for inc in n.spec.get("incomes") or []:\n            char = {"interest":"interest", "dividend":"dividend", "dividends":"dividend", "rent":"rent"}.get(inc.get("kind"))\n            if not char and pe:\n                raise ValueError("trust income character requires a supported beneficiary inclusion")\n            items.append((char, int(inc.get("amount", 0))))\n        for owner, share in n.owners:\n            if not share or not pe:\n                continue\n            a = alias.get(owner)\n            O = nodes.get(a[0]) if a else None\n            if O is None or O.treat != "household" or O.cc != "AU":\n                raise ValueError("AU trust entitlement requires a represented resident beneficiary; section98 trustee assessment and residence credit remain unsupported")\n            for char, amount in items:\n                part = amount * pe * share // (10000 * total)\n                land_household(D, O, a[1], char, part, {}, Y, notes)\n')
  return H.replace(s, '        asset = f.get("asset") or {}\n        # ---- estate tax', '        if P is not None and P.cc == "AU" and P.kind == "trust" and kind in ("dividend", "distribution"):\n            if not P.owners:\n                raise ValueError("trust distributions require represented beneficiary entitlement")\n            char = "none"  # included through present entitlement, not a second cash-flow inclusion\n        asset = f.get("asset") or {}\n        # ---- estate tax')
 if TAG=='stable-errors':
  return H.replace(s, 'self.err = f"{type(ex).__name__}: {ex} @ {traceback.format_exc()[-300:]}"', 'self.err = f"{type(ex).__name__}: {ex}" if isinstance(ex, ValueError) else f"{type(ex).__name__}: {ex} @ {traceback.format_exc()[-300:]}"')
 if TAG=='royalty-character':
  return H.replace(s,'''    elif char in ("royalty", "services", "other"):
        if exe_of(cc) and probe(cc, Y, f"inc:{char}"):''','''    elif char in ("royalty", "services", "other"):
        if char == "royalty" and amount and not (exe_of(cc) and probe(cc, Y, "inc:royalty")):
            raise ValueError(f"{cc}: royalty income needs supported property-rights treatment or an explicit business-income character")
        if exe_of(cc) and probe(cc, Y, f"inc:{char}"):''')
 if TAG=='transparent-assets':
  s=H.replace(s,'''            own = [(char, amt * share // 10000, m) for char, amt, m in items] + \\\n''','''            # Transparent ownership retains assets for recurrent property and wealth assessments.
            for asset in list(e.get("assets") or []) + list(n.lists.get("assets") or []):
                if share <= 0:
                    continue
                if O.cc != n.cc:
                    raise ValueError("cross-border transparent assets require a source-property assessment")
                part_asset = _scale_in(copy.deepcopy(asset), 10000 / share)
                part_asset["person"] = a[1]
                O.lists.setdefault("assets", []).append(part_asset)
            own = [(char, amt * share // 10000, m) for char, amt, m in items] + \\\n''')
  return H.replace(s,'    for k in ("disposals", "purchases"):\n','    for k in ("disposals", "purchases", "assets"):\n')
 if TAG=='estate-identity':
  helper='''def estate_validation(ys):
    """One estate cannot acquire a new allowance from another input record or year."""
    records = []
    for s in ys:
        if cc_norm(s.get("country", "")) not in ("UK", "PH"):
            continue
        hh = s.get("household") or {}
        containers = [s, hh, hh.get("household") or {}] + list(s.get("entities") or [])
        for obj in containers:
            records += [t for t in obj.get("transfers") or [] if t.get("kind") == "inheritance"]
        records += [f for f in s.get("flows") or [] if f.get("kind") == "inheritance"]
    if len(records) < 2:
        return
    ids = [r.get("estateId") for r in records]
    if any(not x for x in ids) or len(set(ids)) != len(ids):
        for s in ys:
            s["_estateValidationError"] = "multiple inheritance records require distinct estateId values; aggregate a single estate before composing"


'''
  s=H.replace(s,'def _scen_years(sc, year):',helper+'def _scen_years(sc, year):')
  s=H.replace(s,'            out.append(s)\n        return out\n','            out.append(s)\n        estate_validation(out)\n        return out\n')
  s=H.replace(s,'    s.setdefault("year", year)\n    return [s]\n','    s.setdefault("year", year)\n    estate_validation([s])\n    return [s]\n')
  return H.replace(s,'        try:\n            self.nodes, self.alias = build_nodes','        try:\n            if sc.get("_estateValidationError"):\n                raise ValueError(sc["_estateValidationError"])\n            self.nodes, self.alias = build_nodes')
 raise ValueError(TAG)
def affected(s):
 st=json.dumps(s)
 if TAG=="de-shareholder-interest":return '"DE"' in st and '"interest"' in st
 if TAG=='trust-entitlement':return 'trust' in st
 if TAG in ('royalty-character','stable-errors'):return 'royalty' in st
 if TAG=='transparent-assets':return 'assets' in st and 'entities' in st
 return 'inheritance' in st

def probes():
 if TAG=='de-shareholder-interest':
  base={'country':'DE','household':{'adults':[{'id':'adult1','age':45,'wages':50000}]},'entities':[{'id':'co','kind':'company','owners':[{'of':'adult1','shareBp':1000}],'company':{'profit':100000}}]}
  flow=copy.deepcopy(base);flow['id']='interest-10percent';flow['flows']=[{'from':'co','to':'adult1','kind':'interest','amount':66700}]
  below=copy.deepcopy(flow);below['id']='interest-below10';below['entities'][0]['owners'][0]['shareBp']=999
  direct=copy.deepcopy(base);direct['id']='interest-direct-assessment';direct['household']['adults'][0]['tariffInterest']=66700;direct['entities'][0]['company'].update(profit=33300,interestExpense=66700)
  cost=copy.deepcopy(flow);cost['id']='interest-actual-expenses';cost['household']['adults'][0]['tariffInterestExpenses']=20000
  return [flow,below,direct,cost]
 if TAG=='trust-entitlement':
  base={'country':'AU','household':{'adults':[{'id':'adult1','age':45}]}}
  direct=copy.deepcopy(base);direct['id']='trust-direct-income';direct['household']['adults'][0]['selfEmployment']=100000
  owned=copy.deepcopy(base);owned['id']='trust-resident';owned['entities']=[{'id':'t','kind':'trust','owners':[{'of':'adult1','shareBp':10000}],'company':{'profit':100000}}]
  cash=copy.deepcopy(owned);cash['id']='trust-resident-cash';cash['flows']=[{'from':'t','to':'adult1','kind':'distribution','amount':100000}]
  retained=copy.deepcopy(owned);retained['id']='trust-retained';retained['entities'][0]['owners']=[]
  foreign=copy.deepcopy(owned);foreign['id']='trust-foreign';foreign['household']['adults'][0]['residence']='IE'
  return [direct,owned,cash,retained,foreign]
 if TAG in ('royalty-character','stable-errors'):
  return [{'id':'royalty-'+str(explicit),'country':'PL','household':{'adults':[{'id':'adult1','age':45}]},'entities':[{'id':'co','kind':'company','company':{'profit':100000}}],'flows':[dict({'from':'co','to':'adult1','kind':'royalty','amount':10000},**({'character':'selfEmployment'} if explicit else {}))]} for explicit in [False,True]]
 if TAG=='transparent-assets':
  a={'kind':'land','value':5000000,'assessed':5000000,'state':'NSW'}
  return [{'id':'asset-direct','country':'AU','household':{'adults':[{'id':'adult1','age':45}],'assets':[a]}},
          {'id':'asset-partnership','country':'AU','household':{'adults':[{'id':'adult1','age':45}]},'entities':[{'id':'p','kind':'partnership','company':{'profit':0},'owners':[{'of':'adult1','shareBp':10000}],'assets':[a]}]}]
 rs=[]
 for mode in ['missing','same','distinct']:
  ys=[]
  for i in range(2):
   t={'kind':'inheritance','value':500000,'relation':'child'}
   if mode!='missing':t['estateId']='estate-'+str(i if mode=='distinct' else 0)
   ys.append({'year':2025+i,'household':{'adults':[{'age':45}],'transfers':[t]}})
  rs.append({'id':f'estate-{mode}','country':'UK','years':ys})
 return rs

with (C/'locks/composer.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 src=(C/'bin/compose.py').read_text();candidate=patch(src)
 old=H.load(src,TAG+'_before');new=H.load(candidate,TAG+'_after')
 sets=[('CP',[json.loads(x) for x in (C/'CP/regress/scen.jsonl').read_text().splitlines() if x.strip()])]
 assert len(sets[0][1])==1025
 sets += [(p.stem,[json.loads(x) for x in p.read_text().splitlines() if x.strip()]) for p in (C/'CH/tests').glob('v*.jsonl') if '.out' not in p.name]
 sets += [('probes',probes())]
 for attempt in range(3):
  stable=H.sha_exes();counts=[];moved=[]
  for year in [2025,2026]:
   for name,ss in sets:
    rows=[dict(s,year=year) for s in ss] if name=='probes' else ss
    a=old.compose_all(copy.deepcopy(rows),year=year,jobs=2,explain=True,lines=True)
    b=new.compose_all(copy.deepcopy(rows),year=year,jobs=2,explain=True,lines=True)
    changed=[]
    for inp,x,y in zip(rows,a,b):
     if json.dumps(x,separators=(',',':'))!=json.dumps(y,separators=(',',':')):
      assert affected(inp),(TAG,name,inp['id'])
      changed.append(inp.get('id'));moved.append(dict(set=name,year=year,input=inp,before=x,after=y,reason=WHY[TAG]))
    if name=='probes':
     if TAG=='de-shareholder-interest':assert not any(x['errors'] for x in b) and b[0]['tax']==b[2]['tax'] and b[0]['tax']>b[1]['tax'] and b[3]['tax']<b[0]['tax'],b
     if TAG=='trust-entitlement':assert b[0]['net']==b[1]['net']==b[2]['net'] and b[3]['tax']==47000 and b[4]['errors'],b
     if TAG=='royalty-character':assert b[0]['errors'] and not b[1]['errors'],b
     if TAG=='estate-identity':assert b[0]['errors'] and b[1]['errors'] and not b[2]['errors'],b
     if TAG=='transparent-assets':assert not b[1]['errors'] and b[0]['net']==b[1]['net'] and b[1]['net']>0,b
    counts.append(dict(set=name,year=year,lines=len(rows),identical=len(rows)-len(changed),changed=changed))
    with gzip.open(W/f'{TAG}.{name}.{year}.json.gz','wt') as f:json.dump(dict(before=a,after=b),f)
  if stable==H.sha_exes():break
 else:raise RuntimeError('concurrent country executable changes')
 with gzip.open(W/f'{TAG}.moved.json.gz','wt') as f:json.dump(moved,f)
 (W/f'{TAG}.checks.json').write_text(json.dumps(counts,indent=2));(W/f'{TAG}.production-before.py').write_text(src)
 target=C/'bin/compose.py';tmp=C/'bin/compose.py.mf7.tmp';assert target.read_text()==src
 tmp.write_text(candidate);os.chmod(tmp,target.stat().st_mode);os.replace(tmp,target)
 row=dict(error=TAG,source='AJ1/AJ2/AJ3/NV4',country='composer',years=[2025,2026],provision=PROV[TAG],files=['cover/bin/compose.py'],tests_before=counts,tests_after=counts,outputs_changed=len(moved),note=WHY[TAG])
 with (C/'MF7/FIXED.jsonl').open('a') as f:f.write(json.dumps(row)+'\n')
 with (C/'MF7/changes/composer.md').open('a') as f:
  f.write(f'\n## {TAG}\n\n{PROV[TAG]}. {WHY[TAG]}\n\nChecks: `{json.dumps(counts)}`. Full moved inputs and outputs, with each explanation: `../work/comp/{TAG}.moved.json.gz`. Unaffected serialized outputs are byte-identical. Targeted semantic assertions passed.\n')
 print(json.dumps(dict(tag=TAG,counts=counts,moved=len(moved))),flush=True)