import pathlib
C=pathlib.Path.home()/'cmp20/global/loopholes/cover';p=C/'MF7/bin/comp_extra.py';s=p.read_text()
s=s.replace('def patch(s):', '''WHY['de-shareholder-interest']='Domestic interest paid by a German company to an identified shareholder holding at least10percent enters that adult’s tariffInterest, when the flow is a deductible business expense. The ordinary-income assessment retains actual earning expenses and does not apply the saver allowance. Cross-border PE attribution and related persons without direct ownership require further facts.'
PROV['de-shareholder-interest']='EStG §32d(2)(1)(b), last sentence: §20(6),(9) do not apply; §9 actual earning expenses'
def patch(s):''',1)
code='''        if R.treat == "household":
            if kind == "interest" and char == "interest" and R.cc == "DE" and P is not None and \\
                    P.cc == "DE" and P.kind == "company" and P.treat in ("opaque", "model") and \\
                    stake >= 1000 and ded == "deductible":
                # EStG §32d(2)(1)(b): at least10% shareholder, expense connected with German taxable income.
                t = R.afields.setdefault(dst[1], {})
                t["tariffInterest"] = int(t.get("tariffInterest", 0)) + g_amt
                R.notes.append(f"flow {i}: shareholder interest {g_amt} enters the recipient's ordinary tariff base (EStG32d(2)(1)(b))")
            elif kind in ("sale", "contributionInKind") and f.get("asset") and exe_of(R.cc) and probe(R.cc, Y, "disp"):'''
old='''        if R.treat == "household":
            if kind in ("sale", "contributionInKind") and f.get("asset") and exe_of(R.cc) and probe(R.cc, Y, "disp"):'''
s=s.replace('def patch(s):\n','def patch(s):\n if TAG=="de-shareholder-interest":\n  return H.replace(s,'+repr(old)+','+repr(code)+')\n',1)
s=s.replace(' st=json.dumps(s)\n',' st=json.dumps(s)\n if TAG=="de-shareholder-interest":return \'"DE"\' in st and \'"interest"\' in st\n',1)
probe=''' if TAG=='de-shareholder-interest':
  base={'country':'DE','household':{'adults':[{'id':'adult1','age':45,'wages':50000}]},'entities':[{'id':'co','kind':'company','owners':[{'of':'adult1','shareBp':1000}],'company':{'profit':100000}}]}
  flow=copy.deepcopy(base);flow['id']='interest-10percent';flow['flows']=[{'from':'co','to':'adult1','kind':'interest','amount':66700}]
  below=copy.deepcopy(flow);below['id']='interest-below10';below['entities'][0]['owners'][0]['shareBp']=999
  direct=copy.deepcopy(base);direct['id']='interest-direct-assessment';direct['household']['adults'][0]['tariffInterest']=66700;direct['entities'][0]['company'].update(profit=33300,interestExpense=66700)
  cost=copy.deepcopy(flow);cost['id']='interest-actual-expenses';cost['household']['adults'][0]['tariffInterestExpenses']=20000
  return [flow,below,direct,cost]
'''
s=s.replace('def probes():\n','def probes():\n'+probe,1)
s=s.replace("    if name=='probes':\n","    if name=='probes':\n     if TAG=='de-shareholder-interest':assert not any(x['errors'] for x in b) and b[0]['tax']==b[2]['tax'] and b[0]['tax']>b[1]['tax'] and b[3]['tax']<b[0]['tax'],b\n",1)
p.write_text(s)
print('Composer candidate helper prepared')