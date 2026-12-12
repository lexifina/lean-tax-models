from pathlib import Path
p=Path.home()/'cmp20/global/loopholes/cover/MF7/bin/comp_extra.py';s=p.read_text()
pos=s.index('def patch(s):')
s=s[:pos]+'''WHY['trust-entitlement']='An AU trust derives present entitlement from represented beneficiary shares and passes ordinary income to resident beneficiaries once. An explicit entitlement percentage controls the allocated fraction; the trustee model taxes the balance. Non-resident or unrepresented beneficiaries and trust disposal character require further assessment support and are explicitly rejected.'
PROV['trust-entitlement']='ITAA1936 sections97,98(3),99A; resident beneficiary and residual trustee assessment'
'''+s[pos:]
pos=s.index(" if TAG=='stable-errors':",s.index('def patch(s):'))
patch=''' if TAG=='trust-entitlement':
  s=H.replace(s, 'def pass_through(D, sc, nodes, alias, notes, Y):\\n', '''+repr('''def pass_through(D, sc, nodes, alias, notes, Y):
    # ITAA1936 ss97/99A: entitlement is included by represented beneficiaries;
    # the trust model assesses the unallocated portion.
    for n in list(nodes.values()):
        if n.cc != "AU" or n.kind != "trust" or n.treat != "model":
            continue
        co = n.spec.setdefault("company", {})
        total = sum(share for _, share in n.owners)
        if total < 0 or total > 10000 or any(share < 0 for _, share in n.owners):
            raise ValueError("trust beneficiary shares must total between 0 and 10000 basis points")
        pe = min(10000, max(0, int(co.get("presentEntitlementBp", total))))
        co["presentEntitlementBp"] = pe
        if pe and not total:
            raise ValueError("positive trust entitlement requires represented beneficiaries")
        if n.spec.get("disposals") and pe:
            raise ValueError("trust capital disposals require beneficiary character and credit attribution")
        ordinary = int(co.get("profit", 0)) + n.add.get("profit", 0)
        items = [("selfEmployment", ordinary)]
        for inc in n.spec.get("incomes") or []:
            char = {"interest":"interest", "dividend":"dividend", "dividends":"dividend", "rent":"rent"}.get(inc.get("kind"))
            if not char and pe:
                raise ValueError("trust income character requires a supported beneficiary inclusion")
            items.append((char, int(inc.get("amount", 0))))
        for owner, share in n.owners:
            if not share or not pe:
                continue
            a = alias.get(owner)
            O = nodes.get(a[0]) if a else None
            if O is None or O.treat != "household" or O.cc != "AU":
                raise ValueError("AU trust entitlement requires a represented resident beneficiary; section98 trustee assessment and residence credit remain unsupported")
            for char, amount in items:
                part = amount * pe * share // (10000 * total)
                land_household(D, O, a[1], char, part, {}, Y, notes)
''')+''')
  return H.replace(s, '        asset = f.get("asset") or {}\\n        # ---- estate tax', '''+repr('''        if P is not None and P.cc == "AU" and P.kind == "trust" and kind in ("dividend", "distribution"):
            if not P.owners:
                raise ValueError("trust distributions require represented beneficiary entitlement")
            char = "none"  # included through present entitlement, not a second cash-flow inclusion
        asset = f.get("asset") or {}
        # ---- estate tax''')+''')
'''
s=s[:pos]+patch+s[pos:]
s=s.replace("st=json.dumps(s)\n", "st=json.dumps(s)\n if TAG=='trust-entitlement':return 'trust' in st\n")
point=s.index(" if TAG in ('royalty-character','stable-errors'):",s.index('def probes():'))
probe=''' if TAG=='trust-entitlement':
  base={'country':'AU','household':{'adults':[{'id':'adult1','age':45}]}}
  direct=copy.deepcopy(base);direct['id']='trust-direct-income';direct['household']['adults'][0]['selfEmployment']=100000
  owned=copy.deepcopy(base);owned['id']='trust-resident';owned['entities']=[{'id':'t','kind':'trust','owners':[{'of':'adult1','shareBp':10000}],'company':{'profit':100000}}]
  cash=copy.deepcopy(owned);cash['id']='trust-resident-cash';cash['flows']=[{'from':'t','to':'adult1','kind':'distribution','amount':100000}]
  retained=copy.deepcopy(owned);retained['id']='trust-retained';retained['entities'][0]['owners']=[]
  foreign=copy.deepcopy(owned);foreign['id']='trust-foreign';foreign['household']['adults'][0]['residence']='IE'
  return [direct,owned,cash,retained,foreign]
'''
s=s[:point]+probe+s[point:]
s=s.replace("if name=='probes':\n", "if name=='probes':\n     if TAG=='trust-entitlement':assert b[0]['net']==b[1]['net']==b[2]['net'] and b[3]['tax']==47000 and b[4]['errors'],b\n")
p.write_text(s)