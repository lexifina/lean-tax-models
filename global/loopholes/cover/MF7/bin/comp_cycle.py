"""Isolated composer validation, with an atomic locked publication."""
import copy, fcntl, gzip, hashlib, importlib.util, json, os, pathlib, sys, time
C = pathlib.Path.home() / 'cmp20/global/loopholes/cover'
W = C / 'MF7/work/comp'
W.mkdir(parents=True, exist_ok=True)

def replace(s, a, b):
    assert s.count(a) == 1, (s.count(a), a[:120])
    return s.replace(a, b)

def patch(src, tag):
    if tag == 'capital':
        src = replace(src, 'R.spec.get("controlFunctions") is False and R.spec.get("capital") and',
                      'R.spec.get("controlFunctions") is False and')
        src = replace(src, 'int(R.spec["capital"]) * int(R.spec.get("riskFreeBp", tp.get("riskFreeBp", 300)))',
                      'max(0, int(R.spec.get("capital", 0))) * int(R.spec.get("riskFreeBp", tp.get("riskFreeBp", 300)))')
    elif tag == 'currency':
        src = replace(src, '        n = Node(e["id"], kind, cc, t, e)\n',
                      '        n = Node(e["id"], kind, cc, t, e)\n        n.amt_cc = cc\n        n.spec_home = e\n')
        src = replace(src, '                a, b = cur_of(n.cc), cur_of("US")\n                n.amt_cc = n.cc\n                n.spec_home = n.spec\n', '')
        src = replace(src, '''                if a and b and a != b and FX.get(a) and FX.get(b):
                    # the scenario gives the entity's amounts (and the flows it pays) in its own country's currency
                    n.spec = _scale_in(n.spec, FX[a] / FX[b])
                    n.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
''', '''        # Input amounts retain the declared country's currency when residence is derived.
        # Convert once into the primary residence line; flow amounts retain amt_cc.
        a, b = cur_of(n.amt_cc), cur_of(n.cc)
        if a and b and a != b and FX.get(a) and FX.get(b):
            n.spec = _scale_in(n.spec_home, FX[a] / FX[b])
            n.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
''')
        src = replace(src, 'if getattr(src, "inv_home", None) == n2.cc:',
                      'if getattr(src, "amt_cc", None) == n2.cc:')
    elif tag == 'socimi':
        src = replace(src, '            amt, basis = amt_p, basis_p          # payer side: the payer\'s currency\n',
                      '''            amt, basis = amt_p, basis_p          # payer side: the payer's currency
            if kind in ("dividend", "distribution"):
                P.distributions = getattr(P, "distributions", 0) + max(0, amt)
''')
        src = replace(src, '    if fdiv and not off("payer"):\n', '''    # Ley 11/2009 art. 9.4: the SOCIMI's retained current profit bears the 15 % levy.
    # An explicit statutory retained-profit measure takes precedence over this flow-derived amount.
    if n.cc == "ES" and n.kind == "reit":
        co.setdefault("undistributedProfit", max(0, int(co.get("profit", 0)) - getattr(n, "distributions", 0)))
    if fdiv and not off("payer"):
''')
    else:
        raise ValueError(tag)
    return src

def affected(s, tag):
    if 'years' in s:
        return any(affected(dict(s, years=None, **y), tag) for y in s['years'] or [])
    es = s.get('entities') or []
    if tag == 'capital':
        return any(e.get('controlFunctions') is False and not e.get('capital') for e in es)
    if tag == 'currency':
        return any(e.get('managedIn') or e.get('incorporatedIn') or e.get('continuedTo') or e.get('inversion') for e in es)
    return any(e.get('kind') == 'reit' and (e.get('country') or s.get('country')) == 'ES' for e in es)

def load(src, name):
    path = W / (name + '.py')
    path.write_text(src.replace('COVER = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))', f'COVER = {str(C)!r}'))
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def probes(tag):
    if tag == 'capital':
        s={'id':'cap-missing','country':'AD','entities':[{'id':'payer','kind':'company','company':{'profit':100000}},
           {'id':'recipient','kind':'company','controlFunctions':False,'company':{'profit':0}}],
           'flows':[{'from':'payer','to':'recipient','kind':'royalty','amount':40000}]}
        out=[s]
        for value in [0,100000]:
            q=copy.deepcopy(s);q['id']='cap-'+str(value);q['entities'][1]['capital']=value;out.append(q)
        return out
    if tag == 'currency':
        return [{'id':'declared-CAD','country':'CA','entities':[{'id':'caco','kind':'company','country':'CA',
                 'continuedTo':'VG','managedIn':'CA','company':{'profit':1000000,'turnover':1000000}}]}]
    return [{'id':f'retained-{v}','country':'ES','entities':[{'id':'r','kind':'reit','company':{'profit':100000}}],
             'flows':[{'from':'r','to':'outside','kind':'dividend','amount':v}]} for v in (0,40000,100000)]

def sha_exes():
    # Record executables' stat identity to detect concurrent rebuilds during the comparison.
    m=json.loads((C/'data/meta.json').read_text())
    return {cc:(os.stat(v['exe']).st_mtime_ns,os.stat(v['exe']).st_size) for cc,v in m.items() if os.path.isfile(v['exe'])}

def main():
    tag=sys.argv[1]
    with (C/'locks/composer.lock').open('a') as lk:
        fcntl.flock(lk,fcntl.LOCK_EX)
        src=(C/'bin/compose.py').read_text();newsrc=patch(src,tag)
        old=load(src,tag+'_before');new=load(newsrc,tag+'_after')
        sets=[('CP',C/'CP/regress/scen.jsonl')]+[(p.stem,p) for p in (C/'CH/tests').glob('v*.jsonl') if '.out' not in p.name]
        sets=[(name,[json.loads(l) for l in path.read_text().splitlines() if l.strip()]) for name,path in sets]
        assert len(sets[0][1])==1025
        sets.append(('probes',probes(tag)))
        for attempt in range(3):
            stable=sha_exes();records=[];counts=[]
            for year in (2025,2026):
                for name,rows in sets:
                    # CP fixtures retain their own dates; probes cover both year keys explicitly.
                    rs=[dict(s,year=year) for s in rows] if name=='probes' else rows
                    a=old.compose_all(copy.deepcopy(rs),year=year,jobs=2,explain=True,lines=True)
                    b=new.compose_all(copy.deepcopy(rs),year=year,jobs=2,explain=True,lines=True)
                    assert len(a)==len(b)==len(rs)
                    changed=[]
                    for s,x,y in zip(rs,a,b):
                        if x!=y:
                            assert affected(s,tag),(name,s.get('id'),'unaffected output moved')
                            changed.append(s.get('id'))
                            records.append({'set':name,'year':year,'id':s.get('id'),'input':s,'before':x,'after':y})
                    counts.append({'set':name,'year':year,'lines':len(rs),'identical':len(rs)-len(changed),'changed':changed})
                    with gzip.open(W/f'{tag}.{name}.{year}.json.gz','wt') as f:json.dump({'before':a,'after':b},f)
            if stable==sha_exes():break
            print('Concurrent executable change detected; repeating',flush=True)
        else:raise RuntimeError('models did not remain stable')
        # The raw serialized outputs, including model lines and explanatory fields, must be identical outside the trigger.
        with gzip.open(W/f'{tag}.moved.json.gz','wt') as f:json.dump(records,f)
        (W/f'{tag}.checks.json').write_text(json.dumps(counts,indent=2))
        (W/f'{tag}.production-before.py').write_text(src)
        target=C/'bin/compose.py';tmp=C/'bin/compose.py.mf7.tmp'
        assert target.read_text()==src
        tmp.write_text(newsrc);os.chmod(tmp,target.stat().st_mode);os.replace(tmp,target)
        row={'error':tag,'source':'AJ1 items 1/3/7','country':'composer','years':[2025,2026],
             'provision':{'capital':'OECD TPG 2017 paras 1.103-1.106','currency':'currency boundary invariant; ITA s.261(2)',
                          'socimi':'Ley 11/2009 art.9(4)'}[tag], 'files':['cover/bin/compose.py'],
             'tests_before':counts,'tests_after':counts,'outputs_changed':len(records),
             'note':'Old production code against isolated candidate on the same stable executables; full moved outputs stored compressed.'}
        with (C/'MF7/FIXED.jsonl').open('a') as f:f.write(json.dumps(row)+'\n')
        why={'capital':'Without stated capital the existing statutory risk-free return is zero; explicit zero and absent now agree.',
             'currency':'Amounts originate in the declared country currency, are converted once for primary residence, and retain their original value on the home-country second line.',
             'socimi':'Retained current profit equals current profit less dividend/distribution flows unless the statutory amount is expressly supplied.'}[tag]
        doc=C/'MF7/changes'/('es.md' if tag=='socimi' else 'composer.md')
        with doc.open('a') as f:
            f.write(f'\n## {tag}\n\n{why}\n\nBefore/after checks: `{json.dumps(counts)}`. '
                    f'Every moved output and its full input is in `../work/comp/{tag}.moved.json.gz`; each movement has the trigger above. '
                    'Untriggered outputs are byte-identical under identical JSON serialization. Model executables remained stable during the comparison.\n')
        print(json.dumps({'tag':tag,'checks':counts,'moved':len(records)},indent=2),flush=True)

if __name__=='__main__':main()
