"""Country edit/build/test transaction. Inputs and old outputs are captured BEFORE any edit."""
import fcntl,gzip,hashlib,json,os,pathlib,shutil,subprocess,sys,time
C=pathlib.Path.home()/'cmp20/global/loopholes/cover'
W=C/'MF7/work'
sys.path.insert(0,str(C/'MF3/bin'))
import relayer as R
ENV=dict(R.ENV,LEAN_NUM_THREADS='2')

def run(exe,args,data):
    p=subprocess.run(['nice','-n','10',str(exe),*args],input=data,text=True,capture_output=True,timeout=1200)
    assert p.returncode==0,(p.returncode,p.stderr[-1000:])
    return p.stdout.splitlines()

def main():
    spec=json.loads(pathlib.Path(sys.argv[1]).read_text());cc=spec['country'];tag=spec['tag'];rel=spec['rel']
    d=pathlib.Path(R.G)/rel/'lean';exe=pathlib.Path(R.META[cc]['exe'])
    for sub in ('bak','log','moved','checks','baseline'): (W/sub).mkdir(parents=True,exist_ok=True)
    locks=[]
    try:
        for name in sorted({cc,cc.lower()}):
            lk=(C/'locks'/f'{name}.lock').open('a');fcntl.flock(lk,fcntl.LOCK_EX);locks.append(lk)
        print(cc,tag,'locked; collecting before outputs',flush=True)
        sets=R.test_sets(rel,cc)
        for who in ('MF4','MF5','MF6','MF7'):
            p=C/who/'work/extra'/f'{cc.lower()}.jsonl'
            if p.exists():
                ls=p.read_text().splitlines()
                for y in (2025,2026):
                    data=''.join(json.dumps(dict(json.loads(l),year=y))+'\n' for l in ls if l.strip())
                    sets.append((f'{who}_extra{y}',['--global'],data))
        if spec.get('extra'):
            for y in (2025,2026):
                sets.append((f'MF7_target{y}',['--global'],''.join(json.dumps(dict(l,year=y))+'\n' for l in spec['extra'])))
        before=[run(exe,args,data) for _,args,data in sets]
        with gzip.open(W/'baseline'/f'{cc.lower()}.{tag}.json.gz','wt') as f:json.dump({'sets':sets,'outputs':before},f)
        zero_cmd=['nice','-n','10','python3',str(C/'MF3/zero_key_test.py'),cc,'--out']
        zp=W/'checks'/f'{cc.lower()}.{tag}.zero-before'
        p=subprocess.run(zero_cmd+[str(zp)],capture_output=True,text=True,timeout=1800)
        print(p.stdout.strip(),flush=True)
        zero_before=json.loads(pathlib.Path(str(zp)+'.json').read_text())[cc]['fail']
        assert p.returncode in (0,1)
        saved={};news={}
        def save(path):
            path=pathlib.Path(path)
            if path not in saved:saved[path]=path.read_bytes() if path.exists() else None
            return path
        for op in spec['patches']:
            path=pathlib.Path(op['path']);path=path if path.is_absolute() else d/path
            save(path);src=news.get(path,path.read_text() if path.exists() else '')
            if 'text' in op:src=op['text']
            for a,b,*count in op.get('reps',[]):
                assert src.count(a)==(count[0] if count else 1),(path,src.count(a),a[:150])
                src=src.replace(a,b)
            if 'json_append_fixes' in op:
                obj=json.loads(src);obj.setdefault('fixes',[]).extend(op['json_append_fixes']);src=json.dumps(obj,indent=1)+'\n'
            news[path]=src
        if spec.get('gen'):
            for path in d.glob('*Global/MF.lean'):save(path)
            for path in d.glob('*Global/Main.lean'):save(path)
        bk=W/'bak'/f'{cc.lower()}.{tag}';bk.mkdir(exist_ok=True)
        for i,(path,content) in enumerate(saved.items()):
            (bk/f'{i}.path').write_text(str(path))
            if content is not None:(bk/f'{i}.orig').write_bytes(content)
        backup=bk/'old-exe';shutil.copy2(exe,backup)
        def build(label):
            p=subprocess.run(['nice','-n','10','timeout','2400','lake','build',exe.name],cwd=d,env=ENV,capture_output=True,text=True)
            (W/'log'/f'{cc}.{tag}.{label}.txt').write_text(p.stdout+p.stderr)
            assert p.returncode==0,(label,p.returncode,(p.stdout+p.stderr)[-3000:])
        try:
            for path,src in news.items():path.write_text(src)
            if spec.get('gen'):
                subprocess.run(['nice','-n','10','python3',str(C/'MF6/bin/mf_gen.py'),rel],check=True,env=ENV)
            build('build')
            print(cc,tag,'built; comparing every test set',flush=True)
            moved=[];counts=[]
            for (name,args,data),old in zip(sets,before):
                new=run(exe,args,data);ins=data.splitlines();assert len(new)==len(old),(name,len(new),len(old))
                n=0
                for i,(a,b) in enumerate(zip(old,new)):
                    if a==b:continue
                    j=json.loads(ins[i]);x=json.loads(a);y=json.loads(b)
                    if spec.get('trigger'):
                        assert eval(spec['trigger'],{'j':j}),('unexplained input',name,j)
                    n+=1
                    moved.append({'set':name,'line':i+1,'id':j.get('id'),'input':j,'before':x,'after':y,'reason':spec['reason']})
                counts.append({'set':name,'lines':len(old),'moved':n})
            za=W/'checks'/f'{cc.lower()}.{tag}.zero-after'
            p=subprocess.run(zero_cmd+[str(za)],capture_output=True,text=True,timeout=1800)
            print(p.stdout.strip(),flush=True)
            zero_after=json.loads(pathlib.Path(str(za)+'.json').read_text())[cc]['fail']
            assert p.returncode in (0,1)
            assert zero_after==zero_before or not zero_after,('new neutral-key failure',zero_before,zero_after)
            with gzip.open(W/'moved'/f'{cc.lower()}.{tag}.json.gz','wt') as f:json.dump(moved,f)
            result={'country':cc,'tag':tag,'sets':counts,'lines':sum(x['lines'] for x in counts),'moved':len(moved),
                    'zero_before':zero_before,'zero_after':zero_after}
            (W/'checks'/f'{cc.lower()}.{tag}.json').write_text(json.dumps(result,indent=2))
            with (C/'MF7/FIXED.jsonl').open('a') as f:
                f.write(json.dumps({'error':tag,'source':spec['source'],'country':cc,'years':[2025,2026],
                 'provision':spec['provision'],'files':[str(p) for p in saved], 'tests_before':counts,'tests_after':counts,
                 'outputs_changed':len(moved),'note':spec['reason']})+'\n')
            with (C/'MF7/changes'/f'{cc.lower()}.md').open('a') as f:
                f.write(f'\n## {tag}\n\nProvision: {spec["provision"]}. Source: {spec["source"]}.\n\n{spec["reason"]}\n\n'
                        f'Both country locks held through before tests, edits, build, after tests and neutral-key checks. '
                        f'Compared {result["lines"]} outputs from {len(counts)} test sets; {len(moved)} moved. '
                        f'Neutral-key failures before: `{zero_before}`; after: `{zero_after}`. '
                        f'Full inputs and exact old/new outputs: `../work/moved/{cc.lower()}.{tag}.json.gz`.\n\n'
                        '| Test set / row / id | Before total | After total | Explanation |\n|---|---:|---:|---|\n')
                for m in moved:
                    f.write(f'| {m["set"]} / {m["line"]} / {m["id"]} | {m["before"].get("total")} | {m["after"].get("total")} | {spec["reason"]} |\n')
            print(json.dumps(result),flush=True)
        except BaseException:
            for path,content in saved.items():
                if content is None:path.unlink(missing_ok=True)
                else:path.write_bytes(content)
            try:build('restore')
            finally:shutil.copy2(backup,exe)
            raise
        finally:backup.unlink(missing_ok=True)
    finally:
        for lk in locks:fcntl.flock(lk,fcntl.LOCK_UN);lk.close()

if __name__=='__main__':main()
