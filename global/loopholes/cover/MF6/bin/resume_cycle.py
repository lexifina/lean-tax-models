#!/usr/bin/env python3
"""Locked, reversible model correction with a pre-edit test snapshot and full post-edit replay."""
import sys, os, json, pathlib, gzip, subprocess, fcntl, hashlib, shutil, time, traceback
ROOT=pathlib.Path.home()/'cmp20/global/loopholes'
BASE=ROOT/'cover/MF6'
saved_argv=sys.argv
sys.argv=['resume_cycle']
sys.path.insert(0,str(ROOT/'cover/MF3/bin'))
import relayer as R
sys.argv=saved_argv
ENV=dict(R.ENV,LEAN_NUM_THREADS='2')
def run(cmd,**kw):
 r=subprocess.run(cmd,env=ENV,text=True,capture_output=True,timeout=2400,**kw)
 if r.returncode:raise RuntimeError(f'{cmd}: exit {r.returncode}\n{r.stdout[-2500:]}\n{r.stderr[-2500:]}')
 return r.stdout
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()

def emit(value):
 try:print(json.dumps(value),flush=True)
 except BrokenPipeError:sys.stdout=open(os.devnull,'w')
def main():
 plan=json.loads(pathlib.Path(sys.argv[1]).read_text()); rel=plan['rel']; cc=rel.split('/')[1].upper();tag=plan['tag']
 ld=pathlib.Path(R.G)/rel/'lean'; exe=pathlib.Path(R.META[cc]['exe']); ns=next(ld.glob('*Global/Main.lean')).parent.name
 work=BASE/'work/resume'/f'{cc.lower()}.{tag}';work.mkdir(parents=True,exist_ok=False)
 locks=[];saved={};changed=False
 def backup(p):
  p=pathlib.Path(p)
  if p not in saved:
   saved[p]=p.read_bytes() if p.exists() else None
   if saved[p] is not None:
    n=str(len(saved));(work/(n+'.orig')).write_bytes(saved[p]);(work/(n+'.path')).write_text(str(p))
 def write(p,data):backup(p);pathlib.Path(p).parent.mkdir(parents=True,exist_ok=True);pathlib.Path(p).write_text(data)
 try:
  for n in sorted({cc,cc.lower()} | set(plan.get('extra_locks',[]))):
   f=open(ROOT/'cover/locks'/f'{n}.lock','a');fcntl.flock(f,fcntl.LOCK_EX);locks.append(f)
  assert os.getloadavg()[0]<30,'load limit'
  sets=R.test_sets(rel,cc)
  for agent in ('MF4','MF5','MF6'):
   p=ROOT/f'cover/{agent}/work/extra/{cc.lower()}.jsonl'
   if p.exists():
    data=p.read_text();sets.append((agent+'_extra',['--global'],data))
    sets.append((agent+'_extra@2026',['--global'],''.join(R.mf_diff.to2026(l)+'\n' for l in data.splitlines() if l.strip())))
  if plan.get('cases'):
   sets.append(('statute_boundaries',['--global'],''.join(json.dumps(x['input'])+'\n' for x in plan['cases'])))
  before=[]
  for name,args,data in sets:
   out=run([str(exe)]+args,input=data)
   ins=[l for l in data.splitlines() if l.strip()];outs=[l for l in out.splitlines() if l.strip()]
   assert len(ins)==len(outs),(name,len(ins),len(outs))
   before.append({'name':name,'args':args,'inputs':ins,'outputs':outs})
  with gzip.open(work/'before.json.gz','wt') as f:json.dump(before,f)
  info={'country':cc,'tag':tag,'before_sha256':sha(exe),'sets':len(sets),'lines':sum(len(x['outputs']) for x in before),'started':time.strftime('%Y-%m-%d %H:%M:%S UTC',time.gmtime())}
  emit({'baseline':info})
  shutil.copy2(exe,work/'exe.before')
  for p in (ld/ns/'MF.lean',ld/ns/'Main.lean'):backup(p)
  if 'config' in plan:
   cfgp=pathlib.Path(plan['config_path']).expanduser() if plan.get('config_path') else BASE/f'work/cfg/{cc.lower()}.json'
   backup(cfgp);backup(cfgp.with_name(cc.lower()+'.fixes.json'))
   write(cfgp,json.dumps(plan['config'],indent=1,ensure_ascii=False)+'\n')
  changed=True
  for patch in plan.get('patches',[]):
   p=ld/patch['file'];s=p.read_text()
   for old,new in patch['reps']:
    assert s.count(old)==1,(str(p),s.count(old),old[:100]);s=s.replace(old,new)
   write(p,s)
  if 'config' in plan:
   script='mf_gen.py' if (ld/ns/'MF.lean').exists() else 'newmf.py'
   cmd=['python3',str(BASE/'bin'/script),rel]
   if script=='newmf.py':cmd.append('')
   (work/'generate.log').write_text(run(cmd))
  # This Lake release has no -j switch; LEAN_NUM_THREADS=2 limits its scheduler.
  build=run(['nice','-n','10','lake','build',exe.name],cwd=ld)
  (work/'build.log').write_text(build)
  after=[];moved=[];counts=[]
  for old in before:
   out=run([str(exe)]+old['args'],input='\n'.join(old['inputs'])+'\n')
   outs=[l for l in out.splitlines() if l.strip()];assert len(outs)==len(old['outputs'])
   after.append({'name':old['name'],'outputs':outs});count=0
   for i,(a,b,inp) in enumerate(zip(old['outputs'],outs,old['inputs'])):
    if a==b:continue
    ja,jb=json.loads(a),json.loads(b); ji=json.loads(inp)
    assert not ('error' in jb and 'error' not in ja),(old['name'],i,jb)
    count+=1;moved.append({'set':old['name'],'line':i+1,'input':ji,'before':ja,'after':jb})
   counts.append({'set':old['name'],'lines':len(outs),'moved':count})
  with gzip.open(work/'after.json.gz','wt') as f:json.dump(after,f)
  with gzip.open(work/'moved.json.gz','wt') as f:json.dump(moved,f)
  if plan.get('cases'):
   outputs=next(s['outputs'] for s in after if s['name']=='statute_boundaries')
   for c,s in zip(plan['cases'],outputs):
    obj=json.loads(s)
    for key,expected in c.get('expected',{}).items():
     got=obj
     if key.startswith('charge:'):
      got=sum(t.get('due',0) for t in obj.get('taxes',[]) if t.get('tax','').startswith(key[7:]))
     else:
      for k in key.split('.'):got=got.get(k,0) if isinstance(got,dict) else None
     assert got==expected,(c['input']['id'],key,expected,got)
    if c.get('equivalent_to'):
     reference=json.loads(run([str(exe),'--global'],input=json.dumps(c['equivalent_to'])+'\n'))
     for k in c.get('equivalent_fields',['total','byOecd','benefits']):
      assert obj.get(k)==reference.get(k),(c['input']['id'],k,obj.get(k),reference.get(k))
   info['statute_cases_executed']=len(outputs)
   info['numeric_cases_passed']=sum(bool(c.get('expected')) for c in plan['cases'])
   info['numeric_assertions_passed']=sum(len(c.get('expected',{})) for c in plan['cases'])
   info['paired_cases_passed']=sum(bool(c.get('equivalent_to')) for c in plan['cases'])
   info['execution_only_cases']=sum(not c.get('expected') and not c.get('equivalent_to') for c in plan['cases'])
  if plan.get('moved_trigger')=='pension':
   for row in moved:
    x=row['input'];h=x.get('household',x)
    assert any(a.get('pension',0)!=0 for a in h.get('adults',[])) or any(i.get('kind')=='pension' and i.get('amount',0)!=0 for i in x.get('incomes',[])),row
  zk=run(['python3',str(ROOT/'cover/MF3/zero_key_test.py'),cc,'--out',str(work/'zero_key')])
  (work/'zero_key.log').write_text(zk)
  if 'config' in plan:
   run(['python3',str(BASE/'bin/mf_gen.py'),rel,'--check','--out',str(work/'regenerated.lean')])
   assert (work/'regenerated.lean').read_bytes()==(ld/ns/'MF.lean').read_bytes(),'regeneration mismatch'
   (work/'regenerated.lean').unlink()
   info['regeneration']='byte-identical source'
  info.update(after_sha256=sha(exe),moved=len(moved),results=counts,zero_key='exit 0',completed=time.strftime('%Y-%m-%d %H:%M:%S UTC',time.gmtime()))
  (work/'summary.json').write_text(json.dumps(info,indent=2))
  emit(info)
  (work/'exe.before').unlink()
 except BaseException:
  (work/'failure.txt').write_text(traceback.format_exc())
  if changed:
   for p,data in saved.items():
    if data is None:p.unlink(missing_ok=True)
    else:p.write_bytes(data)
   # Restore the last runnable executable before rebuilding the restored sources.
   shutil.copy2(work/'exe.before',str(exe)+'.mf6restore');os.replace(str(exe)+'.mf6restore',exe)
   (work/'restore.log').write_text(run(['nice','-n','10','lake','build',exe.name],cwd=ld))
   (work/'exe.before').unlink()
  raise
 finally:
  for f in reversed(locks):fcntl.flock(f,fcntl.LOCK_UN);f.close()
if __name__=='__main__':main()
