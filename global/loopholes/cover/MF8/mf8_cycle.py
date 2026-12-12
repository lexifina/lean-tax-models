"""Country correction transaction with explicit dev-only FT inputs and saved old outputs."""
import sys
sys.dont_write_bytecode = True
import fcntl, gzip, hashlib, json, os, pathlib, shutil, subprocess, time
C = pathlib.Path.home() / 'cmp20/global/loopholes/cover'
G = C.parents[1]
W = C / 'MF8'

def audit(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes)):
        p = os.fsdecode(args[0])
        if '/quarantine/' in p or '/ftdata/' in p or p.endswith('known/catalogue.jsonl') or '/holdout/' in p:
            raise RuntimeError('Forbidden input path: ' + p)
sys.addaudithook(audit)
sys.path.insert(0, str(C / 'MF3/bin'))
import relayer as R
ENV = dict(R.ENV, LEAN_NUM_THREADS='2', PYTHONDONTWRITEBYTECODE='1')

def dev_inputs(d):
    cc = R.cm.c210.c23.cc_of(d)
    out = []
    for p in sorted((G.parent / 'tests/data').glob('ftd_*_dev/cases.jsonl')):
        rows = [j for l in p.open() if (j := json.loads(l)).get('country') == cc]
        if rows:
            data = ''.join(json.dumps(dict(j['hh'], id=j['case'])) + '\n' for j in rows)
            out.append(('ftd_dev:' + p.parent.name, ['--global'], data))
    for p in sorted((G / 'grids').glob(cc.lower() + '_ft_*/cases_dev.jsonl')):
        rows = [json.loads(l) for l in p.open() if l.strip()]
        data = ''.join(json.dumps(dict(j['entity'], id=j.get('id', ''))) + '\n' for j in rows if isinstance(j.get('entity'), dict))
        if data:
            out.append(('grid_dev:' + p.parent.name, ['--global'], data))
    return out

R.cm.c210.c23.own_inputs = dev_inputs
R.cm.c210.c29.grid_inputs = lambda d: []
R.log = lambda cc, msg: (W / 'work/discovery.log').open('a').write(cc + ' ' + msg + '\n')

def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()

def run(exe, args, data):
    p = subprocess.run(['nice', '-n', '10', str(exe), *args], input=data, text=True, capture_output=True, timeout=1500)
    assert p.returncode == 0, (p.returncode, p.stderr[-1000:])
    out = p.stdout.splitlines()
    assert len(out) == len(data.splitlines()), (args, len(out), len(data.splitlines()))
    return out

def targets(exe, spec):
    rows = spec['numeric_cases']
    out = run(exe, ['--global'], ''.join(json.dumps(j['input']) + '\n' for j in rows))
    res = []
    for row, line in zip(rows, out):
        o = json.loads(line)
        due = sum(x['due'] for x in o['taxes'] if x['oecd'] == '1200' and x['tax'] == 'Kurumlar Vergisi')
        res.append({'id': row['input']['id'], 'year': row['input']['year'], 'expected': row['expected'], 'actual': due, 'pass': due == row['expected']})
    return res

def main():
    spec = json.loads(pathlib.Path(sys.argv[1]).read_text())
    cc, tag, rel = spec['country'], spec['tag'], spec['rel']
    d = G / rel / 'lean'; exe = pathlib.Path(R.META[cc]['exe'])
    work = W / 'work' / (cc.lower() + '.' + tag); work.mkdir(parents=True, exist_ok=False)
    locks = []
    try:
        for name in sorted({cc, cc.lower()}):
            lk = (C / 'locks' / (name + '.lock')).open('a')
            fcntl.flock(lk, fcntl.LOCK_EX); locks.append(lk)
        print(cc, 'locked; before tests', flush=True)
        assert os.getloadavg()[0] < 30, os.getloadavg()
        sets = R.test_sets(rel, cc)
        for who in ('MF4', 'MF5', 'MF6', 'MF7'):
            p = C / who / 'work/extra' / (cc.lower() + '.jsonl')
            if p.exists():
                for y in (2025, 2026):
                    data = ''.join(json.dumps(dict(json.loads(l), year=y)) + '\n' for l in p.read_text().splitlines() if l.strip())
                    sets.append((who + '_extra' + str(y), ['--global'], data))
        sets.append(('MF8_independent', ['--global'], ''.join(json.dumps(x['input']) + '\n' for x in spec['numeric_cases'])))
        before = [run(exe, args, data) for _, args, data in sets]
        with gzip.open(work / 'baseline.json.gz', 'wt') as f: json.dump({'sets': sets, 'outputs': before}, f)
        old_hash = sha(exe)
        old_targets = targets(exe, spec)
        def zero(label):
            prefix = work / ('zero-' + label)
            p = subprocess.run(['nice', '-n', '10', 'python3', str(C / 'MF3/zero_key_test.py'), cc, '--out', str(prefix)], capture_output=True, text=True, env=ENV, timeout=1800)
            print(p.stdout.strip(), flush=True)
            assert p.returncode == 0, (label, p.stdout, p.stderr)
            return json.loads(pathlib.Path(str(prefix) + '.json').read_text())[cc]
        zb = zero('before')
        saved, new = {}, {}
        for op in spec['patches']:
            p = d / op['path']; saved[p] = p.read_bytes(); s = p.read_text()
            for a, b in op['reps']:
                assert s.count(a) == 1, (str(p), a, s.count(a))
                s = s.replace(a, b)
            new[p] = s
        for i, (p, data) in enumerate(saved.items()):
            (work / f'{i}.orig').write_bytes(data)
            (work / f'{i}.path').write_text(str(p))
        backup = work / 'old-exe'; shutil.copy2(exe, backup)
        def build(label):
            p = subprocess.run(['nice', '-n', '10', 'timeout', '2400', 'lake', 'build', exe.name], cwd=d, env=ENV, capture_output=True, text=True)
            (work / (label + '.log')).write_text(p.stdout + p.stderr)
            assert p.returncode == 0, (label, p.returncode, (p.stdout + p.stderr)[-3000:])
        try:
            for p, s in new.items(): p.write_text(s)
            build('build')
            print(cc, 'built; after tests', flush=True)
            moved, counts = [], []
            for (name, args, data), old in zip(sets, before):
                after = run(exe, args, data); n = 0
                for i, (inp, a, b) in enumerate(zip(data.splitlines(), old, after)):
                    if a == b: continue
                    j = json.loads(inp); x, y = json.loads(a), json.loads(b)
                    assert eval(spec['trigger'], {'j': j}), (name, j)
                    # Only corporate tax and its totals/metadata may move.
                    tx = [t for t in x.get('taxes', []) if t['oecd'] != '1200']
                    ty = [t for t in y.get('taxes', []) if t['oecd'] != '1200']
                    assert tx == ty, ('non-corporate change', name, j)
                    moved.append({'set': name, 'line': i + 1, 'input': j, 'before': x, 'after': y, 'reason': spec['reason']}); n += 1
                counts.append({'set': name, 'lines': len(old), 'moved': n, 'input_sha256': hashlib.sha256(data.encode()).hexdigest()})
            za = zero('after')
            new_targets = targets(exe, spec)
            assert all(x['pass'] for x in new_targets), new_targets
            with gzip.open(work / 'moved.json.gz', 'wt') as f: json.dump(moved, f)
            result = {'country': cc, 'tag': tag, 'exe_before': old_hash, 'exe_after': sha(exe), 'sets': counts,
                      'lines': sum(x['lines'] for x in counts), 'moved': len(moved), 'zero_before': zb, 'zero_after': za,
                      'numeric_before': old_targets, 'numeric_after': new_targets, 'files': {str(p): {'before': hashlib.sha256(saved[p]).hexdigest(), 'after': sha(p)} for p in saved}}
            (work / 'result.json').write_text(json.dumps(result, indent=2))
            entry = {k: spec[k] for k in ('country', 'source', 'provision')}
            entry.update(error=tag, years=[2025, 2026], files=list(result['files']), tests_before={'sets': len(counts), 'lines': result['lines'], 'zero': zb, 'numeric': old_targets}, tests_after={'sets': len(counts), 'lines': result['lines'], 'zero': za, 'numeric': new_targets}, outputs_changed=len(moved), note=spec['reason'])
            with (W / 'FIXED.jsonl').open('a') as f: f.write(json.dumps(entry) + '\n')
            with (W / 'changes' / (cc.lower() + '.md')).open('a') as f:
                f.write(f'\n# {cc}: {tag}\n\n{spec["provision"]}\n\n{spec["source"]}\n\n{spec["reason"]}\n\nCompared {result["lines"]} outputs across {len(counts)} test sets; {len(moved)} moved. Both keys, both lock spellings. All native/kcheck sets, concept sets and full available FT dev grids; unsplit ftd entities deliberately replaced by registered dev case files. Dates in copied 2026 tests retain existing helper semantics; independent cases explicitly select each year. No neutral-key failures. Independent numeric checks: {sum(x["pass"] for x in old_targets)}/{len(old_targets)} before, {len(new_targets)}/{len(new_targets)} after. These test statutory amounts; zero-key only compares absence and neutral values on the same executable.\n\nExact input/output inventory: `../work/{cc.lower()}.{tag}/baseline.json.gz` and `moved.json.gz`; `result.json` records set counts/hashes and binary/source hashes. Unrelated charge rows are asserted equal.\n\n| Test set / row / id | Before total | After total | Reason |\n|---|---:|---:|---|\n')
                for m in moved:
                    f.write(f'| {m["set"]} / {m["line"]} / {m["input"].get("id")} | {m["before"].get("total")} | {m["after"].get("total")} | {spec["reason"]} |\n')
                f.write('\nOpen: shared `shareGain` parameters remain with W7; reserve/payment/eligibility facts, historical pre-2025 elections and broader fiscal conditions are not certified by this correction.\n')
            print(json.dumps({k: result[k] for k in ('country', 'lines', 'moved', 'exe_before', 'exe_after')}), flush=True)
        except BaseException:
            for p, data in saved.items(): p.write_bytes(data)
            try: build('restore')
            finally: shutil.copy2(backup, exe)
            raise
        finally:
            backup.unlink(missing_ok=True)
    finally:
        for lk in locks: fcntl.flock(lk, fcntl.LOCK_UN); lk.close()

if __name__ == '__main__': main()
