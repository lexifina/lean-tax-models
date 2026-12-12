"""Read-only dev component comparisons; US projected tag is a diagnostic, not an installed fix."""
import sys
sys.dont_write_bytecode = True
import copy, fcntl, gzip, hashlib, json, pathlib, subprocess
C = pathlib.Path.home() / 'cmp20/global/loopholes/cover'
G = C.parents[1]
W = C / 'MF8'
M = json.loads((C / 'data/meta.json').read_text())

def run(cc, rows):
    data = ''.join(json.dumps(dict(r['hh'], id=r['case'])) + '\n' for r in rows)
    p = subprocess.run(['nice', '-n', '10', M[cc]['exe'], '--global'], input=data, text=True, capture_output=True, check=True)
    out = [json.loads(l) for l in p.stdout.splitlines()]
    assert len(out) == len(rows)
    return out

def selected(o, r):
    selector = r['probe']['selector']
    assert set(selector) <= {'oecd', 'bearer', 'level'}, selector
    def accept(t):
        return all(t.get(k) in v if isinstance(v, list) else t.get(k) == v for k, v in selector.items())
    return sum(t['due'] for t in o.get('taxes', []) if accept(t))

def stats(rows, out):
    errors = [abs(selected(o, r) - r['ref']) for r, o in zip(rows, out)]
    codes = [r['probe']['selector']['oecd'] for r in rows]
    return {'n': len(rows), 'exact_le1': sum(e <= 1 for e in errors),
            'within_1pct': sum(e <= max(1, .01 * abs(r['ref'])) for r, e in zip(rows, errors)),
            'max_abs_error': max(errors, default=0),
            'covered_heading': sum(code in o.get('covered', []) for code, o in zip(codes, out)),
            'not_levied_heading': sum(any((x.get('oecd') if isinstance(x, dict) else x) == code for x in o.get('notLevied', [])) for code, o in zip(codes, out)),
            'not_modelled_heading': sum(any((x.get('oecd') if isinstance(x, dict) else x) == code for x in o.get('notModelled', [])) for code, o in zip(codes, out)),
            'error_outputs': sum('error' in o for o in out),
            'grade_c_note_rows': sum(any(('grade C' in s or 'grade-C' in s) for s in o.get('unsupported', [])) for o in out)}

def main():
    results, evidence = [], []
    for cc in ('US', 'TR'):
        locks = []
        try:
            for name in sorted({cc, cc.lower()}):
                f = (C / 'locks' / (name + '.lock')).open('a'); fcntl.flock(f, fcntl.LOCK_EX); locks.append(f)
            datasets = ['us_ft_cit_darnosint_grid_dev', 'us_ft_cit_ekwo_grid_dev', 'ftd_oecd_cit_rates_2025_dev'] if cc == 'US' else ['tr_ft_cit_turkiyevergi_grid_dev']
            exe_sha = hashlib.sha256(pathlib.Path(M[cc]['exe']).read_bytes()).hexdigest()
            for ds in datasets:
                path = G.parent / 'tests/data' / ds / 'cases.jsonl'
                rows = [r for l in path.open() if (r := json.loads(l)).get('country') == cc]
                out = run(cc, rows)
                current = stats(rows, out)
                result = {'country': cc, 'dataset': ds, 'year': 2025, 'exe_sha256': exe_sha, 'input_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'current': current}
                if cc == 'US':
                    projected = copy.deepcopy(out)
                    for o in projected:
                        for t in o.get('taxes', []):
                            if t.get('tax') == 'California corporation franchise tax': t['level'] = 'state'
                    result['projected_tag_only_NOT_INSTALLED'] = stats(rows, projected)
                    result['totals_unchanged_by_projection'] = all(a['total'] == b['total'] for a, b in zip(out, projected))
                else:
                    cycle_results = {}
                    for tag in ['native-participation-rate', 'native-minimum-base']:
                        with gzip.open(W / 'work' / ('tr.' + tag) / 'baseline.json.gz', 'rt') as f: base = json.load(f)
                        key = 'grid_dev:' + ds.removesuffix('_dev')
                        idx = next(i for i, x in enumerate(base['sets']) if x[0] == key)
                        inputs = [json.loads(l) for l in base['sets'][idx][2].splitlines()]
                        mapping = {j['id']: (j, json.loads(o)) for j, o in zip(inputs, base['outputs'][idx])}
                        old = []
                        for r in rows:
                            inp, o = mapping[r['tags']['id']]
                            assert {k: v for k, v in inp.items() if k != 'id'} == r['hh']
                            old.append(o)
                        cycle_results[tag] = stats(rows, old)
                        assert cycle_results[tag] == current
                    result['before_each_fix'] = cycle_results
                results.append(result)
                evidence.extend({'dataset': ds, 'case': r, 'output': o} for r, o in zip(rows, out))
        finally:
            for f in locks: fcntl.flock(f, fcntl.LOCK_UN); f.close()
    (W / 'work/dev-components.json').write_text(json.dumps(results, indent=2))
    with gzip.open(W / 'work/dev-components-evidence.json.gz', 'wt') as f: json.dump(evidence, f)
    print(json.dumps(results, indent=2))

if __name__ == '__main__': main()
