#!/usr/bin/env python3
"""make CX2/bin/hcycle.py from CXH/bin/cycle.py: CX2 spec copy, both locks, CX2 outputs, no registry call,
spec copied back to CXH/specs on success (old spec kept in CX2/backup)."""
import os, sys
C = os.path.expanduser("global/loopholes/cover")
s = open(f"{C}/CXH/bin/cycle.py").read()
reps = [
    ('os.makedirs(os.path.join(CXH, "log"), exist_ok=True)\n    with open(os.path.join(CXH, "log", cc + ".log"), "a") as f:',
     'os.makedirs(os.path.join(COVER, "CX2", "logs"), exist_ok=True)\n    with open(os.path.join(COVER, "CX2", "logs", cc + ".hh.log"), "a") as f:'),
    ('spec = open(os.path.join(CXH, "specs", cc + ".lean")).read()', 'spec = open(os.path.join(COVER, "CX2", "specs", cc + ".lean")).read()'),
    ('os.makedirs(os.path.join(CXH, "tmp"), exist_ok=True)\n    chk = os.path.join(CXH, "tmp",', 'os.makedirs(os.path.join(COVER, "CX2", "tmp"), exist_ok=True)\n    chk = os.path.join(COVER, "CX2", "tmp",'),
    ('    fcntl.flock(lk, fcntl.LOCK_EX)\n', '    fcntl.flock(lk, fcntl.LOCK_EX)\n    lk2 = open(os.path.join(COVER, "locks", cc.upper() + ".lock"), "w")\n    fcntl.flock(lk2, fcntl.LOCK_EX)\n'),
    ('bk = os.path.join(CXH, "backup", cc)', 'bk = os.path.join(COVER, "CX2", "backup", "hh_" + cc)'),
    ('open(os.path.join(CXH, "log", cc + ".build.txt"), "w")', 'open(os.path.join(COVER, "CX2", "logs", cc + ".hh.build.txt"), "w")'),
    ('see log/{cc}.build.txt', 'see CX2/logs/{cc}.hh.build.txt'),
    ('open(os.path.join(CXH, "log", cc + ".diff.txt"), "w")', 'open(os.path.join(COVER, "CX2", "logs", cc + ".hh.diff.txt"), "w")'),
    ('os.makedirs(os.path.join(CXH, "compat"), exist_ok=True)\n        open(os.path.join(CXH, "compat", cc + ".txt"), "w")',
     'os.makedirs(os.path.join(COVER, "CX2", "compat"), exist_ok=True)\n        open(os.path.join(COVER, "CX2", "compat", cc + ".hh.txt"), "w")'),
    ('"by": "CXH",', '"by": "CX2",'),
    ('evp = os.path.join(CXH, "evidence.jsonl")', 'evp = os.path.join(COVER, "CX2", "evidence.hh.jsonl")'),
    ('        rr = subprocess.run([sys.executable, os.path.join(CXH, "bin", "reg.py"), cc], capture_output=True, text=True)\n        log(cc, rr.stdout.strip() + rr.stderr.strip()[-500:])\n',
     '        cxh_spec = os.path.join(CXH, "specs", cc + ".lean")\n        if os.path.exists(cxh_spec) and not os.path.exists(os.path.join(COVER, "CX2", "backup", "CXH.spec." + cc + ".lean")):\n            shutil.copy(cxh_spec, os.path.join(COVER, "CX2", "backup", "CXH.spec." + cc + ".lean"))\n        shutil.copy(os.path.join(COVER, "CX2", "specs", cc + ".lean"), cxh_spec)\n'),
    ('["nice", "-n", "10", "timeout", "2400", "lake", "build"]', '["nice", "-n", "10", "taskset", "-c", "8-11", "timeout", "2400", "lake", "build"]'),
]
for a, b in reps:
    if s.count(a) != 1:
        sys.exit(f"pattern {s.count(a)}x: {a[:70]!r}")
    s = s.replace(a, b)
open(f"{C}/CX2/bin/hcycle.py", "w").write(s)
print("hcycle.py written")
