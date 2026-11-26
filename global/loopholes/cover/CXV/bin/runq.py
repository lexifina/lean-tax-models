import subprocess, sys
# line: cc|rule|regex[|filefilter]   ('|' inside regex: use '¦')
for line in open(sys.argv[1], encoding="utf-8"):
    line = line.rstrip("\n")
    if not line or line.startswith("#"): continue
    parts = line.split("|")
    cc, rule, rx = parts[0], parts[1], parts[2].replace("¦", "|")
    extra = parts[4].split() if len(parts) > 4 else []
    ff = parts[3] if len(parts) > 3 else ""
    print(f"#### {cc} {rule} /{rx}/ {ff}", flush=True)
    subprocess.run(["python3", "bin/lawgrep.py", cc, rx, "--max", sys.argv[2] if len(sys.argv) > 2 else "2",
                    "--ctx", sys.argv[3] if len(sys.argv) > 3 else "140", "--files", ff] + extra)
