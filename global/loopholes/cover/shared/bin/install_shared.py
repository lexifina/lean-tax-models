#!/usr/bin/env python3
"""Copy the shared Lean modules of cover/shared/lean into a country package, under its own namespace folder.

    python3 cover/shared/bin/install_shared.py <CC> [--check]

Writes <package>/<Ns>/Shared/{LegalFacts,StatutoryOps,ComponentProjection}.lean (imports rewritten to
<Ns>.Shared.<Module>; the Lean namespaces SharedFacts, StatutoryOps and ComponentProjection are unchanged) and prints
their sha256. The caller holds cover/locks/<cc>.lock and <CC>.lock and builds the package; nothing imports the modules
until the country's own code does, so installing them changes no output. --check compares without writing.
"""
import hashlib, json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(os.path.dirname(HERE), "lean")
COVER = os.path.dirname(os.path.dirname(HERE))
MODS = ["LegalFacts", "StatutoryOps", "ComponentProjection"]


def main():
    cc = sys.argv[1]
    check = "--check" in sys.argv
    meta = json.load(open(f"{COVER}/data/meta.json"))
    pkg = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(meta[cc]["exe"]))))
    ns = [d for d in os.listdir(pkg) if d.endswith("Global") and os.path.isdir(f"{pkg}/{d}")]
    if len(ns) != 1:
        sys.exit(f"{cc}: namespace folder not unique in {pkg}: {ns}")
    ns = ns[0]
    dst = f"{pkg}/{ns}/Shared"
    out = {}
    for m in MODS:
        s = open(f"{SRC}/{m}.lean", encoding="utf-8").read()
        s = re.sub(r"^import (LegalFacts|StatutoryOps|ComponentProjection)$", rf"import {ns}.Shared.\1", s, flags=re.M)
        s = f"-- installed from cover/shared/lean/{m}.lean by install_shared.py; edit the source, not this copy\n" + s
        p = f"{dst}/{m}.lean"
        h = hashlib.sha256(s.encode()).hexdigest()
        if check:
            cur = open(p, encoding="utf-8").read() if os.path.exists(p) else None
            out[m] = "same" if cur == s else ("absent" if cur is None else "differs")
        else:
            os.makedirs(dst, exist_ok=True)
            with open(p, "w", encoding="utf-8", newline="\n") as f:
                f.write(s)
            out[m] = h
    print(json.dumps({"country": cc, "package": pkg, "import": f"{ns}.Shared.<Module>", "modules": out}))


if __name__ == "__main__":
    main()
