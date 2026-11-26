#!/usr/bin/env python3
"""build the patch spec that wires <NS>/CxxConcepts.lean into a model: the module from the template and the country's
rules file (sections '-- DOC' and '-- RULES'), and Main.lean wrapped once (import + `<NS>.CxxConcepts.wrap` around the
dated model, or `wrapModel` around a single model).
usage: cxxwire.py <region/cc> <rules.lean> > spec.json"""
import json, os, re, sys, glob

G = os.path.expanduser("global")
X = os.path.join(G, "loopholes/cover/CXX")
reg, rules_path = sys.argv[1], sys.argv[2]
root = os.path.join(G, reg, "lean")
mains = [p for p in glob.glob(os.path.join(root, "*Global", "Main.lean"))]
if len(mains) != 1:
    sys.exit(f"wire: Main.lean not unique: {mains}")
main = mains[0]
ns = os.path.basename(os.path.dirname(main))
cc = os.path.basename(reg).upper()
tmpl = open(os.path.join(X, "bin/CxxTemplate.lean"), encoding="utf-8").read()
rt = open(rules_path, encoding="utf-8").read()
doc, rules = rt.split("-- RULES\n", 1)
doc = doc.replace("-- DOC\n", "", 1).strip()
mod = tmpl.replace("{NS}", ns).replace("{CC}", cc).replace("{cc}", cc.lower()).replace("{DOC}", doc).replace("{RULES}", rules.strip())
edits = [{"file": f"{ns}/CxxConcepts.lean", "create": mod}]
mt = open(main, encoding="utf-8").read()
code = "\n".join(l for l in mt.split("\n") if not l.lstrip().startswith("--"))
# a layer module (e.g. <NS>/MF.lean) may already apply the wrapper to the model Main runs: then Main is left as it is
layers = ""
for lp in glob.glob(os.path.join(os.path.dirname(main), "*.lean")):
    if os.path.basename(lp) not in ("Main.lean", "CxxConcepts.lean"):
        layers += "
".join(l for l in open(lp, encoding="utf-8").read().split("
") if not l.lstrip().startswith("--"))
if "CxxConcepts.wrap" not in code and f"{ns}.CxxConcepts.wrap" not in layers:
    m = None
    for mm in re.finditer(r"TaxKernel\.Global\.(datedMain|periodMain|headingMain|gainsMain|globalMain)\s", mt):
        ls = mt.rfind("\n", 0, mm.start()) + 1
        if not mt[ls:mm.start()].lstrip().startswith("--"):
            m = mm
            break
    if not m:
        sys.exit("wire: no main call found")
    i = m.end()

    def arg(s, i):
        while s[i] == " ":
            i += 1
        j = i
        if s[i] == "(":
            d = 0
            while True:
                if s[j] == "(":
                    d += 1
                elif s[j] == ")":
                    d -= 1
                    if d == 0:
                        return i, j + 1
                j += 1
        while j < len(s) and s[j] not in " \n)":
            j += 1
        return i, j
    a0 = arg(mt, i)
    a1 = arg(mt, a0[1])
    old_call = mt[m.start():a1[1]]
    fn = "wrapModel" if m.group(1) == "globalMain" else "wrap"
    new_call = mt[m.start():a1[0]] + f"({ns}.CxxConcepts.{fn} {mt[a1[0]:a1[1]]})"
    if mt.count(old_call) != 1:
        sys.exit("wire: call not unique")
    first_import = re.search(r"^import .*$", mt, re.M)
    imp_old = first_import.group(0)
    edits.append({"file": f"{ns}/Main.lean", "replace": [[imp_old, f"{imp_old}\nimport {ns}.CxxConcepts"], [old_call, new_call]]})
json.dump({"root": root, "edits": edits}, sys.stdout, ensure_ascii=False)
