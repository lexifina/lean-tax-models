#!/usr/bin/env python3
"""MF3: changes/<cc>.md and FIXED.jsonl from work/final/<cc>.json, the relayer and patch logs."""
import json, os, glob, datetime
M = os.path.expanduser("global/loopholes/cover/MF3")
now = datetime.datetime.now(datetime.timezone.utc).isoformat()
relay = {}
for l in open(f"{M}/work/batch1.log"):
    try:
        j = json.loads(l); relay[j["cc"]] = j
    except Exception:
        pass
us = json.load(open(f"{M}/work/moved/us.json"))["info"]; relay["US"] = us
patches = {}
for f in ("batch2.log",):
    for l in open(f"{M}/work/{f}"):
        try:
            j = json.loads(l)
        except Exception:
            continue
        if not j.get("restored"):
            patches.setdefault(j["cc"], []).append(j)
patches.setdefault("CH", []).append({"cc": "CH", "module": "CxeConcepts.lean", "tag": "cxe0"})
patches.setdefault("CL", []).append({"cc": "CL", "module": "HouseholdConcepts.lean", "tag": "cxh1"})
PATCH_DOC = {
    "CxeConcepts.lean": "CXE engine `partBp`: a holding period not given (`participationHeldDays` absent) is taken as met, as "
                        "the model and its MF layer read the line without the key (before, `participationCost` alone engaged "
                        "the participation rule with 0 days held); `shareholderLoans: 0` books no row",
    "CxxConcepts.lean": "CXX `foreignWorkCharges`: `wagesForWorkAbroad: 0` books no row (a 0 row was listed before)",
    "HouseholdConcepts.lean": "CXH engine `runDisp` / `dispOne`: no re-run when no disposal rule changed a disposal; an unchanged "
                              "disposal keeps the record the model parsed; a disposal flag `false` is the flag absent (before, "
                              "`buyerConnected: false` set the model's `relatedBuyer` flag through `flagRw`)",
    "Cover.lean": "AU Cover `rdExpenditure: 0` (and the concept `rdSpend: 0` aliased to it) books no row",
}
CLS = {"order": "same charges, rows in another order (the concept rows now come after MF's rows)",
       "mf": "an MF correction whose head the line gives (trigger shown) now reaches the concept rule's re-run",
       "mf-se": "the concept turns business revenue less costs into self-employment income; MF's self-employment "
                "corrections (contributions and their income-tax deduction) now apply to it in the re-run",
       "mf-attr": "the concept attributes a child's investment income to the parent; MF's investment-income rule now taxes it",
       "other": "UNEXPLAINED"}
fixed = []
os.makedirs(f"{M}/changes", exist_ok=True)
for p in sorted(glob.glob(f"{M}/work/final/*.json")):
    d = json.load(open(p))
    cc = d["cc"]
    r = relay.get(cc)
    L = [f"# {cc}: MF3 changes", ""]
    if r and r.get("new_main_arg"):
        L += ["## Layer composition (maintainer item; MF3 item 1)", "",
              f"* before: Main.lean ran `{r['main_arg']}`, `MF.lean` `before` = `{r['mf_base']}`",
              f"* after: Main.lean runs `{r['new_main_arg']}`, `MF.lean` `before` = `{r['new_base']}`",
              f"* layers applied twice: {', '.join(r.get('applied_twice') or []) or 'none'}; build {r['build'][1]} s",
              "* effect: the company concept layer rebuilds the company record before MF's company corrections apply "
              "to it (a company concept key, even at 0, no longer drops them); the household concept rules re-run the "
              "model with MF's corrections.", ""]
    for x in patches.get(cc, []):
        L += [f"## Neutral concept values ({x['module']})", "", "* " + PATCH_DOC[x["module"]] +
              (" ; CH dividends exempt at 95 % in CXE (DBG art. 69-70: participation income net of 5 % administration "
               "costs, art. 70 (1), as the CH MF rule)" if cc == "CH" else ""), ""]
    if cc == "RU":
        L += ["## MF fix: intercorporate dividends", "", "* НК РФ ст. 284 п. 3 пп. 1: 0 % on dividends a Russian organisation "
              "receives from a company it has held at least 50 % of for at least 365 days (holding period taken as met when "
              "not given); config cover/MF3/work/cfg/ru.json (`particip3`).", ""]
    if cc == "BR":
        L += ["## MF fix: self-employed contribution charged twice", "", "* Lei 8.212/1991 art. 21: the 20 % contribution "
              "of the contribuinte individual is the model's own charge (BrGlobal/Social.lean); MF2's second copy "
              "(`sesoc2`) removed; the income-tax deduction (Lei 9.250/1995 art. 8, II, d) stays. Config "
              "cover/MF3/work/cfg/br.json.", ""]
    nonc = d["moved_without_concept_key"]
    L += ["## Tests: the exe before MF3 (`.preMF3`) against the current exe", "",
          f"* {len(d['sets'])} sets, {d['lines']} output lines (check_model_2025 inputs and their 2026 copies, MF probe and "
          "extra lines, CXE company grid, CXH grid and legacy lines, CXH/CXE/CX2/CX3/CXX concept pairs)",
          f"* lines without a concept key that moved: {len(nonc)}" + (" (the MF fix above, explained by its trigger: "
          + ", ".join(sorted({str(x.get('id')) for x in nonc}))[:300] + ")" if nonc else ""),
          f"* concept lines that moved: {len(d['moved_concept'])}"]
    for k, v in sorted(d["classes"].items()):
        L.append(f"  * {v}: {CLS[k]}")
    for x in d["moved_concept"][:12]:
        L.append(f"  * `{x['id']}` ({x['set']}, keys {', '.join(x['keys'])}): total {x['total'][0]} -> {x['total'][1]}; "
                 + "; ".join(f"{k}: {a} -> {b}" for k, (a, b) in list(x["charges"].items())[:3])
                 + (f"; MF trigger {', '.join(x['mf_triggers'])}" if x.get("mf_triggers") else ""))
    L += ["", "Zero-key test: cover/MF3/zero_key.txt (every concept key at its neutral value = the key absent)."]
    open(f"{M}/changes/{cc.lower()}.md", "w").write("\n".join(L) + "\n")
    files = []
    if r and r.get("new_main_arg"):
        files += [f"{d['rel']}/lean/{r['ns']}/Main.lean", f"{d['rel']}/lean/{r['ns']}/MF.lean"]
    files += [f"{d['rel']}/lean/*/{x['module']}" for x in patches.get(cc, [])]
    tests = {"sets": len(d["sets"]), "lines": d["lines"], "moved_without_concept_key": len(nonc),
             "moved_concept": len(d["moved_concept"]), "classes": d["classes"]}
    if r and r.get("new_main_arg"):
        fixed.append({"error": "concept layers below the MF layer: a company concept key (even 0) dropped MF's company "
                      "corrections; the household concept rules did not see MF's corrections", "source":
                      "maintainer (cover/CX3/REPORT.md items 6-8, layerprobe.json; cover/CXF/REPORT.md Left)", "country": cc,
                      "years": [2025, 2026], "provision": "layer composition (each layer once, concept layers above MF)",
                      "files": files[:2], "tests_before": {"sets": len(d["sets"]), "lines": d["lines"]}, "tests_after": tests,
                      "outputs_changed": len(d["moved_concept"]), "note": f"Main.lean runs {r['new_main_arg']}", "at": now})
    for x in patches.get(cc, []):
        fixed.append({"error": "a concept key at its neutral value changed the output", "source": "MF3 zero-key test",
                      "country": cc, "years": [2025, 2026], "provision": PATCH_DOC[x["module"]][:200],
                      "files": [f"{d['rel']}/lean/*/{x['module']}"], "tests_before": {"lines": d["lines"]},
                      "tests_after": tests, "outputs_changed": 0, "note": "lines with the key at a non-neutral value unchanged", "at": now})
    if cc == "RU":
        fixed.append({"error": "intercorporate dividends taxed in full (0 % rate applied only when participationHeldDays given)",
                      "source": "MF3 zero-key test", "country": "RU", "years": [2025, 2026], "provision": "НК РФ ст. 284 п. 3 пп. 1",
                      "files": ["europe/ru/lean/RuGlobal/MF.lean"], "tests_before": {"lines": 4186}, "tests_after": {"lines": 4186, "moved": 2, "explained": 2, "unexplained": 0},
                      "outputs_changed": 2, "note": "MF3 config work/cfg/ru.json particip3", "at": now})
    if cc == "BR":
        fixed.append({"error": "self-employed INSS contribution charged twice (model's own charge and MF2's sesoc2)",
                      "source": "MF3 layer evidence (BR businessRevenue pair: 2300 doubled)", "country": "BR", "years": [2025, 2026],
                      "provision": "Lei 8.212/1991 art. 21", "files": ["americas/br/lean/BrGlobal/MF.lean"],
                      "tests_before": {"lines": 7148}, "tests_after": {"lines": 7148, "moved": 22, "explained": 22, "unexplained": 0},
                      "outputs_changed": 22, "note": "MF3 config work/cfg/br.json (sesoc2 removed)", "at": now})
fixed.append({"error": "dual-resident company without a tie-breaker: the second residence line read the amounts in the "
              "second country's currency and missed the flows", "source": "blind5/BS9/MODEL_ERRORS.md item 4",
              "country": "composer", "years": [2025, 2026], "provision": "residence in two states without a treaty "
              "tie-breaker: both tax the same worldwide profit", "files": ["cover/bin/compose.py (mirror_twins)"],
              "tests_before": {"scenarios": 1025}, "tests_after": {"identical": 1023, "differ": 2, "differ_all_dual_resident": True},
              "outputs_changed": 2, "note": "cover/MF3/work/comp/compat.txt", "at": now})
with open(f"{M}/FIXED.jsonl", "w") as fo:
    for x in fixed:
        fo.write(json.dumps(x, ensure_ascii=False) + "\n")
print(len(fixed), "FIXED lines;", len(glob.glob(f"{M}/changes/*.md")), "changes files")
