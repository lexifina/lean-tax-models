#!/usr/bin/env python3
"""CX2 item 3: household unit, separate assessment. CXH engine gains an act `.separate`: a married couple's line is
taxed as two single persons (the first adult keeps the children and the household's other income), and every
heading's difference is booked. Specs: FR (year of marriage), LU (art. 3ter), DE (§ 26a), IE (s. 1016)."""
import os, sys, shutil
C = os.path.expanduser("global/loopholes/cover")
eng = f"{C}/CXH/bin/engine.lean"
s = open(eng, encoding="utf-8").read()
if "| separate\n" not in s:
    a1 = "  | copy (field : String)\n"
    assert s.count(a1) == 1
    s = s.replace(a1, a1 + "  /-- a couple taxed as two single persons: the first adult with the children and the household's other income,\n  the second adult alone -/\n  | separate\n", 1)
    a2 = "def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :="
    assert s.count(a2) == 1
    s = s.replace(a2, '''/-- The second adult of a line alone, as a single person (same year, date, region). -/
def soloLine (g : CanonGlobal) (ad : Json) : CanonGlobal :=
  let hc := Json.mkObj [("id", Json.str s!"{g.id}#spouse"), ("year", toJson g.year), ("adults", Json.arr #[ad]),
    ("married", Json.bool false), ("children", Json.arr #[])]
  let hc := ["region", "usState", "provinceDec31", "canton", "municipality", "state"].foldl
    (fun acc k => if has (hhJ g) k then acc.setObjVal! k ((hhJ g).getObjValD k) else acc) hc
  match parseCanon hc with
  | .ok c =>
    let raw := ["disposals", "transfers", "incomes", "assets", "purchases", "consumption", "property", "flows",
      "documents", "securitiesTrades", "gambling", "company", "incomePayers", "netWealth"].foldl
      (fun acc k => if has acc k then acc.setObjVal! k Json.null else acc) g.raw
    { g with household := c, incomes := [], assets := [], disposals := [], transfers := [], purchases := [],
             consumption := [], raw := if has g.raw "household" then raw.setObjVal! "household" hc else hc }
  | .error _ => g

/-- Charges `a` less charges `b`, heading by heading. -/
def deltaCs (a b : List Charge) (name statute : String) (base : Int) : List Charge :=
  let keys := ((a ++ b).map (fun c => (c.oecd, c.bearer, c.level))).eraseDups
  keys.filterMap fun (o, br, lv) =>
    let d := sumOf a o br lv - sumOf b o br lv
    if d == 0 then none else some (flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base))

''' + a2, 1)
    a3 = "  | .copy field =>\n"
    assert s.count(a3) == 1
    s = s.replace(a3, '''  | .separate =>
    let as := arr h "adults"
    match as with
    | a0 :: a1 :: _ =>
      let g1 := withHh g ((h.setObjVal! "adults" (Json.arr #[a0])).setObjVal! "married" (Json.bool false))
      let g2 := soloLine g a1
      { g := g, out := st.out ++ deltaCs (chargesOf m args g1 ++ chargesOf m args g2) (chargesOf m args g) r.name r.statute x }
    | _ => st
''' + a3, 1)
    open(eng, "w", encoding="utf-8").write(s)

SEP = '''  { key := "assessmentUnit", who := .household, name := "{NAME}",
    statute := "{ST}",
    taxable := fun h _ => if str h "assessmentUnit" == "separate" && flag h "married"{COND} then 1 else 0,
    acts := [.separate] },
'''
specs = {
    "FR": ("Imposition distincte des époux l'année du mariage",
           "CGI art. 6, 1 (imposition commune des époux et partenaires de PACS) et 5 (l'année du mariage ou de la conclusion du PACS, les époux peuvent opter pour l'imposition distincte); the children are attached to the first adult",
           ' && flag h "marriedThisYear"'),
    "LU": ("Imposition individuelle des conjoints",
           "L.I.R. art. 3 (imposition collective des époux) et art. 3ter (1)-(2) (sur demande conjointe, les conjoints sont imposés individuellement sur leur revenu imposable ajusté; imposition pure, the reallocation option not modelled); the children are attached to the first adult",
           ""),
    "DE": ("Einzelveranlagung von Ehegatten",
           "EStG § 26 (1) und (2) (Ehegatten wählen zwischen Einzelveranlagung und Zusammenveranlagung), § 26a (1) (Einzelveranlagung: jedem Ehegatten sind die von ihm bezogenen Einkünfte zuzurechnen; Grundtarif, § 32a (1)); die Kinder dem ersten Ehegatten zugeordnet",
           ""),
    "IE": ("Assessment of spouses as single persons",
           "TCA 1997 s. 1016 (either spouse may elect to be assessed as a single person; each is then taxed on own income with the single person's credits and band), s. 1017 (joint assessment otherwise); the children are attached to the first adult",
           ""),
}
for cc, (name, st, cond) in specs.items():
    src = open(f"{C}/CXH/specs/{cc}.lean", encoding="utf-8").read()
    if "assessmentUnit" in src:
        continue
    rule = SEP.replace("{NAME}", name).replace("{ST}", st).replace("{COND}", cond)
    import re
    m = re.search(r"def (\w+)(?: \([^)]*\))+ : List Rule := \[\n|def rules25 : List Rule := \[\n", src)
    if not m:
        sys.exit(f"{cc}: no rule list")
    src = src[:m.end()] + rule + src[m.end():]
    os.makedirs(f"{C}/CX2/specs", exist_ok=True)
    if not os.path.exists(f"{C}/CX2/backup/CXH.spec.{cc}.lean"):
        shutil.copy(f"{C}/CXH/specs/{cc}.lean", f"{C}/CX2/backup/CXH.spec.{cc}.lean")
    open(f"{C}/CX2/specs/{cc}.lean", "w", encoding="utf-8").write(src)
    print(cc, "spec written; rule list:", m.group(0).strip())
