#!/usr/bin/env python3
"""CX2: add two acts to a CXH engine file (additive; the other acts unchanged):
`.copy field` (the concept's own JSON value passed to the model's input `field`) and `.separate` (a married couple's
line taxed as two single persons; every heading's difference booked). usage: eng_acts.py <engine.lean>..."""
import sys

ACT_DECL = '''  /-- the concept's own value (any JSON) passed to the model's household or person input `field` -/
  | copy (field : String)
  /-- a couple taxed as two single persons: the first adult with the children and the household's other income,
  the second adult alone -/
  | separate
'''
HELPERS = '''/-- The second adult of a line alone, as a single person (same year, date, region). -/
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

'''
ACT_CASES = '''  | .copy field =>
    let h' := if r.who == .household then h.setObjVal! field (h.getObjValD r.key)
      else if r.who == .adult then mapIdx h "adults" i (fun a => a.setObjVal! field (a.getObjValD r.key))
      else mapIdx h "children" i (fun a => a.setObjVal! field (a.getObjValD r.key))
    let g' := withHh g h'
    { g := g', out := st.out ++ delta m args g g' .every r.name r.statute x }
  | .separate =>
    match arr h "adults" with
    | a0 :: a1 :: _ =>
      let g1 := withHh g ((h.setObjVal! "adults" (Json.arr #[a0])).setObjVal! "married" (Json.bool false))
      let g2 := soloLine g a1
      { g := g, out := st.out ++ deltaCs (chargesOf m args g1 ++ chargesOf m args g2) (chargesOf m args g) r.name r.statute x }
    | _ => st
'''
for path in sys.argv[1:]:
    s = open(path, encoding="utf-8").read()
    if "| copy (field : String)" in s and "| separate\n" in s:
        print(path, "already has both acts"); continue
    if "| copy (field : String)" in s or "| separate\n" in s:
        sys.exit(f"{path}: has one act only; merge by hand")
    a1 = "  | alias (key : String)\n"
    a2 = "def runAct (m : GlobalModel) (args : List String) (r : Rule) (i : Nat) (person : Json) (x : Int) (st : St) (a : Act) : St :="
    a3 = "  | .levy o br lv name rate =>\n"
    for a in (a1, a2, a3):
        if s.count(a) != 1:
            sys.exit(f"{path}: anchor {s.count(a)}x: {a[:50]!r}")
    s = s.replace(a1, a1 + ACT_DECL, 1).replace(a2, HELPERS + a2, 1).replace(a3, ACT_CASES + a3, 1)
    open(path, "w", encoding="utf-8").write(s)
    print(path, "patched")
