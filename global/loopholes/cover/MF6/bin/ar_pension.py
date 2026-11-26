#!/usr/bin/env python3
"""MF6: AR pensions (Ley de Impuesto a las Ganancias art. 82 (c), art. 30 last paragraphs) into the MF config."""
import json, os, shutil
C = os.path.expanduser("global/loopholes/cover")
cp = f"{C}/MF/work/cfg/ar.json"
bk = f"{C}/MF6/work/cfgbak/MF.ar.pension.json"
if not os.path.exists(bk):
    shutil.copy2(cp, bk)
cfg = json.load(open(cp))
cfg["fixes"] = [f for f in cfg["fixes"] if f.get("id") not in ("pension25", "pension26")]

STAT = {
    "2025": ("ArTax", "2919425768", "",
             "LIG art. 82 (c), art. 30 (a), (b), (c) 2 and the deduccion especifica of 8 haberes minimos garantizados (Ley 24.241 art. 125): ARCA, Deduccion especifica mensual acumulada 2025 (ANSES Res. 1247/2024 to 359/2025): 29.194.257,68"),
    "2026": ("ArTax26", "3858087952", "(if ArTax26.rentTaxable c then c.rentalIncome else 0)",
             "LIG art. 82 (c), art. 30 (a), (b), (c) 2 and the deduccion especifica of 8 haberes minimos garantizados (Ley 24.241 art. 125): ARCA, Deduccion especifica mensual acumulada 2026 (ANSES Res. 381/2025 to 284/2026: 31.608.903,36 to October; November and December at October's haber 435.748,51)"),
}
for y, (ns, espec, rent, statute) in STAT.items():
    rent = rent or "c.rentalIncome"
    code = f"""let c := m.route g;
  let n := c.adults.length;
  if c.adults.all (fun a => a.pension ≤ 0) then [] else
  let share := fun (x : Int) (i : Nat) => if n = 1 then x else if i = 0 then half1 x else half2 x;
  let w5 := (c.bool? "w5Contrib").getD true;
  let espec : Int := {espec};
  let lowB := fun (j : Nat) (withP : Bool) => ((c.adults[j]?).map (fun a => c.married && decide ((a.wages + a.selfEmployment + (if withP then pos a.pension else 0)) * 100 ≤ {ns}.mni))).getD false;
  let ptp := fun (wages self rental pension : Int) (married : Bool) (kids : Nat) =>
    (let w := wages * 100;
     let p := pos pension * 100;
     let contrib := if w5 then divR .halfUp (1100 * {ns}.sipaBase w + 600 * pos w) BP else divR .halfUp ({ns}.contribRate * w) BP;
     let net := w - contrib + p + self * 100 + rental * 100;
     let famB := (if married then {ns}.conyuge else 0) + {ns}.hijo * (kids : Int);
     let esp := if 0 < wages ∨ 0 < p then min {ns}.especial2 (pos (w - contrib) + p) else 0;
     let reg := {ns}.mni + famB + esp + (if 0 < wages ∨ 0 < p then divR .down ({ns}.mni + famB + esp) 12 else 0);
     let other := pos (w - contrib) + self * 100 + rental * 100;
     let ded := if 0 < p ∧ other ≤ {ns}.mni ∧ {ns}.mni + esp < espec then espec + famB else reg;
     {ns}.sched.tax (Rule.mk .halfUp 1) (pos (net - ded)));
  let rows := c.adults.zip (List.range n);
  let kidsOf := fun (i : Nat) => if i = 0 then c.childrenUnder 18 else 0;
  let withP := sumInts (rows.map fun (a, i) => ptp a.wages a.selfEmployment (share {rent} i) a.pension (lowB (1 - i) true) (kidsOf i));
  let without := sumInts (rows.map fun (a, i) => ({ns}.personTax a.wages a.selfEmployment (share {rent} i) (lowB (1 - i) false) (kidsOf i) w5).1);
  let amt := divR .halfUp withP 100 - divR .halfUp without 100;
  if 0 < amt then [flatCharge .pit "Impuesto a las ganancias: jubilaciones y pensiones (art. 82 c)" amt (event := "pensions") (statute := "{statute}") (base := sumInts (c.adults.map fun a => pos a.pension))] else []"""
    cfg["fixes"].append({"kind": "lean", "id": f"pension{y[2:]}", "by": "MF6", "years": [y], "code": code,
                         "trigger": "any((a.get('pension') or 0) > 0 for a in H.get('adults', []))",
                         "charges": ["^Impuesto a las ganancias: jubilaciones y pensiones"]})
add = ("\n* Adults' `pension` (MF6): jubilaciones and pensiones are fourth-category income (art. 82 (c)); the deductions of "
       "art. 30 (a), (b) and (c) 2 (3,8 times (a), with the twelfth) apply as to wages, and the deduccion especifica of eight "
       "haberes minimos garantizados per month of the year replaces (a) and (c) when it is larger, for a person whose other "
       "net income does not exceed (a) (the Bienes Personales condition is not read; the twelfth is not added to the "
       "deduccion especifica: reading). The pension's tax is the person's tax with the pension less the model's tax without it. "
       "Annual amounts: ARCA tables 2025 (29.194.257,68) and 2026 (to October, November and December at October's haber).")
if "Adults' `pension` (MF6)" not in cfg["doc"]:
    cfg["doc"] = cfg["doc"].rstrip() + "\n" + add
json.dump(cfg, open(cp, "w"), indent=1, ensure_ascii=False)
open(cp, "a").write("\n")
ex = f"{C}/MF6/work/extra/ar.jsonl"
L = lambda i, ad, **k: json.dumps({"schema": "global/2.0", "entity": "household", "year": 2025, "household": dict({"adults": ad, "married": len(ad) > 1, "children": []}, **k), "id": f"mf6-ar-p{i}"})
lines = [L(0, [{"age": 67, "pension": 46000000}]), L(1, [{"age": 67, "pension": 20000000}]),
         L(2, [{"age": 67, "pension": 46000000, "wages": 3000000}]), L(3, [{"age": 67, "pension": 46000000, "wages": 20000000}]),
         L(4, [{"age": 67, "pension": 46000000}, {"age": 66, "pension": 2000000}]), L(5, [{"age": 67, "pension": 150000000}], rentalIncome=10000000),
         L(6, [{"age": 67, "wages": 46000000}])]
have = open(ex).read() if os.path.exists(ex) else ""
with open(ex, "a") as f:
    for l in lines:
        if json.loads(l)["id"] not in have:
            f.write(l + "\n")
print("ok", len(cfg["fixes"]))
