import TaxKernel.Global2.Vehicle
import R5Common

/-!
# Lebanon 2025 & 2026: Annual motor-vehicle circulation tax (رسوم السير السنوية / ميكانيك, OECD 5200)

Primary official sources:
* **Budget Law No. 324 of 12/02/2024** (OG No. 7 of 15/02/2024), **Article 70 (ثالثاً)** — held official copy
  `law/legiliban_budget324_2024_sections.html` (sha256 `fd6e7a816cefbcf1813a2bcc3789bfe5cf561dbea9d5e3a39e706faa5b527dc3`,
  `http://legiliban.ul.edu.lb/Law.aspx?lawId=330076`):
  "تُعدّل رسوم السير السنوية لجميع المركبات والآليات على اختلاف أنواعها ومن جميع الفئات خصوصية وعمومية":
  annual lump-sum circulation fee (LBP) by vehicle age relative to year of manufacture/first registration and fiscal horsepower (`fiscalHp`):
  - Category 4 (`أقل من سنتين`, age < 2): 1–3 HP 1,500,000; 4–10 HP 3,250,000; 11–20 HP 5,250,000; 21–30 HP 10,500,000;
    31–40 HP 15,250,000; 41–50 HP 25,000,000; 51+ HP 31,000,000.
  - Category 3 (`بين 4 سنوات وسنتين`, 2 ≤ age ≤ 4): 1–3 HP 1,000,000; 4–10 HP 1,550,000; 11–20 HP 2,450,000;
    21–30 HP 5,050,000; 31–40 HP 7,300,000; 41–50 HP 12,000,000; 51+ HP 15,000,000.
  - Category 2 (`بين 12 سنة وخمس سنوات`, 5 ≤ age ≤ 12): 1–3 HP 400,000; 4–10 HP 750,000; 11–20 HP 1,200,000;
    21–30 HP 2,400,000; 31–40 HP 3,100,000; 41–50 HP 5,100,000; 51+ HP 7,150,000.
  - Category 1 (`13 سنة وما فوق`, age ≥ 13): 1–3 HP 200,000; 4–10 HP 300,000; 11–20 HP 530,000; 21–30 HP 1,090,000;
    31–40 HP 1,400,000; 41–50 HP 2,300,000; 51+ HP 2,880,000.
  - Additional annual fee for petrol/diesel freight trucks ("كما يستوفى رسم سنوي إضافي عن كل كلغ أو كسره من الحمولة الصافية
    لجميع سيارات الشحن العاملة على البنزين أو المازوت: 250 ل.ل."): flagged in `unsupported` when `kind == "truck"`
    because `massKg` does not identify net payload.
* **Non-polluting vehicles first-registration relief (2025 & 2026)**:
  - **Budget Law No. 324/2024 art. 69** (replacing Law 10/2022 art. 95, held `law/legiliban_budget324_2024_sections.html`):
    "تعفى جميع السيارات والمركبات والاليات ... الجديدة التي تعمل على الكهرباء full electric ... و70% من رسم التسجيل ورسوم السير
    (الميكانيك) لدى التسجيل للمرة الأولى فقط"; same 70 % relief for new hybrid vehicles (Mild-Hybrid, Hybrid, Plug-in Hybrid)
    imported within 5 years of entry into force.
  - **2026 Budget Law (Law No. 40 of 10/02/2026) art. 53** (official Ministry of Finance / Institut des Finances
    Citizen Budget 2026, `y2026/research/src/lb/vf4/cb2026.pdf`, sha256 `f82dbf57...`, p. 19): re-enacts the same 70 %
    exemption on registration fee & annual circulation (mechanical) fee upon first registration only for new full-electric
    and hybrid vehicles (within 5 years of entry into force). Annual circulation fee table unchanged in 2025 (Decree 56/2025)
    and 2026 (`cb2026.pdf`).
* Conditions: requires `fiscalHp >= 1` and `firstRegYear > 0` (to determine vehicle age); vehicles missing either attribute
  book no charge and are listed in `unsupported` (grade C). **Grade A** (2025 primary Arabic text; 2026 confirmed in MoF Citizen Budget).
-/

namespace LbGlobal
open TaxKernel TaxKernel.Global R5Common

/-- Fiscal horsepower band index (0..6) under Budget Law 324/2024 art. 70 (ثالثاً). -/
def hpBand (hp : Int) : Option Nat :=
  if hp < 1 then none
  else if hp ≤ 3 then some 0
  else if hp ≤ 10 then some 1
  else if hp ≤ 20 then some 2
  else if hp ≤ 30 then some 3
  else if hp ≤ 40 then some 4
  else if hp ≤ 50 then some 5
  else some 6

/-- Base annual circulation fee (LBP) by `(age, fiscalHp)` under Budget Law 324/2024 art. 70 (ثالثاً). -/
def circulationBaseFee (age hp : Int) : Option Int :=
  match hpBand hp with
  | none => none
  | some idx =>
    let row : List Int :=
      if age < 2 then
        [1500000, 3250000, 5250000, 10500000, 15250000, 25000000, 31000000]
      else if age ≤ 4 then
        [1000000, 1550000, 2450000, 5050000, 7300000, 12000000, 15000000]
      else if age ≤ 12 then
        [400000, 750000, 1200000, 2400000, 3100000, 5100000, 7150000]
      else
        [200000, 300000, 530000, 1090000, 1400000, 2300000, 2880000]
    row[idx]?

/-- True when the vehicle qualifies for the 70 % first-registration exemption (Budget Law 324/2024 art. 69; 2026 Budget Law art. 53). -/
def isFirstRegGreen (v : Vehicle) : Bool :=
  v.newReg && (v.fuel == .electric || v.fuel == .hybrid || v.fuel == .pluginHybrid)

def vehicleCharge (year : Nat) (v : Vehicle) (k : Nat) : Option Charge :=
  if v.firstRegYear == 0 || v.fiscalHp < 1 then none else
  let age : Int := pos ((year : Int) - (v.firstRegYear : Int))
  match circulationBaseFee age v.fiscalHp with
  | none => none
  | some baseFee =>
    let green := isFirstRegGreen v
    let due := if green then divR .down (baseFee * 30) 100 else baseFee
    let st :=
      if green then
        "Budget Law 324/2024 art. 70(3) (annual circulation fee by age & fiscalHp) & art. 69 / 2026 Budget Law art. 53 (70 % exemption on first registration for electric/hybrid)"
      else
        "Budget Law 324/2024 art. 70(3) (annual circulation fee by vehicle age & fiscalHp; unchanged in 2025 Decree 56/2025 & 2026 Budget Law)"
    some (charge .useOfGoods "رسم السير السنوي (الميكانيك)" v.fiscalHp id (fun _ => due)
      (event := s!"vehicle {k + 1} ({v.source})") (level := .central) (statute := st))

def vehiclesFamily : Family :=
  { name := "5200 رسم السير السنوي للمركبات", covers := [.useOfGoods],
    run := fun _ g _ =>
      g.vehicles.zipIdx.filterMap fun (v, k) => vehicleCharge g.year v k }

def vehiclesUnsupported (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.flatMap fun (v, k) =>
    let miss : List String :=
      (if v.fiscalHp < 1 then ["fiscalHp"] else [])
      ++ (if v.firstRegYear == 0 then ["firstRegYear"] else [])
    let missNote :=
      if miss.isEmpty then [] else
      [s!"5200 رسم السير السنوي: vehicle {k + 1} ({v.source}) not computed: missing " ++ String.intercalate ", " miss ++ " (grade C)"]
    let truckNote :=
      if v.kind == "truck" then
        [s!"5200 رسم السير السنوي: vehicle {k + 1} ({v.source}) additional LBP 250/kg net-payload surcharge for petrol/diesel freight trucks (Budget Law 324/2024 art. 70(3)) not computed (massKg does not give net payload)"]
      else []
    missNote ++ truckNote

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Zero-vehicle entities emit no vehicle charge and no vehicle unsupported notes. -/
theorem vehiclesFamily_nil (args : List String) (g : CanonGlobal) (prev : List Charge) (h : g.vehicles = []) :
    vehiclesFamily.run args g prev = [] := by
  simp [vehiclesFamily, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem vehiclesUnsupported_nil (g : CanonGlobal) (h : g.vehicles = []) :
    vehiclesUnsupported g = [] := by
  simp [vehiclesUnsupported, h]

-- Guards: Budget Law 324/2024 art. 70(3) & art. 69 / 2026 Budget Law art. 53
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard circulationBaseFee 0 15 == some 5250000
#guard circulationBaseFee 1 51 == some 31000000
#guard circulationBaseFee 3 25 == some 5050000
#guard circulationBaseFee 8 10 == some 750000
#guard circulationBaseFee 15 35 == some 1400000
#guard (vehicleCharge 2025 { fiscalHp := 20, firstRegYear := 2025, newReg := true, fuel := .electric } 0).map (·.due) == some 1575000
#guard (vehicleCharge 2026 { fiscalHp := 20, firstRegYear := 2025, newReg := false, fuel := .electric } 0).map (·.due) == some 5250000
#guard (vehicleCharge 2025 { fiscalHp := 20, firstRegYear := 0 } 0).isNone

end LbGlobal
