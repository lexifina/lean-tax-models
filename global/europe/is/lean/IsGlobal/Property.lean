import IsGlobal.Pit
import TaxKernel.WellFormed

/-!
# IS 2025 and 2026: Stimpilgjald (4400) and Fasteignaskattur in Reykjavíkurborg (4100)

## 4400 Stimpilgjald (real estate deeds) (grade A)
Sources: Lög nr. 138/2013 um stimpilgjald, Lagasafn 156b (2025-09-01, `is/law/156b_2013_138.xml`) and 158a (2026-10-01, `is/law/158a_2013_138.xml`):
* 3. gr. 1. mgr.: "Greiða skal stimpilgjald af skjölum er varða eignaryfirfærslu fasteigna hér á landi, svo sem afsölum, kaupsamningum og gjafagerningum." (corporate mergers/conversions and charities under lög 90/2003 4. gr. 9. tölul. exempt: not modelled).
* 4. gr. 2. mgr.: "Stimpilgjald af gjaldskyldu skjali sem kveður á um eignaryfirfærslu fasteignar ákvarðast eftir matsverði eins og það er skráð í fasteignaskrá þegar gjaldskylda stofnast" (modelled: `p.assessed` when given, else `p.price` with note).
* 5. gr. 1. mgr. (in force 2025 and 2026): "Af gjaldskyldum skjölum skal greiða: 1. 0,8% stimpilgjald ef rétthafi er einstaklingur, 2. 1,6% stimpilgjald ef rétthafi er lögaðili." (modelled: `g.entity == .company` pays 1,6 %; individuals pay 0,8 %).
* 5. gr. 2. mgr.: forced-sale mortgagee half-rate (not modelled).
* 5. gr. 3. mgr. (in force 2025 and 2026): "Þegar um er að ræða fyrstu kaup einstaklings á íbúðarhúsnæði greiðist hálft stimpilgjald af gjaldskyldu skjali." (modelled: 0,4 % when `g.entity != .company`, `p.firstHome == true`, and `p.kind == .home`; partial-share cap when a spouse previously owned housing not modelled).

## 4100 Fasteignaskattur — municipal level: Reykjavíkurborg (grade A)
Sources:
* Lög nr. 4/1995 um tekjustofna sveitarfélaga, 3.-5. gr. (`baltic/is/refs/law/156b-1995.4.xml` and `158a-1995.4.xml`):
  - 3. gr. 1.-3. mgr.: "Leggja skal árlega fasteignaskatt á allar fasteignir sem metnar eru í fasteignamati 31. desember á næstliðnu ári ... Stofn til álagningar fasteignaskatts á allar fasteignir skal vera fasteignamat þeirra. ... a. Allt að 0,5% af fasteignamati: Íbúðir og íbúðarhús ásamt lóðarréttindum..."
* Reykjavíkurborg official tariff pages (`is/law/reykjavik_fasteignagjold_2025_wb.html`, 2025-06-24; `is/law/reykjavik_fasteignagjold_2026.html`, 2026-11-26):
  - 2025 ("Álagning fasteignagjalda 2025") and 2026 ("Álagning fasteignagjalda 2026"):
    "A-skattflokkur 0,18% af fasteignamati: Íbúðir og íbúðarhús ásamt lóðarréttindum...",
    "B-skattflokkur 1,32% af fasteignamati", "C-skattflokkur 1,60% af fasteignamati".
* Scope: `AssetKind.home` is unambiguously `íbúðarhús` (A-skattflokkur, 0,18 %); `AssetKind.realEstate` and `AssetKind.land` do not separate residential rental/agricultural (A, 0,18 %), institutional (B, 1,32 %) and commercial (C, 1,60 %) uses, so they remain flagged as unmodelled rather than over-taxed. Low-income pensioner rebate and church/museum/embassy exemptions (5. gr.) not modelled.
-/

namespace IsGlobal.Property
open TaxKernel TaxKernel.Global

def stimpBase (p : Purchase) : Int := pos (if 0 ≤ p.assessed then p.assessed else p.price)

def stimpRateBp (isCompany : Bool) (p : Purchase) : Int :=
  if ![AssetKind.home, .realEstate, .land].contains p.kind then 0
  else if isCompany then 160
  else if p.firstHome && p.kind == .home then 40
  else 80

def stimpAmount (isCompany : Bool) (p : Purchase) : Int :=
  divR .down (stimpRateBp isCompany p * stimpBase p) BP

def stimpStatute : String :=
  "Lög nr. 138/2013 um stimpilgjald 3.-5. gr. (einstaklingar 0,8 %, fyrstu kaup á íbúðarhúsnæði 0,4 %; lögaðilar 1,6 %)"

def stimpCharges (g : CanonGlobal) : List Charge :=
  let isCo := g.entity == .company
  (g.purchases.zipIdx.filter fun (p, _) => [AssetKind.home, .realEstate, .land].contains p.kind).map fun (p, i) =>
    let b := stimpBase p
    charge .transactions "Stimpilgjald (real estate)" b id (fun _ => stimpAmount isCo p)
      (event := s!"purchase {i + 1}") (statute := stimpStatute)

/-- Reykjavíkurborg A-skattflokkur (0,18 % af fasteignamati) on residential homes (`AssetKind.home`). -/
def fasteignHome : PropertyTax :=
  { name := "Fasteignaskattur (Reykjavík, A-skattflokkur)", sched := Schedule.flat 18, kinds := [.home] }

-- provenance: property (well-formedness of the parameter record)
theorem fasteignHome_valid : TaxKernel.Global.PropertyTax.wf fasteignHome = true := by decide

def fasteignStatute : String :=
  "Lög nr. 4/1995 um tekjustofna sveitarfélaga 3. gr. 1. mgr. a-liður; Reykjavíkurborg álagning fasteignagjalda: A-skattflokkur 0,18 % af fasteignamati"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Stimpilgjald (real estate)", covers := [.transactions],
     run := fun args g prev => stimpCharges g },
   { name := "4100 Fasteignaskattur (Reykjavík)", covers := [.propertyRecurrent],
     run := fun args g prev => fasteignHome.charges g.assets fasteignStatute }]

def absent : List Absent := []

def notes : List String :=
  ["IS 4400 Stimpilgjald: Lög nr. 138/2013 3.-5. gr. (Lagasafn 156b/158a) (grade A)",
   "IS 4100 Fasteignaskattur (Reykjavíkurborg): Lög nr. 4/1995 3. gr. + reykjavik.is 2025/2026 (0,18 % on homes) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .realEstate || a.kind == .land) then
    ["4100 fasteignaskattur on non-home realEstate/land: building tax class A (0,18 %), B (1,32 %) or C (1,60 %) under Lög nr. 4/1995 3. gr. is not stated"]
   else [])
  ++ (if g.assets.any (fun a => a.kind == .home && a.assessed < 0) then
    ["4100 fasteignaskattur base is fasteignamat (Lög nr. 4/1995 3. gr. 2. mgr.): market value used where assessed is absent"]
   else [])
  ++ (if g.purchases.any (fun p => [AssetKind.home, .realEstate, .land].contains p.kind && p.assessed < 0) then
    ["4400 stimpilgjald base is fasteignamat (Lög nr. 138/2013 4. gr. 2. mgr.): price used where assessed is absent"]
   else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stimpAmount false { kind := .home, price := 200000 } == 1600
#guard stimpAmount false { kind := .home, price := 2000000, firstHome := true } == 8000
#guard stimpAmount true  { kind := .home, price := 2000000, firstHome := true } == 32000
#guard stimpAmount true  { kind := .realEstate, price := 10000000, assessed := 8000000 } == 128000
#guard stimpAmount false { kind := .vehicle, price := 100000 } == 0
#guard fasteignHome.amount { kind := .home, value := 80000000, assessed := 60000000 } == 108000

end IsGlobal.Property
