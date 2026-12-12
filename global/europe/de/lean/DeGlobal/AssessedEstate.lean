import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Statutory tariff on a separately assessed taxable acquisition. ErbStG §10(1):
taxable acquisition rounded down to100EUR; §19(1) whole-acquisition class rates;
§19(3) half/three-quarters threshold-excess restriction. This explicit stage is
before foreign credits, preferential business tariffs, repeated-transfer credits
and annual-rent elections. The source input already includes valuation/allowances.
This separately stated tariff stage applies in both 2025 and 2026. Official
ErbStG §§10(1),19(1),(3) fetched 2026-11-26, version amended 22 June 2026:
"Der steuerpflichtige Erwerb wird auf volle 100 Euro nach unten abgerundet";
"über 26 000 000" / class I "30". The 2025 computation remains unchanged.
BMF ErbStH2020 H E28a.1 explicitly labels taxable
acquisition116982200 and "Steuer nach Stkl. I (30%)"35094660; the separate
87542500 "Saldo" is an asset ratio numerator, not this tariff tax.
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__19.html
-/
namespace DeGlobal.AssessedEstate
open TaxKernel TaxKernel.Global Lean

def tax (cl value : Int) : Int :=
  let b := toMultiple .down 100 (pos value)
  let bands : List (Int × Int) :=
    if cl == 1 then [(75000,700),(300000,1100),(600000,1500),(6000000,1900),
      (13000000,2300),(26000000,2700),(0,3000)]
    else if cl == 2 then [(75000,1500),(300000,2000),(600000,2500),(6000000,3000),
      (13000000,3500),(26000000,4000),(0,4300)]
    else [(75000,3000),(300000,3000),(600000,3000),(6000000,3000),
      (13000000,5000),(26000000,5000),(0,5000)]
  let chosen := bands.find? (fun x => x.1 == 0 || b <= x.1)
  let rate := (chosen.getD (0,0)).2
  let previous := (bands.filter fun x => x.1 > 0 && x.1 < b).getLast?
  let full := divR .down (b * rate) BP
  match previous with
  | none => full
  | some (limit, oldRate) =>
      min full (divR .down (limit * oldRate) BP +
        divR .down ((b-limit) * (if rate <= 3000 then 50 else 75)) 100)

def supportedYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def enabled (g : CanonGlobal) : Bool :=
  supportedYear g && TaxKernel.K.«deAssessmentStage».str g.raw "" == "tariff19"

def charges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t,k) =>
    let raw := (TaxKernel.K.«transfers».arr g.raw).getD k Json.null
    let value := TaxKernel.K.«deAssessedTaxableAcquisition».int raw 0
    let cl := TaxKernel.K.«deTariffClass».int raw 3
    charge .estate (if t.kind == .gift then "Schenkungsteuer" else "Erbschaftsteuer")
      value (fun v => toMultiple .down 100 (pos v)) (tax cl)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {k+1}")
      (statute := "ErbStG §§10(1),19(1),(3): separately stated assessed taxable acquisition and class; tariff stage before credits/elections")
end DeGlobal.AssessedEstate
