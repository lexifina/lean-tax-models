import TmGlobal.Sub
import TmGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Turkmenistan 2025: VAT (5111) and excises (5121)

Source: Tax Code of Turkmenistan (Russian text), mejlis.gov.tm > Codes, consolidated with the amending laws up to
12 April 2025 (Ведомости 2025 № 1 ст. 4) (`world/B05-former-ussr/tm/law/mejlis_code10_taxcode_20261120.txt`,
fetched 2026-11-20 by the 1.x TM builder; the articles used carry no amendment after 2024; sha256 in `law/SOURCES.tsv`).
* **art. 103**: "15 процентов - в отношении других налогооблагаемых операций"; 0 % for art. 105 (exports).
* **art. 95 (2)**: not VAT payers: "юридические лица частной формы собственности" and individual entrepreneurs under
  the simplified system. A company line with flag `private` therefore owes no VAT.
* **art. 106 (1)** no VAT on: urban public passenger transport (taxis excepted); medicines; health services;
  education; insurance; food products other than excisable goods; catering ("продукции общественного питания");
  housing and communal services to the population, rent included.
* **art. 119** excise on goods produced in Turkmenistan, ad valorem "от стоимости": beer 34,5 %; grape wines,
  spirits and other alcoholic drinks with alcohol up to 20 % 44,85 %, over 20 to 30 % 70,15 %, over 30 % 88,55 %;
  petrol 40 %; diesel 40 %. Article117(1) includes excise and excludes VAT in the domestic taxable value. For2025 the tax inside a VAT-inclusive retail price p is p*e/(1+VAT); an explicit pre-excise statutoryValue gives amount*e/(1-e). The older helper below is retained for other year keys pending separate dated review. Imports are taxed
  on the customs value (not in the basket): not modelled; tobacco is only listed for imports.
-/

/-! Imported-excise guard generated from owners/TM/work/Consumption_import.template.lean by owners/TM/generate_import_excise_guard.py. -/

namespace TmGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Налог на добавленную стоимость", standard := 1500, threshold := -1,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .restaurants | .transport | .medicines | .health | .education | .insurance
      | .rent | .water | .electricity | .gas => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

/-- art. 119 domestic ad valorem rate, bp of the value before excise. -/
def exciseBp (s : Spend) : Int :=
  match s.good with
  | .beer => 3450
  | .wine | .spirits => if s.abvBp ≤ 2000 then 4485 else if s.abvBp ≤ 3000 then 7015 else 8855
  | .petrol | .diesel => 4000
  | _ => 0

/-- Excise inside a retail price: value v, price = v (1 + e) (1 + VAT). -/
def exciseIn (s : Spend) : Int :=
  let e := exciseBp s
  let t := vat.rateOf s.good
  divR .down (pos s.amount * e * BP) ((BP + e) * (BP + t))

def exciseCharges (xs : List Spend) : List Charge :=
  (xs.filter fun s => exciseBp s > 0).map fun s =>
    charge .excise "Акциз" s.amount id (fun _ => exciseIn s) (event := s.good.name) (bearer := .consumer)
      (statute := s!"Налоговый кодекс ст. 119 (производимые товары, {exciseBp s / 100},{exciseBp s % 100} % от стоимости)")

def vatStatute : String := "Налоговый кодекс ст. 103 (15 %), ст. 95 п. 2, ст. 106 п. 1"

/-- Tax Code117(1) includes excise in domestic taxable value and excludes VAT.
Article119 rates are percentages of that value. For explicit statutoryValue,
amount is the producer value before excise and VAT, after any117(12) reserve
deduction; solve E = rate * (amount + E). The ordinary consumer amount includes
both excise and VAT. Official consolidated code: https://mejlis.gov.tm/ -/
def domesticCharges25 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if exciseBp s <= 0 then [] else
    if x.imported then [] else
      let rate := exciseBp s
      let due := if TmGlobal.TmSub.ofText x.sub == TmGlobal.TmSub.«statutoryValue» then
        divR .down (pos s.amount * rate) (BP - rate)
        else divR .down (pos s.amount * rate) (BP + vat.rateOf s.good)
      [charge .excise "Акциз" s.amount id (fun _ => due) (event := s.good.name)
        (bearer := .consumer)
        (statute := "Налоговый кодекс ст.117(1),117(12),119: taxable domestic value includes excise, excludes VAT; explicit pre-excise statutoryValue net of any reserve deduction")]

/-- Imported excise needs the customs base and statutory units; no domestic rate is substituted. -/
def importExciseUnsupported (g : CanonGlobal) : List String :=
  if (consumptionX g).any (fun (s, x) => x.imported &&
      (exciseBp s > 0 || s.good == .cigarettes || s.good == .tobaccoOther)) then
    ["excise on the stated imported goods is not computed; check statutory listing, customs value, units and applicable rules"]
  else []

/-- Art. 95(2): exception flags select central-bank and hydrocarbon categories. -/
def vatBusinessAllowed (co : Company) : Bool :=
  let f := co.flags
  !(f.contains "private") && !(f.contains "tmCentralBank") &&
    (!(f.contains "tmHydrocarbonContractor") || (f.contains "tmNonPetroleumOnly" && !(f.contains "tmPetroleumOnly")))

/-- Mixed/unknown hydrocarbon activity cannot be allocated from aggregate sales. -/
def vatSpecialUnsupported (g : CanonGlobal) : List String :=
  let f := g.company.flags
  if g.entity == .company && !g.company.sales.isEmpty && f.contains "tmHydrocarbonContractor" &&
     (f.contains "tmNonPetroleumOnly" == f.contains "tmPetroleumOnly") then
    ["VAT on mixed or unspecified hydrocarbon activity is not computed; petroleum and non-petroleum supplies require separate facts"]
  else []

def families : List Family :=
  [{ name := "5111 НДС, 5121 акциз", covers := [.vat, .excise],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty && vatBusinessAllowed g.company then
            [vat.businessCharge g.company vatStatute] else [])
       ++ (if g.year == 2025 then domesticCharges25 g else exciseCharges g.consumption) }]

def absent : List Absent := []
def notes : List String := ["TM 5111/5121: Tax Code (mejlis.gov.tm consolidation to 12.04.2025)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["tobacco excise (art. 119) is on imports by customs value: not modelled"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => !x.imported &&
      (s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .petrol || s.good == .diesel)) then
    ["excise taken at the domestic-production rate (imports: customs value with minima, not modelled)"] else [])
  ++ (if !g.consumption.isEmpty then ["VAT in the basket assumes VAT-paying (state-form) sellers; private sellers are not VAT payers (art. 95 (2))"] else [])
  ++ vatSpecialUnsupported g
  ++ importExciseUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11500 } == 1500
#guard vat.embedded { good := .food, amount := 11500 } == 0
-- petrol: value 100, excise 40, VAT 15 % of 140 = 21; retail 161
#guard exciseIn { good := .petrol, amount := 161 } == 40
-- vodka 40 %: value 100, excise 88,55, VAT 28,28; retail 216,83
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exciseIn { good := .spirits, amount := 21683, abvBp := 4000 } == 8854

end TmGlobal.Consumption
