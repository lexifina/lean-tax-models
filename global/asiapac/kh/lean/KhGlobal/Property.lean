import KhGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Cambodia 2025 and 2026: immovable property and transfer duties (4100, 4400)
Generated from owners/KH/specs/property.json by the existing asiapac/tools/mkfam.py.
Prakas 371 (5 May 2011) art.3: ៨០ (ប៉ែតសិប) ភាគរយ, 80% of total committee land/building value,
then KHR ១០០.០០០.០០០ (100 million) deduction. Current GDT catalogue marks the valuation Prakas valid.
Prakas 576 (19 September 2024) arts.4-5,12: ០,១ ភាគរយ (0.1%) annually, same deduction;
effective ថ្ងៃទី១ ខែមករា ឆ្នាំ២០២៥ (1 January 2025). Fixed continuing rule in both owned years.
Declared ordinary taxable holdings: assessed is the total committee value BEFORE the statutory ratio
and deduction. Market-value fallback is an unverified proxy. Geographic/building valuation, aggregation,
and statutory exemptions are not fully computed; see owners/KH/PROPERTY_LAW.md for conditions.
Official PDFs SHA256: Prakas371 91b433fd68fc95538dc1ddb035fe44d057dfb4d47ca630ee9aff72a51b10d7ba;
Prakas576 239a2e9194464501119190c192d36cc08f681543082c7041384b76148ab574fb.
The transfer-duty rule is unchanged by this property assessment correction.
-/

namespace KhGlobal.Property
open TaxKernel TaxKernel.Global

def prop0 : PropertyTax :=
  { name := "Tax on immovable property (0.1 %)", sched := Schedule.flat 10, ratioNum := 4, ratioDen := 5, exempt := 100000000, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

def fam0 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ => 
      prop0.charges g.assets "Official GDT Prakas371 (5 May 2011) art.3: 80% of total committee land/building value less KHR100million; Prakas576 (19 September 2024) arts.4-5,12: annual0.1%, effective1January2025; continuing fixed rule in2025/2026. Ordinary taxable holdings; assessed is before ratio/deduction. Market fallback, local valuation, property-unit aggregation and exemptions are not fully computed. Official URLs, hashes and Khmer conditions: owners/KH/PROPERTY_LAW.md." (level := .local) }

def duty0 : TransferDuty :=
  { name := "Registration tax (4 %)", sched := Schedule.flat 400, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem duty0_valid : TaxKernel.Global.TransferDuty.wf duty0 = true := by decide

/-- Registration (stamp) tax on a transfer of shares: Prakas 577 MEF.Prk.GDT of 19 Sep 2024 on the collection of
stamp tax, as stated by the General Department of Taxation (official FAQ, read 3 Dec 2026): a transfer of the whole or
part of the shares of a company bears 0.1 % of the transferred share value, and 4 % when the company's total immovable
property divided by its total assets is more than 50 %. Purchases of kind listedShares or unlistedShares; the ratio is
the input khImmovableAssetRatioPct on the purchase (missing: 0.1 %). 2026 only. -/
def shareDuty (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  ((match g.raw.getObjValD TaxKernel.K.«purchases».name with | .arr a => a.toList | _ => [])).zipIdx.filterMap fun (j, i) =>
    let k := TaxKernel.K.«kind».str j
    if !(k == "listedShares" || k == "unlistedShares") then none else
    let price := TaxKernel.K.«price».int j
    if price ≤ 0 then none else
    let ratio := TaxKernel.K.«khImmovableAssetRatioPct».int j
    let bp : Int := if ratio > 50 then 400 else 10
    some (charge .transactions (if bp == 400 then "Registration tax on share transfer (4 %, immovable property over 50 % of assets)" else "Registration tax on share transfer (0.1 %)")
      price id (fun b => divR .down (bp * b) BP) (event := s!"purchase {i + 1}") (level := .central)
      (statute := "Prakas 577 MEF.Prk.GDT (19 Sep 2024) on stamp tax, GDT FAQ: 0.1 % of the share value; 4 % when immovable property exceeds 50 % of total assets"))

def fam1 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ => 
      duty0.charges g.purchases "Law on Taxation 2023 (registration tax)" (level := .central) ++ shareDuty g }

def families : List Family := [fam0, fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prop0.amount { kind := .home, value := 300000000 } == 140000
#guard prop0.amount { kind := .land, value := 1000000000, assessed := 125000000 } == 0
#guard prop0.amount { kind := .land, value := 1000000000, assessed := 125001250 } == 1
#guard duty0.amount { kind := .home, price := 1000000 } == 40000

end KhGlobal.Property
