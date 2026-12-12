import PkGlobal.Y2026.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Pakistan: section 4C, Finance Act 2026
FBR Income Tax Ordinance 2001, amended to 30 June 2026, printed pp. 512-514
(PDF p. 533 current table), First Schedule Part I Division IIB:
https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf
"Table substituted by the Finance Act, 2026". Current table:
"Income of a banking company ... exceeding Rs. 150 million": "10% of the income";
"Income of a person ... computed as per Part I of the Fifth Schedule, exceeding
Rs. 150 million, so far as it does not exceed the limit specified in rule 4 of that Part": 10%;
"Income of a person ... deriving income from sale of any kind of fertilizer,
exceeding Rs. 150 million": 10%; other persons "exceeding Rs. 500 million": "8% of the income".
The older multi-band table printed below the footnote separator is superseded.
This module follows the existing Y2026 corporate layer's tax-year-2027 convention.
The old taxable-profit proxy is retained when statutory s4CIncome is not supplied;
the complete section 4C(2) income components then remain an explicit coverage limit.
-/
namespace PkGlobal.Y2026.Super
open TaxKernel TaxKernel.Global

def income (g : CanonGlobal) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«s4CIncome».name with
  | .ok _ => pos (TaxKernel.K.«s4CIncome».int g.raw)
  | .error _ => (PkGlobal.Y2026.cit26 g.company).taxableProfit g.company

/- ITO s. 4C(1), First Schedule Part I Division IIB, Finance Act 2026,
 tax year 2027: other persons "exceeding Rs. 500 million": "8% of the income";
 banking, fertilizer-sale and qualifying Fifth Schedule Part I persons
 "exceeding Rs. 150 million": "10% of the income". Sector eligibility is an input fact.
 FBR consolidation 30.06.2026, PDF p. 533, URL in the header; SHA-256
 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b. -/
def rateFor (specialSector : Bool) (x : Int) : Int :=
  if specialSector then
    if x > 150000000 then 1000 else 0
  else if x > 500000000 then 800 else 0

def rate (co : Company) (x : Int) : Int :=
  rateFor (co.flags.contains "bank" || co.flags.contains "fertilizerIncome"
    || co.flags.contains "fifthSchedulePartIWithinRule4") x

/- Second Schedule Part IV clause (104B), inserted by the Finance Act 2026 (Act XLIII of 2026,
 Gazette of Pakistan Extra., 26 June 2026, p. 587-588; FBR
 https://download1.fbr.gov.pk/Docs/20266291261044366FinanceAct2026.pdf, held copy SHA-256
 d35d9025f56dfed130fd...): "The provisions of section 4C shall not apply to a person if the export
 proceeds realized for the tax year represent more than eighty percent of his total turnover for
 the tax year." Conditions: export proceeds realized in the tax year (input
 company.exportProceedsRealized; absent = clause not applied); total turnover of the tax year
 (company.turnover); share strictly more than 80 %. Modelled for companies only. -/
def exportExempt (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  match co.getObjVal? TaxKernel.K.«exportProceedsRealized».name with
  | .error _ => false
  | .ok _ =>
    let e := TaxKernel.K.«exportProceedsRealized».int co
    let t := TaxKernel.K.«turnover».int co
    t > 0 && e * 10 > t * 8

def family : Family :=
  { name := "1200 section 4C tax (Finance Act 2026)", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let x := if exportExempt g then 0 else income g
      [charge .cit "Super tax (s. 4C), Finance Act 2026" x id
        (fun v => divR .halfUp (rate g.company v * pos v) BP)
        (statute := "ITO 2001 s. 4C(1)-(2); First Schedule Part I Division IIB, current table substituted by Finance Act 2026; ordinary person income > PKR 500 million: 8%; banking/fertilizer/qualifying Fifth Schedule Part I income > PKR 150 million: 10%; FBR consolidation 30 June 2026 pp. 512-514; tax year 2027 in the Y2026 corporate model") ] }

def notes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (match g.raw.getObjVal? TaxKernel.K.«s4CIncome».name with
   | .ok _ => []
   | .error _ => ["Section 4C(2) income is taken as corporate taxable profit when s4CIncome is absent; debt profit, dividends, gains, imputable income and brought-forward-loss/depreciation adjustments are not reconstructed; provide statutory s4CIncome for those cases"])
  ++ ["Section 4C: bank, fertilizerIncome and fifthSchedulePartIWithinRule4 flags must represent the current Division IIB sector conditions; the Fifth Schedule rule 4 limit is an eligibility fact, not calculated; the Y2026 company layer uses tax year 2027, without calendar-year apportionment"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rate {} 500000000 == 0
#guard rate {} 500000001 == 800
#guard rate {} 250000000 == 0
#guard rate { flags := ["bank"] } 150000000 == 0
#guard rate { flags := ["bank"] } 150000001 == 1000
#guard rate { flags := ["fertilizerIncome"] } 200000000 == 1000
end PkGlobal.Y2026.Super
