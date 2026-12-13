import BwGlobal.InterestDraft
import TaxKernel.Global2.MultiYear

/-!
# BW: support notes for prior-law income tax

Income Tax Act 13/2026 s. 144(a): the repealed Act continues for tax years
prior to the year in which the Act commences. Section 45(7) determines the
company accounting-period law by the tax year ending in that period. Gazette
1 July 2026; official BURS:
https://www.burs.org.bw/index.php/tax/tax-laws-2026?download=954:income-tax-act-amendment-2026
SHA256 8fb24f6a111dd07ad858c3fa36c814695797715a49f368b08051f0266672aede.

The 2025/26 interest and calendar-2026 company law are not fully verified.
These notes report that scope; they do not determine a rate, suppress a charge,
or change the existing calculations. Company special regimes remain unmodelled.
National Botswana.
-/

namespace BwGlobal.SupportWarnings
open TaxKernel TaxKernel.Global

def interest25 (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      m.unsupported args g ++
      (if g.entity != .company && (m.route g).interest != 0 then
        ["2025/26 interest tax and withholding are not fully verified against current law; reported amounts may be inaccurate"]
       else []) }

def company26 (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      m.unsupported args g ++
      (if g.entity == .company then
        ["Calendar-2026 company tax uses prior-year law; its current statutory rate and special company regimes are not fully verified"]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with
    base := interest25 d.base,
    years := d.years.map (fun m => if (toString m.year) == "2026" then company26 m else m) }

end BwGlobal.SupportWarnings
