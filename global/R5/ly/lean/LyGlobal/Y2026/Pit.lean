import LyGlobal.Pit

/-! # Libya 2026: tax on income from work and retained Law 44/1970 charge

(pit; RESEARCH_ERRATA correction row "ly pit, 1"): the Libyan Legal Compendium record of
Law 7/2010 (23.11.2026) lists only Law 2/2017 and Law 1/2025 as amending acts, both on art. 25 (the State's claim does
not lapse): arts. 36 (exemptions 1 800 / 2 400 + 300 per child) and 58 (5 % on the first 12 000, 10 % above) are as in
the 1.x model. (The compendium prints the art. 58 band as "1200"; the 1.x read 12 000 on the 2016 encyclopaedia's page
image: kept.) The Jihad tax (Law 44/1970) was ruled unconstitutional (Supreme Court, challenge 5/64 J., 3.2.2025) and
cancelled from 14.7.2025 by Minister of Finance directive 380/33 (EY alert 5.8.2025; secondary): cancellation instrument unread; the 2025 model charge is carried forward, 2026 unverified.
The employee social security (3.75 %) and Social Solidarity Fund (1 %) contributions were not re-read for 2026 (no
2025-26 act found). -/

namespace LyGlobal.Y2026.Pit
open TaxKernel LyTax

def out26 (c : Canon) : Out :=
  let kids := c.childrenUnder 18
  let a1 := c.adult1
  let t1 := workTax a1.wages (exemption c.married kids)
  let t2 := match c.adult2? with | some a => workTax a.wages (exemption c.married 0) | none => 0
  let intTax := pos c.interest * 5 / 100
  let ss := sumInts (c.adults.map fun a => ssEmployee a.wages + solidarity a.wages)
  Out.make c "LY" "LYD" (t1 + t2 + intTax) (employeeSocial := ss)
    (surtaxes := (LyGlobal.country25.computeWith [] c).surtaxes)
    (detail := [Out.d "workIncomeTax" (t1 + t2), Out.d "interestTax" intTax])
    (unsupported := ["trade, craft and professional income (art. 35 أ-ج) not modelled; rents and dividends not modelled",
      "2026: Law 7/2010 amended only by Law 2/2017 and Law 1/2025 (art. 25) per the Libyan Legal Compendium record (23.11.2026; the gazette not read); arts. 36, 58 as in the Tax Authority's 2016 encyclopaedia",
      "Law 44/1970 charge: carried forward, 2026 unverified. The alleged 2025 cancellation judgment and directive are unread; held judgment lead is a bot-check page. The 2025 model computation is retained.",
      "2026: employee social security 3.75 % (decision 182/1991) and Social Solidarity Fund 1 % (Law 20/1428) not re-read (no 2025-26 act found)",
      "pensions: income-tax treatment not read"])

def k26 : Country :=
  { LyTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "ly pit (RESEARCH_ERRATA correction row): Law 7/2010 arts. 36, 58 unchanged (Libyan Legal Compendium record, 23.11.2026: amended only by Law 2/2017 and Law 1/2025, art. 25); Law 44/1970 charge: carried forward, 2026 unverified; alleged cancellation judgment and directive unread; employee social security and solidarity not re-read; Y2026/Pit.lean"

/- Guards. 24 000 of wages and 1 200 of pension: the income tax and contributions are those of both 2025 lines (1.x and
the 2025 fix); the Law 44/1970 charge retains the 2025 fix computation (372; 744 in the 1.x). -/
def hJ : Canon := { id := "a", adults := [{ age := 40, wages := 24000, pension := 1200 }] }
#guard (k26.computeWith [] hJ).incomeTax == (LyGlobal.country25.computeWith [] hJ).incomeTax
#guard (k26.computeWith [] hJ).incomeTax == (LyTax.country.computeWith [] hJ).incomeTax
#guard (k26.computeWith [] hJ).employeeSocial == (LyTax.country.computeWith [] hJ).employeeSocial
#guard (k26.computeWith [] hJ).surtaxes == [("jihadTax", 372)] ∧ (LyGlobal.country25.computeWith [] hJ).surtaxes == [("jihadTax", 372)]
-- a couple with two children (exemption 2 400 + 600) and interest: income tax equal in both years
def hC : Canon :=
  { id := "b"
    adults := [{ age := 40, wages := 60000 }, { age := 38, wages := 12000 }]
    married := true
    children := [{ age := 5 }, { age := 8 }]
    interest := 2000 }
#guard (k26.computeWith [] hC).incomeTax == (LyTax.country.computeWith [] hC).incomeTax
#guard (k26.computeWith [] hC).surtaxes == (LyGlobal.country25.computeWith [] hC).surtaxes ∧ (LyTax.country.computeWith [] hC).surtaxes == [("jihadTax", 2160)]
#guard k26.year == "2026"

end LyGlobal.Y2026.Pit
