import DoGlobal.Corporate
import DoGlobal.Y2026.Capital
import TaxKernel.WellFormed

/-! # Dominican Republic 2026: ISR de personas jurídicas and withholding on payments abroad (1200) (builder B4)

Reviewer R3 correction rows do 6, 7 (RESEARCH_ERRATA 2026-11-23) and Ley 30-26 (promulgated 18.6.2026; text
`y2026/research/src/do/r3/l3026.txt`):
* art. 15 replaces CT art. 297: 27 % "A partir del ejercicio fiscal 2026"; Párrafo II: for the fiscal periods 2026,
  2027 and 2028 taxpayers with income (ingresos) of RD$1,000,000,000 or more pay 30 % (read on `turnover`; enacted in
  June, it applies to the whole fiscal year 2026, art. 300: calendar year).
* art. 20 replaces art. 305: payments abroad withheld at the art. 297 rate (27 %), final.
* art. 21 adds art. 305-1: royalties (regalías o derechos) paid abroad 15 % of the gross, final, from the law's entry
  into force (art. 62: 18.6.2026 taken, Gaceta date not read). Read by builder B4 in the research copy of the law
  (R3's row names art. 305 only).
* art. 22 adds art. 305-2: software licences, online advertising and data storage paid abroad 15 %: such services are
  not told apart from other services in the input (listed).
* art. 306 (interest 10 %) and art. 308 (dividends 10 %) are not amended (Párrafo I of art. 297 keeps them apart).
-/

namespace DoGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global AmerCommon DoGlobal

def bigIncome : Int := 1000000000

def regime30 : CorpRegime := { DoGlobal.Corporate.regime with sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem regime30_valid : TaxKernel.Global.CorpRegime.wf regime30 = true := by decide

def regime26 (co : Company) : CorpRegime := if bigIncome ≤ co.turnover then regime30 else DoGlobal.Corporate.regime

def statute26 (co : Company) : String :=
  if bigIncome ≤ co.turnover then "Código Tributario art. 297 Párrafo II as replaced by Ley 30-26 art. 15: 30 % for the fiscal periods 2026-2028 when income is RD$1,000,000,000 or more"
  else "Código Tributario art. 297 as replaced by Ley 30-26 art. 15: 27 % from fiscal 2026 (income below RD$1,000,000,000)"

def royalty3051 : WhtRule :=
  { kind := .royalty, rateBp := 1500, statute := "Código Tributario art. 305-1 (Ley 30-26 art. 21): regalías o derechos paid abroad, 15 % of the gross, pago único y definitivo, from 18.6.2026" }

/-- From Ley 30-26: royalties under art. 305-1; the other rules as in 2025 (arts. 305, 306, 308). -/
def whtAfter : Wht :=
  { DoGlobal.Corporate.wht with rules := royalty3051 :: DoGlobal.Corporate.wht.rules.filter (·.kind != .royalty) }

-- provenance: property (well-formedness of the parameter record)
theorem whtAfter_valid : TaxKernel.Global.Wht.wf whtAfter = true := by decide

def whtEv : String := "2026: Ley 30-26 read (art. 20: art. 305 at the art. 297 rate, 27 %; art. 21: art. 305-1 royalties 15 % from 18.6.2026; arts. 306, 308 not amended)"

def corp26 : Family :=
  { DoGlobal.Corporate.citF with
    run := fun a g p =>
      let w := if DoGlobal.Y2026.Capital.after3026 g then whtAfter else DoGlobal.Corporate.wht
      ((corpFamily DoGlobal.Corporate.citF.name regime26 statute26 w (fun _ => [])).run a g p).map fun ch =>
        if ch.bearer == .withheld then { ch with statute := ch.statute ++ "; " ++ whtEv } else ch }

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  DoGlobal.Corporate.unsupported args g
  ++ when (g.entity == .company && g.company.turnover == 0) "art. 297 Párrafo II (30 % from RD$1,000,000,000 of income, fiscal 2026-2028): turnover not given, 27 % applied"
  ++ when (g.entity == .company && DoGlobal.Y2026.Capital.after3026 g && g.company.paymentsAbroad.any (·.kind == .services)) "art. 305-2 (Ley 30-26 art. 22): software licences, online advertising and data storage paid abroad 15 %: not told apart from other services (27 %, art. 305)"

def co (turnover : Int) (date : String) : CanonGlobal :=
  { id := "c", year := 2026, entity := .company, household := { id := "c", year := 2026 },
    company := { turnover := turnover, profit := 1000000, paymentsAbroad := [{ kind := .royalty, amount := 1000000 }, { kind := .interest, amount := 1000000 }] },
    raw := Lean.Json.mkObj [("date", Lean.Json.str date)] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard corp26.name == DoGlobal.Corporate.citF.name
-- CIT on 1,000,000: 27 % below RD$1,000,000,000 of income, 30 % from it (2025: 27 % whatever the income)
#guard (regime26 { turnover := 999999999, profit := 1000000 }).citTax { profit := 1000000 } == 270000
#guard (regime26 { turnover := 1000000000, profit := 1000000 }).citTax { profit := 1000000 } == 300000
#guard DoGlobal.Corporate.regime.citTax { turnover := 1000000000, profit := 1000000 } == 270000
-- royalty 1,000,000 paid abroad: 270,000 before 18.6.2026 (as 2025), 150,000 from it; interest 10 % throughout
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corp26.run [] (co 1000000000 "2026-06-17") []).map (·.due)) == [300000, 270000, 100000]
#guard ((corp26.run [] (co 1000000000 "2026-06-18") []).map (·.due)) == [300000, 150000, 100000]
#guard ((corp26.run [] (co 5000000 "2026-07-01") []).map (·.due)) == [270000, 150000, 100000]
#guard ((DoGlobal.Corporate.citF.run [] (co 1000000000 "2025-07-01") []).map (·.due)) == [270000, 270000, 100000]
#guard whtAfter.amount { kind := .services, amount := 1000000 } == 270000
#guard whtAfter.amount { kind := .dividend, amount := 1000000 } == 100000

end DoGlobal.Y2026.Corporate
