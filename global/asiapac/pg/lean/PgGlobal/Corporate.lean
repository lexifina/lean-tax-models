import PgGlobal.Pit
import PgGlobal.TreatyCa
import TaxKernel.WellFormed

/-!
# Papua New Guinea 2025: company tax and withholding (1200)

Income Tax Act 1959 (PacLII copy `pg_ita1959116`, not a 2025 consolidation) and the Income Tax (Rates) Act: rates as read by
the registry (B). Resident companies 30 %; ordinary resident-company dividend withholding 15 %, interest 15 %, royalties 10 % (30 % to associates).
-/

namespace PgGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Income Tax Act 1959 / Income Tax (Rates) Act (resident companies)"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 1500, statute := "ITA 1959 s. 189B; Rates Act 1984 s. 10 as replaced by Rates (Amendment) Act 2017 s. 2: dividends (other than unit trust dividends) paid by a resident company, 15 percent" },
      -- ITA 1959 s.186(2); Rates Act 1984 s.10A: "15% of the gross interest income" (resident and non-resident).
      -- Held 2024-10-27 statutory reproduction: asiapac/pg/law/pg_itdwitr_act1984_paclii_wb20241027.rtf,
      -- SHA256 839840c58fb0623ae96c3862bda761e809cfcdc656cf83b58781db0ee77186a4; end-2025 consolidation not verified.
      { kind := .interest, rateBp := 1500, statute := "Income Tax Act 1959 s.186(2); Rates Act 1984 s.10A: 15% of gross interest income for resident and non-resident taxpayers (held statutory reproduction dated 2024-10-27; end-2025 consolidation not verified)" },
      { kind := .royalty, rateBp := 1000, statute := "Div. 11C (non-associates)" },
      { kind := .services, rateBp := 1700, statute := "Income Tax, Dividend (Withholding) Tax and Interest (Withholding) Tax Rates Act 1984 s. 6B (17 % of the gross taxable management fee); ITA 1959 Div. III.14C ss. 196R-196U" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit.citCharge g.company citStatute]
       ++ PgGlobal.TreatyCa.charges wht g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["non-resident company rate (48 %) and resource project rates not modelled"] else []) ++ (PgGlobal.TreatyAu.notes g ++ PgGlobal.TreatyCa.notes g)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 300000
#guard wht.amount { kind := .dividend, amount := 1000 } == 150
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 170

end PgGlobal.Corporate
