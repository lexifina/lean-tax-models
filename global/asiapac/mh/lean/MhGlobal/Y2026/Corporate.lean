import MhGlobal.Corporate
import MhGlobal.Y2026.PitLine
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.WellFormed
import MhGlobal.ChargeIds

/-!
# Marshall Islands 2026: gross revenue tax (5113) and non-resident tax, builder B16 (research mh 4, 6, reviewer R9, A)

Net Profit Tax Act 2025 (P.L. 2025-38, OCR of the official scan, y2026/research/src/mh/r9/pl2025-38.ocr.txt): s. 49 (2)
"This Chapter shall apply to tax years commencing on or after October 1, 2026" (tax year: 12 months ending 30 September,
s. 2); s. 48 repeals Income Tax Act 1989 Parts III (gross revenue tax, s. 109) and VI (non-resident tax, ss. 117-118)
from that date. So the 2025 family applies to 30.9.2026 and, by the line's event date (`Family.dated`), from 1.10.2026:
* s. 6 (1): a gross revenue tax "for each quarter" on (a) a person carrying on business solely in the Republic, not a
  registered person for the consumption tax, whose "annual total gross revenue received ... is less than $300,000", and
  (b) a non-resident airline; $80 on the first $10,000 a year and 3 % above (amounts as s. 109). The model's company is
  taken to carry on business solely in the Republic and not to be registered for consumption tax (the line says
  neither; said in the statute); a company with $300,000 or more pays net profit tax (s. 5, 16 %: entry 5, not
  modelled, listed grade C); the s. 6 (6) election for net profit tax is not taken; airlines are not a sector of the model.
* s. 8 (1)-(2): non-resident tax on interest, royalties, natural resource amounts, insurance premiums, management fees
  and fees for professional or other independent services: "(a) for an insurance premium, 5%; (b) for interest, royalty,
  natural resource amount, or a fee for the provision of professional or other independent services, 10%; or (c) for a
  management fee, 16%"; final (s. 8 (5)). Dividends are not in s. 8 (1): no non-resident tax. A payment of kind
  "services" is taken as a professional or independent service fee (10 %): management fees (16 %) and insurance
  premiums (5 %) are not payment kinds of the model (listed).
-/

namespace MhGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global MhGlobal.Corporate

def ev25 : String := "; 2026: Income Tax Act 1989 Parts III and VI apply to 30.9.2026 (Net Profit Tax Act 2025 ss. 48, 49 (2): the Act applies to tax years commencing on or after 1.10.2026); amounts unchanged (research mh 4, 6, reviewer R9, A; builder B16)"

/-- To 30.9.2026: the 2025 family, citing the 2026 evidence. -/
def fam25 : List Family :=
  MhGlobal.Corporate.families.map fun f =>
    { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ ev25 } }

def wht26 : Wht :=
  { name := "Non-resident tax (Net Profit Tax Act 2025 § 8)", rules := [
      { kind := .services, rateBp := 1000, statute := "Net Profit Tax Act 2025 s. 8 (2) (b): 10 % of the gross fee for professional or other independent services, final (s. 8 (5)), withheld (s. 43); management fees 16 % (s. 8 (2) (c)) not a payment kind (research mh 6, A; builder B16)" },
      { kind := .interest, rateBp := 1000, statute := "Net Profit Tax Act 2025 s. 8 (2) (b): 10 % of gross interest, final (s. 8 (5)) (research mh 6, A; builder B16)" },
      { kind := .royalty, rateBp := 1000, statute := "Net Profit Tax Act 2025 s. 8 (2) (b): 10 % of gross royalties, final (s. 8 (5)) (research mh 6, A; builder B16)" },
      { kind := .dividend, rateBp := 0, statute := "Net Profit Tax Act 2025 s. 8 (1): dividends are not among the amounts taxed to non-residents (research mh 6, A; builder B16)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht26_valid : TaxKernel.Global.Wht.wf wht26 = true := by decide

/-- s. 6: the 2025 amounts ($80 on the first $10,000, 3 % above) for annual gross revenue under $300,000. -/
def grtCharge26 (co : Company) : List Charge :=
  if co.turnover < 300000 then
    [charge .salesTax "Gross revenue tax (Net Profit Tax Act 2025 § 6)" (chargeId := some MhGlobal.ChargeIds.GrossRevenueTaxNetProfitTaxAct20256) co.turnover id grt
      (statute := "Net Profit Tax Act 2025 s. 6 (1) (a), (3)-(4): $80 a year on the first $10,000 of gross revenue and 3 % above, for a business carried on solely in the Republic, not registered for consumption tax, with annual gross revenue under $300,000 (the company is taken to meet both conditions: the line gives neither; the s. 6 (6) election for net profit tax not taken) (research mh 4, A; builder B16)")]
  else []

/-- From 1.10.2026 (tax years commencing on or after that date). -/
def fam26 : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit, .salesTax],
    run := fun _ g _ => if g.entity != .company then [] else wht26.charges g.company ++ grtCharge26 g.company }

def families : List Family :=
  [Family.dated "1200 corporate income tax and withholding" [.cit, .salesTax]
    (versions ((fam25.map fun f => ((TaxKernel.Global.CalDay.ymd 2026 1 1), f)) ++ [((TaxKernel.Global.CalDay.ymd 2026 10 1), fam26)]))]

/-- From 1.10.2026: net profit tax not modelled (gross revenue of $300,000 or more); payment kinds not distinguished. -/
def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company || decide (eventDate g < "2026-10-01") then [] else
  (if g.company.paymentsAbroad.any (·.kind == .services) then ["non-resident tax (Net Profit Tax Act 2025 s. 8): service fees taken as professional or independent services (10 %); management fees (16 %) and insurance premiums (5 %) are not payment kinds of the model"] else [])

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/-- A company dated `d` with turnover `t`, paying abroad 1 000 of services and 1 000 of interest. -/
def coD (d : String) (t : Int) : CanonGlobal :=
  gl ("{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"date\":\"" ++ d ++ "\",\"company\":{\"turnover\":" ++ toString t ++
      ",\"profit\":10000,\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":1000},{\"kind\":\"interest\",\"amount\":1000},{\"kind\":\"dividend\",\"amount\":1000}]}}")
def dues (g : CanonGlobal) : List (String × Int) := (families.flatMap fun f => f.run [] g []).map fun c => (c.tax, c.due)

def nr25 : String := "Non-resident tax (Income Tax Act 1989 § 117)"
def nr26 : String := "Non-resident tax (Net Profit Tax Act 2025 § 8)"
-- to 30.9.2026 (ITA): services 10 %, interest and dividends 0; gross revenue tax on $1,000,000: 80 + 3 % of 990,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (coD "2026-07-01" 1000000) == [(nr25, 100), (nr25, 0), (nr25, 0), ("Tax on gross revenues (§ 109)", 29780)]
#guard dues (coD "2026-09-30" 200000) == [(nr25, 100), (nr25, 0), (nr25, 0), ("Tax on gross revenues (§ 109)", 5780)]
-- from 1.10.2026 (NPT Act): interest 10 % too, dividends 0; no gross revenue tax at $1,000,000 (net profit tax, listed)
#guard dues (coD "2026-11-01" 1000000) == [(nr26, 100), (nr26, 100), (nr26, 0)]
#guard (notes26 (coD "2026-11-01" 1000000)).length == 1
#guard notes26 (coD "2026-07-01" 1000000) == []
-- under $300,000: the gross revenue tax, same amounts
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (coD "2026-11-01" 200000) == [(nr26, 100), (nr26, 100), (nr26, 0), ("Gross revenue tax (Net Profit Tax Act 2025 § 6)", 5780)]
#guard dues (coD "2026-11-01" 299999) == [(nr26, 100), (nr26, 100), (nr26, 0), ("Gross revenue tax (Net Profit Tax Act 2025 § 6)", 8779)]
#guard dues (coD "2026-11-01" 300000) == [(nr26, 100), (nr26, 100), (nr26, 0)]
-- the 2025 family on the same payments: services only
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((MhGlobal.Corporate.families.flatMap fun f => f.run [] (coD "2025-11-01" 1000000) []).map (·.due)) == [100, 0, 0, 29780]

/-! PIT guards (PATTERN.md 7): the 2026 line (`pitLine26`) against the 1.x 2025 line (`origLine`). -/
def hhW (w : Nat) (sw : String := "") : Lean.Json :=
  let b : List (String × Lean.Json) := [("id", Lean.Json.str "a"), ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
  Lean.Json.mkObj (b ++ (if sw == "" then [] else [("mhExemption2026", Lean.Json.str sw)]))
-- $8,000 a year ($666.67 a month): exempt in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [jsonIncomeTax (pitLine26 [] (hhW 8000)), jsonIncomeTax (origLine [] (hhW 8000))] == [0, 0]
-- $10,000 ($833.33 a month): January-March 8 % of the whole, from April 8 % of the part above $693.33: 300; 2025: 799
#guard [jsonIncomeTax (pitLine26 [] (hhW 10000)), jsonIncomeTax (origLine [] (hhW 10000))] == [300, 799]
-- $24,000: 1,964 (bands on gross) or 1,715 (bands after the exemption); 2025 (2024 schedule to September): 2,307
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [jsonIncomeTax (pitLine26 [] (hhW 24000)), jsonIncomeTax (pitLine26 [] (hhW 24000 "bandsOnNet")), jsonIncomeTax (origLine [] (hhW 24000))] == [1964, 1715, 2307]
#guard [jsonIncomeTax (pitLine26 [] (hhW 60000)), jsonIncomeTax (origLine [] (hhW 60000))] == [6284, 7647]
-- social security 8 % unchanged
#guard (pitLine26 [] (hhW 24000)).getObjValD TaxKernel.K.«employeeSocial».name == (origLine [] (hhW 24000)).getObjValD TaxKernel.K.«employeeSocial».name

end MhGlobal.Y2026.Corporate
