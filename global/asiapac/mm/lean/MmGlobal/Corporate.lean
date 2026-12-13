import MmGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Myanmar 2025-26: income tax on companies (1200)

Union Taxation Laws 2025 and 2026, ss.23(a),23(c),24(a): ordinary companies 22%,
YSX-listed public companies 17%, Myanmar oil/gas exploration and production 25%.
Official original-language sources, dates, hashes and conditions: owners/MM/CORPORATE_RATE_REVIEW.md.
`company.mmIncomeTaxClass` certifies the ordinary business class and eligible net-profit base;
`ysxPublicOrdinary` excludes s.24(a) and other special regimes. Missing/unknown classifications
retain the existing ordinary default; unidentified special taxpayers remain an audit limitation.
Withholding on non-residents: `wht` below (builder 6, 22.11.2026, B).
-/

namespace MmGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 2200 } -- both years: “၂၂ ရာခိုင်နှုန်းဖြင့်” (s.23(a))

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Union Taxation Law 2025 s.23(a); total net profit, no Income Tax Law s.6 relief"

/-- One certified class; generic listed/petroleum flags do not establish these statutory conditions. -/
def incomeTaxClass (g : CanonGlobal) : String :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok co => TaxKernel.K.«mmIncomeTaxClass».str co
  | .error _ => ""

/-- UTL 2025/2026 s. 23 (c) (Yangon Stock Exchange listed public companies) and s. 24 (a) (oil and gas exploration and production), basis points. -/
def citYsxBp : Int := 1700
def citOilGasBp : Int := 2500

def citChargeFor (g : CanonGlobal) : Charge :=
  match incomeTaxClass g with
  | "ysxPublicOrdinary" =>
    ({ cit with sched := Schedule.flat citYsxBp } : CorpRegime).citCharge g.company
      -- both years: “၁၇ ရာခိုင်နှုန်းဖြင့်” (s.23(c)); YSX public-company condition required
      "Union Taxation Law 2025 s.23(c); Yangon Stock Exchange listed public company, ordinary net profit, no s.6 relief"
  | "oilGasExplorationProduction" =>
    ({ cit with sched := Schedule.flat citOilGasBp } : CorpRegime).citCharge g.company
      -- both years: “၂၅ ရာခိုင်နှုန်းဖြင့်” (s.24(a)); Myanmar exploration/production condition required
      "Union Taxation Law 2025 s.24(a); Myanmar oil and gas exploration and production net profit, no s.6 relief"
  | _ => cit.citCharge g.company citStatute

/-! ## Withholding on payments to non-residents (OECD 1200/1100; 2025 fix, builder 6, research K mm 3, grade B)
IRD pamphlet "Withholding Tax - WHT" (ird.gov.mm, dated 20.6.2024; `asiapac/mm/law/mm_ird_wht_pamphlet_20240620.pdf`; the
same file in the Internet Archive 19.5.2025, 19.12.2025, 9.1.2026 and served on 22.11.2026), rate table items (က)-(ဃ),
column non-resident foreigners: interest 15 %; royalties (licences, trademarks, patents) 15 %; procurement of works and
services under contract, by state bodies (ဂ) or private / JV companies (ဃ), 2.5 %; final for non-residents unless they
file. Income Tax Law s. 15 and MOPF Notification 47/2017 as amended (the notification, in legacy-font Burmese, not read:
grade B). Model: every `paymentsAbroad` of a company is a payment to a non-resident; the table has no dividend rate
(such payments are listed grade C by the kernel); double tax agreement rates not applied. -/
def whtSt : String :=
  "Income Tax Law s. 15; MOPF Notification 47/2017 as amended, per IRD pamphlet 'Withholding Tax - WHT' (20.6.2024), items (က)-(ဃ), non-resident column"
def wht : Wht :=
  { name := "Withholding on non-residents",
    rules := [{ kind := .interest, rateBp := 1500, statute := whtSt ++ ": interest 15 %" },
              { kind := .royalty, rateBp := 1500, statute := whtSt ++ ": royalties 15 %" },
              { kind := .services, rateBp := 250, statute := whtSt ++ ": works and services under contract 2.5 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [citChargeFor g] },
   wht.family]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.company.paymentsAbroad.isEmpty then
    ["withholding on non-residents: rates of the IRD pamphlet (20.6.2024), the notification not read (B); interest paid to a payee registered and filing in Myanmar and double tax agreement rates not modelled"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 220000
-- withholding on non-residents: 15 % interest and royalties, 2.5 % services, no dividend rate
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 25000
#guard (wht.ruleFor { kind := .dividend, amount := 1000000 }).isNone
def whtT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { paymentsAbroad := [{ kind := .interest, amount := 2000000 }, { kind := .services, amount := 4000000, toCompany := false }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wht.family.run [] whtT0 []).map (·.due) == [300000, 100000]
#guard (wht.family.run [] { whtT0 with entity := .household } []).isEmpty

end MmGlobal.Corporate
