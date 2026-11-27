import DmGlobal.Pit
import TaxKernel.Global2.WhtState

/-!
# Dominica 2025: income tax on companies (1200)

Source: Inland Revenue Division page "Current income tax rates" (copy
): "Effective 1st January 2016, tax on the
Chargeable Income of a company, on every dollar thereof at 25%". The Act held (Chap. 67:01, a 2008 scan) predates the
change: (official guide). Withholding on payments to non-residents not read.

**Revision of 2026-11-21, withholding on payments abroad:** Income Tax Act Chap. 67:01 s. 57: every person paying a non-resident deducts tax as the Third Schedule says; para 1 lists (a) dividends, (b) interest, (e) royalties (licence and branding fees, Act 6 of 2018), (f) management charges, (g) commissions or fees, (j) professional services (Act 6 of 2018); para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final liability. (consolidation scan and the amending Acts read; Acts of 2020-2023 checked: no change).
-/

namespace DmGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon DmGlobal

def regime : CorpRegime :=
  { name := "Income tax (companies)", sched := Schedule.flat 2500 }

def citStatute : String := "Income Tax Act Chap. 67:01 (as amended); IRD 'Current income tax rates': 'Effective 1st January 2016 ... company ... at 25%'"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }, { kind := .interest, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }, { kind := .royalty, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }, { kind := .services, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }] }

-- S.R.O. 6/2008, Schedule Article 11(1)-(5): ordinary dividends to another
-- Member State; "The rate of tax on the gross dividends shall be zero per cent."
-- 2025/2026: official CARICOM depositary register: "Entry into Force: 30/11/1994";
-- "Date of Ratification: Dominica (June 19, 1996)"; "Saint Lucia (May 22, 1995)".
-- https://caricom.org/treaties/double-taxation-agreement/ (read 2026-11-27)
-- SHA-256: da053dad4e6fc2b7d41abdd41866b34dc01a6cce4eaea03d2ae09672ad27571f
-- LC relief applies ordinarily; treaty=false explicitly excludes applicability.
-- The DM Order's deemed date is not used as the LC ratification date.
-- Preference-share distributions use the Article 11(5)/12(2) cap when marked.
def treatyWht : StateWht :=
  { name := wht.name, round := wht.round,
    rules := ((wht.rules.filter (fun r => r.kind == .dividend)).map fun r =>
                ({ rule := r, tests := [.inStates ["LC"], .treaty false], ifUnknown := .general } : StateRule))
             ++ [{ rule := { kind := .dividend, rateBp := 0,
                             statute := "S.R.O. 6/2008, Schedule CARICOM Agreement Article 11(1)-(5): ordinary dividends to a resident of another Member State; The rate of tax on the gross dividends shall be zero per cent.; CARICOM depositary ratification register: Dominica June 19, 1996; Saint Lucia May 22, 1995; applies in 2025/2026 (Articles 1, 27-28)" },
                   tests := [.inStates ["LC"]], ifUnknown := .general }]
             ++ wht.rules.map StateRule.plain }

-- S.R.O. 6/2008 Article 11(5): "The rate of tax on gross dividends from
-- preference shares shall not exceed the rate specified in Article 12."
-- Article 12(2): "The rate of tax shall not exceed fifteen per cent of the
-- gross amount of the interest." Applied in both 2025 and 2026.
-- Official PDF: http://www.dominica.gov.dm/laws/2008/sro6-2008.pdf
-- SHA-256: 7ec742d8c6c072bdc06998027dc42cadb74bf41e31873f7ba9d656643b58e40d
def preferenceShareAt (g : CanonGlobal) (i : Nat) : Bool :=
  let co := (g.raw.getObjVal? "company").toOption.getD Lean.Json.null
  let ps := (co.getObjValAs? (Array Lean.Json) "paymentsAbroad").toOption.getD #[]
  let p := (ps[i]?).getD Lean.Json.null
  (p.getObjValAs? Bool "preferenceShare").toOption.getD false

def treatyCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    let x := paymentXOf g i
    let ch := treatyWht.chargeOf p x i
    let zeroRate := match (whtPick p x treatyWht.rules).1 with
      | .rule r _ => r.rateBp == 0
      | _ => false
    if p.kind == .dividend && preferenceShareAt g i && zeroRate then
      let general := wht.chargeOf p i
      { general with statute := general.statute ++ "; CARICOM Article 11(5) and Article 12(2): preference-share dividends, cap fifteen per cent, 2025/2026" }
    else ch

def citF : Family :=
  let ordinary := corpFamily "1200 Income tax (companies)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])
  { ordinary with run := fun args g persons =>
      (ordinary.run args g persons).filter (fun ch => ch.bearer != .withheld)
      ++ (if g.entity == .company then treatyCharges g else []) }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ treatyWht.notes g
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "other treaty rates, unidentified security classes, and the 2015 villa exemption not modelled; ordinary equity dividends and explicitly marked preference shares to LC are covered unless treaty applicability is expressly excluded"

#guard regime.citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 150000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000

end DmGlobal.Corporate
