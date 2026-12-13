import DmGlobal.Pit
import TaxKernel.Global2.WhtState
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Dominica 2025: income tax on companies (1200)

Source: Inland Revenue Division page "Current income tax rates" (1.x builder's copy
`world/B13-caribbean/dm/law/customer-service_current-income-tax-rates.txt`): "Effective 1st January 2016, tax on the
Chargeable Income of a company, on every dollar thereof at 25%". The Act held (Chap. 67:01, a 2008 scan) predates the
change: grade B (official guide). Withholding on payments to non-residents not read.

**Pass 7 (2026-11-21), withholding on payments abroad:** Income Tax Act Chap. 67:01 s. 57: every person paying a non-resident deducts tax as the Third Schedule says; para 1 lists (a) dividends, (b) interest, (e) royalties (licence and branding fees, Act 6 of 2018), (f) management charges, (g) commissions or fees, (j) professional services (Act 6 of 2018); para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final liability. Grade A (consolidation scan and the amending Acts read; Acts of 2020-2023 checked: no change).
-/

namespace DmGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon DmGlobal

def regime : CorpRegime :=
  { name := "Income tax (companies)", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Income Tax Act Chap. 67:01 (as amended); IRD 'Current income tax rates': 'Effective 1st January 2016 ... company ... at 25%'"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }, { kind := .interest, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }, { kind := .royalty, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }, { kind := .services, rateBp := 1500, statute := "ITA Chap. 67:01 s. 57 and Third Sched. para 1 (Act 6 of 2018 s. 17) and para 3 as substituted by Act 15 of 2007 s. 5: 15 % of every dollar, final" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

-- Continuing effect in 2025/2026: 1977 UK-Switzerland convention,
-- as amended by the 2017 protocol, Article 28(6), current HMRC English text:
-- "This Convention shall not affect any Agreement in force extending the
-- 1954 Convention in accordance with Article XXI thereof."
-- https://www.gov.uk/government/publications/switzerland-tax-treaties/1977-uk-switzerland-double-taxation-convention-as-amended-by-the-2017-protocol-in-force
-- HTML SHA-256: 6f4a0aaa8675a44c8a6767be4ba174f001660d6edd23af8c0c37b75d3fbbc648
def chContinuedEffect : String :=
  "1977 UK-Switzerland Convention (as amended 2017), Article 28(6): This Convention shall not affect any Agreement in force extending the 1954 Convention in accordance with Article XXI thereof. Continuing effect of the 1963 Dominica extension, 2025/2026"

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
                ({ rule := r, tests := [.inStates [TaxKernel.Global.Iso3166.LC], .treaty false], ifUnknown := .general } : StateRule))
             ++ [{ rule := { kind := .dividend, rateBp := 0,
                             statute := "S.R.O. 6/2008, Schedule CARICOM Agreement Article 11(1)-(5): ordinary dividends to a resident of another Member State; The rate of tax on the gross dividends shall be zero per cent.; CARICOM depositary ratification register: Dominica June 19, 1996; Saint Lucia May 22, 1995; applies in 2025/2026 (Articles 1, 27-28)" },
                   tests := [.inStates [TaxKernel.Global.Iso3166.LC]], ifUnknown := .general }]
             ++ ((wht.rules.filter (fun r => r.kind == .royalty || r.kind == .services)).map fun r =>
                   ({ rule := r, tests := [.inStates [TaxKernel.Global.Iso3166.CH], .treaty false], ifUnknown := .general } : StateRule))
             -- 2025/2026, SR 0.672.936.711, Art. VII(1): "Les droits de licence ...
             -- sont exonérés de l'impôt dans l'autre territoire"; 0 bp, subject to (2),(4),(6).
             -- Art. III(2): "Les bénéfices industriels ou commerciaux d'une entreprise suisse
             -- ne sont pas soumis à l'impôt ... à moins ... un établissement stable"; 0 bp.
             -- Notes 20/26 August 1963, Annex II(1), III(b),(c): Article VI deleted
             -- outside Barbados, interest removed from Article VII; ordinary rates remain.
             -- Official consolidated text, version 2021-01-01, standing for both years:
             -- https://www.fedlex.admin.ch/eli/cc/1955/319_329_337/20210101/fr
             -- HTML SHA-256: 97e2cb5b3cfbe23f9ad88b99ef5eca1654e345cedaaf17636cc79edb379da409
             ++ [{ rule := { kind := .royalty, rateBp := 0,
                             statute := chContinuedEffect ++ "; " ++ "SR 0.672.936.711 Art. VII(1),(2),(4),(6), notes 20/26 August 1963 Annex II(1), III(c): Les droits de licence ... sont exonérés de l'impôt dans l'autre territoire; ordinary licensed rights, beneficial owner, excluding natural-resource payments, excess consideration and income attributable to a payer-state permanent establishment; 2025/2026" },
                   tests := [.inStates [TaxKernel.Global.Iso3166.CH]], ifUnknown := .general },
                 { rule := { kind := .services, rateBp := 0,
                             statute := chContinuedEffect ++ "; " ++ "SR 0.672.936.711 Art. III(2), II(1)(l), notes 20/26 August 1963 Annex II(1): Les bénéfices industriels ou commerciaux d'une entreprise suisse ne sont pas soumis à l'impôt ... à moins ... un établissement stable; ordinary enterprise services, excluding income attributable to a payer-state permanent establishment; 2025/2026" },
                   tests := [.inStates [TaxKernel.Global.Iso3166.CH]], ifUnknown := .general }]
             ++ ((wht.rules.filter (fun r => r.kind == .dividend || r.kind == .interest)).map fun r =>
                   ({ rule := { r with statute := chContinuedEffect ++ "; " ++ r.statute ++ "; SR 0.672.936.711 notes 20/26 August 1963 Annex III(b): aux territoires autres que les Barbados, l'art. VI est supprime; III(c): la mention des interets dans l'art. VII ... est supprimee; ordinary Dominica withholding remains, 2025/2026" },
                      tests := [.inStates [TaxKernel.Global.Iso3166.CH]], ifUnknown := .general } : StateRule))
             ++ wht.rules.map StateRule.plain }

-- S.R.O. 6/2008 Article 11(5): "The rate of tax on gross dividends from
-- preference shares shall not exceed the rate specified in Article 12."
-- Article 12(2): "The rate of tax shall not exceed fifteen per cent of the
-- gross amount of the interest." Applied in both 2025 and 2026.
-- Official PDF: http://www.dominica.gov.dm/laws/2008/sro6-2008.pdf
-- SHA-256: 7ec742d8c6c072bdc06998027dc42cadb74bf41e31873f7ba9d656643b58e40d
def preferenceShareAt (g : CanonGlobal) (i : Nat) : Bool :=
  let co := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let ps := (co.getObjValAs? (Array Lean.Json) "paymentsAbroad").toOption.getD #[]
  let p := (ps[i]?).getD Lean.Json.null
  (p.getObjValAs? Bool "preferenceShare").toOption.getD false

-- Payment-level exceptions to Articles III(2) and VII(1),(2),(4),(6).
-- A marked payer-state establishment attribution retains ordinary withholding.
-- Licence payments default to ordinary rights and the payee as beneficial owner;
-- naturalResourceRoyalty, beneficialOwner=false and royaltyExcessAmount state exceptions.
-- Company services are enterprise income; an individual enterprise may mark businessIncome.
def paymentRawAt (g : CanonGlobal) (i : Nat) : Lean.Json :=
  let co := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let ps := (co.getObjValAs? (Array Lean.Json) "paymentsAbroad").toOption.getD #[]
  (ps[i]?).getD Lean.Json.null

def chTaxablePayment (g : CanonGlobal) (i : Nat) (p : Payment) : Int :=
  let raw := paymentRawAt g i
  let attributedPE := (raw.getObjValAs? Bool "attributableToPermanentEstablishment").toOption.getD false
  let resource := (raw.getObjValAs? Bool "naturalResourceRoyalty").toOption.getD false
  let beneficiary := (raw.getObjValAs? Bool "beneficialOwner").toOption.getD true
  let enterprise := (raw.getObjValAs? Bool "businessIncome").toOption.getD p.toCompany
  if attributedPE || (p.kind == .royalty && (resource || !beneficiary)) ||
       (p.kind == .services && !enterprise) then pos p.amount
  else if p.kind == .royalty then
    min (pos p.amount) (pos ((raw.getObjValAs? Int "royaltyExcessAmount").toOption.getD 0))
  else 0

def treatyCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    let x := paymentXOf g i
    let ch := treatyWht.chargeOf p x i
    let zeroRate := match (whtPick p x treatyWht.rules).1 with
      | .rule r _ => r.rateBp == 0
      | _ => false
    if x.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CH) && zeroRate then
      let taxable := chTaxablePayment g i p
      if taxable > 0 then
        let general := wht.chargeOf { p with amount := taxable } i
        { general with statute := ch.statute ++ "; statutory exception: ordinary withholding on the attributed, excluded or excess amount; " ++ general.statute }
      else ch
    else if p.kind == .dividend && preferenceShareAt g i && zeroRate then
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
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "other treaty rates, unidentified security classes, and the 2015 villa exemption not modelled; LC dividends and CH ordinary licensed rights or enterprise services are covered unless treaty applicability is expressly excluded; CH royalty ownership, natural-resource rights, excess consideration and payer-state establishment attribution require payment facts; individual personal-services exemptions are not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 150000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000

end DmGlobal.Corporate
