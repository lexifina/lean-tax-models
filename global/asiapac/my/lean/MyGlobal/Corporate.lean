import MyGlobal.Pit
import MyGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import MyGlobal.ChargeIds

/-!
# Malaysia YA 2025: income tax on companies and withholding (1200)

SME rates/conditions: ITA1967 Schedule1 PartI paras2A-2C, official AGC updated text asat2026-01-01, SHA256 a5686ae61b81ce55ef36054149b98ccd1b04f73b937f5e44db8926484795416a (official updated text, not an authentic reprint); read source URL/operative words in XK1/FIXES.md. Earlier2025 rates are also stated in the read official PR8/2025. Other family provisions below retain their earlier source coverage.
* **Sch. 1 Part I para. 2**: 24 %; **para. 2A** (SME: paid-up ≤ RM 2.5 m, gross income ≤ RM 50 m; flag `sme`): 15 % on
  the first RM 150,000, 17 % on the next RM 450,000, 24 % above.
* **s. 109**: interest 15 %, royalties 10 %; **s. 109B**: services 10 % to non-residents; dividends single-tier, not taxed.
-/

namespace MyGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies", chargeId := some MyGlobal.ChargeIds.IncomeTaxOnCompanies,
    sched := Schedule.flat 2400 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "ITA 1967 Sch. 1 Part I para. 2, 2A"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .interest, rateBp := 1500, statute := "ITA s. 109" },
      { kind := .royalty, rateBp := 1000, statute := "ITA s. 109" },
      { kind := .services, rateBp := 1000, statute := "ITA s. 109B" },
      { kind := .dividend, rateBp := 0, statute := "ITA 1967 s. 108: a company paying or crediting a dividend shall not deduct tax from it; Sch. 6 para. 12B: such dividends exempt (reprint as at 1 Nov 2023)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citSme : CorpRegime := { name := "Income tax on companies (SME)", chargeId := some MyGlobal.ChargeIds.IncomeTaxOnCompaniesSme, sched := Schedule.ofList [(0, 1500), (150000, 1700), (600000, 2400)] }

-- provenance: property (well-formedness of the parameter record)
theorem citSme_valid : TaxKernel.Global.CorpRegime.wf citSme = true := by decide

/-!
ITA 1967 Schedule 1 Part I paras. 2A-2C (PR 8/2025, 22 December 2025,
paras. 5.3 and 6.2, official PDF and SHA256 in XK1/sources/manifest.jsonl).
"resident and incorporated ... in Malaysia"; "paid-up ordinary share capital
not exceeding RM2.5 million ... at the beginning of the basis period";
"gross income ... not exceeding RM50 million". From YA 2023: "For the first
RM150,000 ... 15%", "RM150,001 to RM600,000 ... 17%", "Exceeding RM600,000 ... 24%".
Related-company tests: ownership in either direction, or common ownership, of
more than 50%, with a related company capital exceeding RM2.5 million.
From YA 2024: "more than 20% ... owned ... by one or more foreign companies ...
or ... individuals who are not Malaysian citizens" disqualifies.
The existing sme flag certifies all the above conditions. Explicit contrary
facts override it. Numerical qualification additionally requires explicit group
and foreign-ownership eligibility and Malaysian incorporation/residence.
Business trusts and securitisation special-purpose companies are excluded.
These fixed bands continue on both YA 2025 and YA 2026 model keys.
-/
def smeEligible (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let attested := g.company.flags.contains "sme"
  let cap := TaxKernel.K.«paidUpCapital».int co (if attested then 2500000 else -1)
  let gross := TaxKernel.K.«grossBusinessIncome».int co g.company.turnover
  let localEligible := attested || (TaxKernel.K.«resident».bool co && TaxKernel.K.«incorporatedIn».str co == "MY")
  let group := attested || TaxKernel.K.«smeGroupEligible».bool co
  let foreign := attested || TaxKernel.K.«smeForeignOwnershipEligible».bool co
  (attested || cap ≥ 0) && localEligible && group && foreign
    && cap ≥ 0 && cap ≤ 2500000 && gross ≤ 50000000
    && !(co.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false)
    && !(co.getObjValD TaxKernel.K.«taxResident».name == Lean.Json.bool false)
    && (TaxKernel.K.«incorporatedIn».str co == "" || TaxKernel.K.«incorporatedIn».str co == "MY")
    && !TaxKernel.K.«smeGroupExcluded».bool co
    && !(co.getObjValD TaxKernel.K.«smeGroupEligible».name == Lean.Json.bool false)
    && !(co.getObjValD TaxKernel.K.«smeForeignOwnershipEligible».name == Lean.Json.bool false)
    && (TaxKernel.K.«foreignOwnershipBp».int co ≤ 2000)
    && !TaxKernel.K.«businessTrust».bool co && !TaxKernel.K.«securitisationCompany».bool co
    -- ITA 1967 s. 2(9)(b) (AGC Online 2026, SHA-256 a5686ae61b81ce55ef36054149b98ccd1b04f73b937f5e44db8926484795416a):
    -- Sch. 1 para. 2A "shall exclude a business trust and a company which is established for the issuance of asset-backed securities in a securitization transaction approved by the Securities Commission"
    && TaxKernel.K.«entityKind».str g.raw != "businessTrust"
    && TaxKernel.K.«entityKind».str co != "businessTrust"
    && TaxKernel.K.«entityKind».str g.raw != "securitisationCompany"
    && TaxKernel.K.«entityKind».str co != "securitisationCompany"

def citOf (g : CanonGlobal) : CorpRegime := if smeEligible g then citSme else cit

/-- Capital Gains Tax on disposal of unlisted shares of a Malaysian-incorporated company by a company:
ITA 1967 [Act 53] s. 2(1) ("capital asset" para. (b): "movable property situated in Malaysia which is a share of a
company incorporated in Malaysia not listed on the stock exchange"), s. 4(aa), s. 65E(1)-(3), Schedule 1 Part XXI
(official AGC text as at 2026-01-01, SHA-256 a5686ae61b81ce55ef36054149b98ccd1b04f73b937f5e44db8926484795416a;
in force for YA 2025 and YA 2026):
* acquired on or after 1 January 2024 (or unspecified): 10 % on chargeable income (net gain);
* acquired before 1 January 2024: 10 % on net gain, or 2 % of gross disposal price where the company elects
  (`electionMade = "gross2pct"`, s. 65E(3), Sch. 1 Part XXI(a)(ii)).
Conditions: modelled — company entity, unlisted MY shares (`kind = unlistedShares`, not `listed`, not `foreign`),
pre-2024 acquisition year, `electionMade = "gross2pct"`; not modelled — s. 65E(5)-(6) capital loss offset/carry-forward,
s. 15C foreign RPC shares, remitted foreign capital assets under Part XXI(c), P.U.(A) restructuring/IPO exemptions. -/
def cgtUnlistedCharges (g : CanonGlobal) : List Charge :=
  let rawDisps := (TaxKernel.K.«disposals».arr g.raw).toList
  (g.disposals.zipIdx.filterMap fun (d, i) =>
    let r := rawDisps.getD i Lean.Json.null
    let isListed := d.listed || r.getObjValD TaxKernel.K.«listed».name == Lean.Json.bool true
    let isForeign := TaxKernel.K.«foreign».bool r
    if d.kind != .unlistedShares || isListed || isForeign then none
    else
      let pre2024 := d.acquiredYear > 0 && d.acquiredYear < 2024
      let grossElect := pre2024 && TaxKernel.K.«electionMade».str r == "gross2pct"
      if grossElect then
        let gross := pos d.proceeds
        some (charge .cit "Capital gains tax on unlisted shares (2 % gross election)" gross id
          (fun b => divR .down (200 * b) BP)
          (event := s!"disposal {i + 1}") (onDisposal := true)
          (statute := "ITA 1967 s. 4(aa), s. 65E(3), Sch. 1 Part XXI(a)(ii): 2 % of gross disposal price for unlisted MY shares acquired before 1 Jan 2024 where elected (AGC text as at 2026-01-01)"))
      else
        some (charge .cit "Capital gains tax on unlisted shares (10 % net gain)" d.gain pos
          (fun b => divR .down (1000 * b) BP)
          (event := s!"disposal {i + 1}") (onDisposal := true)
          (statute := "ITA 1967 s. 4(aa), s. 65E(1)-(2), Sch. 1 Part XXI(a)(i)/(b): 10 % on chargeable income from disposal of unlisted shares of a MY-incorporated company (AGC text as at 2026-01-01)")))

/-- Real Property Gains Tax on Malaysian real property disposed by a company
(RPGT Act 1976 [Act 169] ss. 2(1), 3(1), 4(1), Sch. 5 Part II & Part III; official HASiL CKHT rates page
`https://www.hasil.gov.my/ckht/kadar-cukai-keuntungan-harta-tanah/` updated 2026-06-23, in force 2025 & 2026;
AGC reprint SHA-256 `61879bbdd175900ea73ecef9112f6ab4cae7c66675bf17f1ee6f993fbefc7974`):
* Part II (company incorporated in Malaysia): 30 % (<=3y), 20 % (4th y), 15 % (5th y), 10 % (6th y+);
* Part III (company not incorporated in Malaysia: `nonResident` or company `foreign`): 30 % (<=5y), 10 % (6th y+).
Schedule 4 para. 2 exemption applies to individuals only (not companies). Foreign real property (`foreign: true`) excluded. -/
def rpgtCompanyCharges (g : CanonGlobal) : List Charge :=
  let rawDisps := (TaxKernel.K.«disposals».arr g.raw).toList
  let coObj := g.raw.getObjValD TaxKernel.K.«company».name
  let isForeignCo := TaxKernel.K.«nonResident».bool g.raw || TaxKernel.K.«nonResident».bool coObj || TaxKernel.K.«foreign».bool coObj
  g.disposals.zipIdx.filterMap fun (d, i) =>
    let r := rawDisps.getD i Lean.Json.null
    if !d.kind.isRealEstate || TaxKernel.K.«foreign».bool r then none
    else
      let rate := if isForeignCo then MyGlobal.Capital.rpgtRatePartIII d.heldMonths else MyGlobal.Capital.rpgtRatePartII d.heldMonths
      let stat := if isForeignCo then
          "RPGT Act 1976 [Act 169] ss. 3(1), 4(1), Sch. 5 Part III (company not incorporated in Malaysia): 30 % (<=5y) / 10 % (6y+), no Sch. 4 exemption (HASiL updated 2026-06-23)"
        else
          "RPGT Act 1976 [Act 169] ss. 3(1), 4(1), Sch. 5 Part II (company incorporated in Malaysia): 30 %/20 %/15 %/10 %, no Sch. 4 exemption (HASiL updated 2026-06-23)"
      some (charge .cit "Real property gains tax (company)" d.gain pos
        (fun b => divR .down (rate * b) BP)
        (event := s!"disposal {i + 1}") (onDisposal := true)
        (statute := stat))

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(citOf g).citCharge g.company citStatute]
       ++ wht.charges g.company
       ++ cgtUnlistedCharges g
       ++ rpgtCompanyCharges g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["SME rates (Sch. 1 paras. 2A-2C): sme attests all eligibility conditions; explicit contrary facts disqualify. Petroleum income tax (38 %) and the global minimum tax not modelled"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .unlistedShares) then
    ["CGT on unlisted shares (ITA 1967 s. 65E, Sch. 1 Part XXI): s. 65E(5)-(6) capital loss offset/10-year carry-forward, s. 15C foreign RPC shares, remitted foreign capital assets (Part XXI(c)) and P.U.(A) restructuring/IPO exemptions not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 240000
#guard (cgtUnlistedCharges { id := "t", entity := .company, household := { id := "t" }, disposals := [{ kind := .unlistedShares, proceeds := 1000000, cost := 400000, acquiredYear := 2024 }] }).map (·.due) == [60000]
#guard (cgtUnlistedCharges { id := "t", entity := .company, household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 1000000, cost := 400000 }] }).map (·.due) == []
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":0},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":1000000,\"cost\":400000,\"acquiredYear\":2020,\"electionMade\":\"gross2pct\"}]}" with | .ok j => (match parseGlobal j with | .ok g => (cgtUnlistedCharges g).map (·.due) == [20000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":0},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":1000000,\"cost\":400000,\"acquiredYear\":2024,\"electionMade\":\"gross2pct\"}]}" with | .ok j => (match parseGlobal j with | .ok g => (cgtUnlistedCharges g).map (·.due) == [60000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":0},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":1000000,\"cost\":400000,\"listed\":true}]}" with | .ok j => (match parseGlobal j with | .ok g => (cgtUnlistedCharges g).isEmpty | .error _ => false) | .error _ => false)
#guard citSme.citTax { profit := 1000000 } == 22500 + 76500 + 96000
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 100
#guard wht.amount { kind := .dividend, amount := 1000 } == 0
-- RPGT Act 1976 Sch. 5 Part II (MY company) & Part III (foreign company): no Sch. 4 exemption
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (rpgtCompanyCharges { id := "t", entity := .company, household := { id := "t" }, disposals := [{ kind := .realEstate, proceeds := 1000000, cost := 600000, heldMonths := 40 }] }).map (·.due) == [80000]
#guard (rpgtCompanyCharges { id := "t", entity := .company, household := { id := "t" }, disposals := [{ kind := .realEstate, proceeds := 1000000, cost := 600000, heldMonths := 72 }] }).map (·.due) == [40000]
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"nonResident\":true,\"company\":{\"profit\":0},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000,\"cost\":600000,\"heldMonths\":40}]}" with | .ok j => (match parseGlobal j with | .ok g => (rpgtCompanyCharges g).map (·.due) == [120000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":0},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000,\"cost\":600000,\"heldMonths\":40,\"foreign\":true}]}" with | .ok j => (match parseGlobal j with | .ok g => (rpgtCompanyCharges g).isEmpty | .error _ => false) | .error _ => false)

end MyGlobal.Corporate
