import MyGlobal.Pit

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
  { name := "Income tax on companies",
    sched := Schedule.flat 2400 }

def citStatute : String := "ITA 1967 Sch. 1 Part I para. 2, 2A"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .interest, rateBp := 1500, statute := "ITA s. 109" },
      { kind := .royalty, rateBp := 1000, statute := "ITA s. 109" },
      { kind := .services, rateBp := 1000, statute := "ITA s. 109B" },
      { kind := .dividend, rateBp := 0, statute := "ITA 1967 s. 108: a company paying or crediting a dividend shall not deduct tax from it; Sch. 6 para. 12B: such dividends exempt (reprint as at 1 Nov 2023)" }] }

def citSme : CorpRegime := { name := "Income tax on companies (SME)", sched := Schedule.ofList [(0, 1500), (150000, 1700), (600000, 2400)] }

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
  let co := g.raw.getObjValD "company"
  let attested := g.company.flags.contains "sme"
  let cap := intField co "paidUpCapital" (if attested then 2500000 else -1)
  let gross := intField co "grossBusinessIncome" g.company.turnover
  let localEligible := attested || (boolField co "resident" && strField co "incorporatedIn" == "MY")
  let group := attested || boolField co "smeGroupEligible"
  let foreign := attested || boolField co "smeForeignOwnershipEligible"
  (attested || cap ≥ 0) && localEligible && group && foreign
    && cap ≥ 0 && cap ≤ 2500000 && gross ≤ 50000000
    && !(co.getObjValD "resident" == Lean.Json.bool false)
    && !(co.getObjValD "taxResident" == Lean.Json.bool false)
    && (strField co "incorporatedIn" == "" || strField co "incorporatedIn" == "MY")
    && !boolField co "smeGroupExcluded"
    && !(co.getObjValD "smeGroupEligible" == Lean.Json.bool false)
    && !(co.getObjValD "smeForeignOwnershipEligible" == Lean.Json.bool false)
    && (intField co "foreignOwnershipBp" ≤ 2000)
    && !boolField co "businessTrust" && !boolField co "securitisationCompany"
    -- ITA 1967 s. 2(9)(b) (AGC Online 2026, SHA-256 a5686ae61b81ce55ef36054149b98ccd1b04f73b937f5e44db8926484795416a):
    -- Sch. 1 para. 2A "shall exclude a business trust and a company which is established for the issuance of asset-backed securities in a securitization transaction approved by the Securities Commission"
    && strField g.raw "entityKind" != "businessTrust"
    && strField co "entityKind" != "businessTrust"
    && strField g.raw "entityKind" != "securitisationCompany"
    && strField co "entityKind" != "securitisationCompany"

def citOf (g : CanonGlobal) : CorpRegime := if smeEligible g then citSme else cit

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(citOf g).citCharge g.company citStatute]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["SME rates (Sch. 1 paras. 2A-2C): sme attests all eligibility conditions; explicit contrary facts disqualify. Petroleum income tax (38 %) and the global minimum tax not modelled"] else [])

#guard cit.citTax { profit := 1000000 } == 240000
#guard citSme.citTax { profit := 1000000 } == 22500 + 76500 + 96000
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 100
#guard wht.amount { kind := .dividend, amount := 1000 } == 0

end MyGlobal.Corporate
