import PwGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Palau 2025: business profits tax (1200) and non-resident tax (withholding)

Source: RPPL 11-11 (Senate Bill 11-15, SD1; tax reform, commencement date 1 January 2023), text copied by the 1.x PW
builder (`world/B14-pacific/pw/law/RPPL-11-11.txt`, sha256 in `pw/law/SOURCES.tsv`).
* **§ 1421**: every PGST-registered person "must pay business profits tax on the net income ... at the same rate as the
  highest rate of tax on wages and salary established in Section 1101"; **§ 1101**: 6 % to $8,000, 10 % to $40,000,
  "twelve percent (12%) upon the amount over the first forty thousand dollars": 12 %.
* **§ 1422**: non-resident tax on "the gross amount of interest, a royalty, technical fee, or insurance premium derived
  from sources in the Republic": (b) (1) insurance premium 5 %, (2) any other amount 10 %; withheld by the payer (§ 1465).
  Dividends are not in § 1422: explicit 0 % rule (cited).
* **§§ 1298–1299**: an ordinary "non-PGST-registered person engaging in any business with an annual gross
  income exceeding fifty thousand dollars ($50,000)" pays "four percent (4%)" of revenue after the applicable
  deductions. The registered status and statutory revenue bases are supplied as facts. See the PW owner's FIXES.md.
-/

namespace PwGlobal.Corporate
open TaxKernel TaxKernel.Global Lean

def cit : CorpRegime :=
  { name := "Business profits tax",
    sched := Schedule.flat 1200 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "RPPL 11-11 § 1421 (rate of § 1101 top band, 12 %)"

def companyFact (g : CanonGlobal) (key : String) : Except String Json := do
  (← g.raw.getObjVal? TaxKernel.K.«company».name).getObjVal? key

def pgstRegistered (g : CanonGlobal) : Option Bool :=
  match companyFact g "pwPgstRegistered" with
  | .ok (.bool registered) => some registered
  | _ => none

def grtAnnualGross (g : CanonGlobal) : Option Int := do
  let annualGross ← ((companyFact g "pwGrtAnnualGrossRevenue").bind Json.getInt?).toOption
  if annualGross < 0 then none else some annualGross

def grtBase (g : CanonGlobal) : Option (Int × Int) := do
  let annualGross ← grtAnnualGross g
  if annualGross ≤ 50000 then some (annualGross, 0)
  else do
    let taxable ← ((companyFact g "pwGrtTaxableRevenue").bind Json.getInt?).toOption
    if 0 ≤ taxable && taxable ≤ annualGross then some (annualGross, taxable) else none

def bptCharge (g : CanonGlobal) : Charge :=
  let company := g.company
  let foreignDividends :=
    match companyFact g "foreignDividendsReceived" with
    | .ok value => value.getInt?.toOption.getD company.dividendsReceived
    | .error _ => 0
  let residentDistributions := if foreignDividends < 0 then 0 else pos (company.dividendsReceived - foreignDividends)
  if residentDistributions == 0 then cit.citCharge company citStatute
  else cit.citCharge { company with exemptIncome := company.exemptIncome + residentDistributions }
    (citStatute ++ "; 40 PNC §§ 1432(c)(1), 1433(a)(1) (resident-entity distribution excluded)")

def profitTaxes (g : CanonGlobal) : List Charge :=
  if pgstRegistered g == some false then
    match grtBase g with
    | some (annualGross, taxable) =>
      [charge .cit "Gross revenue tax" annualGross (fun _ => taxable)
        (fun base => divR .down (400 * base) BP) (statute := "40 PNC §§ 1298–1299")]
    | none => []
  else [bptCharge g]

def businessLicenseTaxes (g : CanonGlobal) : List Charge :=
  if g.entity != .company || pgstRegistered g != some false then []
  else match grtAnnualGross g with
    | some annualGross =>
      if annualGross ≤ 50000 then
        [flatCharge .useOfGoods "Additional business license fee" 100
          (statute := "40 PNC § 1506(a)") (base := annualGross)]
      else []
    | none => []

def wht : Wht :=
  { name := "Non-resident tax (RPPL 11-11 § 1422)", rules := [
      { kind := .interest, rateBp := 1000, statute := "RPPL 11-11 § 1422 (a), (b) (2) (10 %)" },
      { kind := .royalty, rateBp := 1000, statute := "RPPL 11-11 § 1422 (a), (b) (2) (10 %)" },
      { kind := .services, rateBp := 1000, statute := "RPPL 11-11 §§ 1412(25), 1422 (a), (b)(2): technical fees 10 %" },
      { kind := .dividend, rateBp := 0, statute := "RPPL 11-11 § 1422 (a): interest, royalties, technical fees and insurance premiums only" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def technicalFee (g : CanonGlobal) (index : Nat) : Bool :=
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null
  let payment := (TaxKernel.K.«paymentsAbroad».arr company)[index]?.getD Json.null
  ["management", "administrative", "technical", "professional", "consulting"].contains
    (TaxKernel.K.«serviceCategory».str payment)

def whtCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
    if payment.kind == .services && !technicalFee g index then none
    else some (wht.chargeOf payment index)

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       profitTaxes g ++ whtCharges g },
   { name := "5200 additional business license fee", covers := [.useOfGoods],
     run := fun _ g _ => businessLicenseTaxes g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
    (if pgstRegistered g == some false && (grtBase g).isNone then
      ["Gross revenue tax (§§ 1298–1299): supply the annual gross revenue and, above the threshold, the taxable revenue after statutory deductions"]
    else []) ++
    (if pgstRegistered g == some false && (grtAnnualGross g).isNone then
      ["Additional business license fee (§ 1506(a)): supply the annual gross revenue"]
    else []) ++
    (if g.company.paymentsAbroad.zipIdx.any (fun (payment, index) => payment.kind == .services && !technicalFee g index) then
      ["Non-resident technical fees (§§ 1412(25), 1422): serviceCategory missing or not classified as a technical fee; no charge computed"]
    else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 120000
#guard wht.amount { kind := .interest, amount := 1000 } == 100

-- provenance: statute (40 PNC § 1298: «every non-PGST-registered person engaging in any business with an annual gross income exceeding fifty thousand dollars ($50,000) shall ... pay a tax of four percent (4%) of the gross revenues»; taxable revenue 45,678 x 4 % = 1,827.12 -> 1,827 at gross 50,001; at gross 50,000 (not exceeding) the tax is 0)
#guard (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"pwPgstRegistered\": false, \"pwGrtAnnualGrossRevenue\": 50001, \"pwGrtTaxableRevenue\": 45678}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (profitTaxes g).map (·.due) | .error _ => []) | .error _ => []) == [1827]
#guard (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"pwPgstRegistered\": false, \"pwGrtAnnualGrossRevenue\": 50000, \"pwGrtTaxableRevenue\": 45678}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (profitTaxes g).map (·.due) | .error _ => []) | .error _ => []) == [0]
-- provenance: statute (40 PNC § 1506: non-PGST-registered person «with annual gross income of fifty thousand dollars ($50,000) or less must pay an additional business license fee of one hundred dollars ($100)»: gross 50,000 -> 100; gross 50,001 -> none)
#guard (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"pwPgstRegistered\": false, \"pwGrtAnnualGrossRevenue\": 50000}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (businessLicenseTaxes g).map (·.due) | .error _ => []) | .error _ => []) == [100]
#guard (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"pwPgstRegistered\": false, \"pwGrtAnnualGrossRevenue\": 50001}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (businessLicenseTaxes g).map (·.due) | .error _ => []) | .error _ => []) == []
-- provenance: statute (40 PNC § 1421: business profits tax at the highest § 1101 rate, 12 %: 123,457 x 12 % = 14,814.84 -> 14,814; § 1422 (b) (2): «for any other amount, ten percent (10%)»: 123,457 x 10 % = 12,345.7 -> 12,345 for interest, royalties and technical fees)
#guard cit.citTax { profit := 123457 } == 14814
#guard [wht.amount { kind := .interest, amount := 123457 }, wht.amount { kind := .royalty, amount := 123457 }, wht.amount { kind := .services, amount := 123457 }] == [12345, 12345, 12345]

end PwGlobal.Corporate
