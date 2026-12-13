import NlGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import NlGlobal.FamilyIds

/-!
# NL 2025: Vennootschapsbelasting (1200) and withholding on payments abroad

Source: wetten.overheid.nl, versions geldend 2025: Wet op de vennootschapsbelasting 1969 (`nl/law/vpb_g2025.html`), Wet op de dividendbelasting 1965 (`nl/law/divbel_g2025.html`); sha256 in `law/SHA256SUMS`.
* Wet Vpb art. 22: bracket table "€ 200.000 | 19%", above "25,8%"
* Wet DB art. 5: "De belasting bedraagt 15% van de opbrengst"

## FT review (2026-11-21, third pass): loss offset
Same wetten.overheid.nl text (g=2025-07-01, `nl/law/vpb_g2025.txt`), **art. 20 lid 2**: "Een verlies wordt verrekend met
de belastbare winsten ... van het voorafgaande jaar en de volgende jaren ... Daarbij vindt verrekening in een jaar
slechts plaats tot een bedrag van € 1.000.000 vermeerderd met 50% van de belastbare winst ... van dat jaar nadat die
winst ... is verminderd met een bedrag van € 1.000.000." The model offset losses in full.


## 1200 Bronbelasting (rente, royalty's): interest, royalty (pass 8, grade B)
Source: PwC Worldwide Tax Summaries, Netherlands, Corporate - Withholding taxes, accessed 2025-03-08 (an archived copy; `law/pwc_wht_wb2025.txt`).
* non-treaty: interest and royalties 0 %, or 25,8 % in the conditional cases (related recipient in a low-tax or listed jurisdiction, abuse)


## 1200 Geen bronheffing op dienstvergoedingen (lichamen): services (pass 9, grade A)
Source: Wet op de vennootschapsbelasting 1969, wetten.overheid.nl, geldend van 01-01-2025 t/m 31-12-2025 (`nl/law/vpb_g2025.txt`).
* art. 17 lid 1: "Ten aanzien van buitenlandse belastingplichtigen wordt de belasting geheven naar het belastbare Nederlandse bedrag"
* art. 17 lid 3: the Dutch income is the sum of a. profit of an enterprise carried on with a permanent establishment or representative in the Netherlands, b. income from an abusive substantial interest, c. BES profit; a service fee of a foreign company without a Dutch establishment is none of these
* the Wet bronbelasting 2021 reaches interest, royalties and (from 2024) dividends only


## 1200 withholding by the recipient's state (pass 10, kernel 2.4.0 StateWht: p8wht -> p10nlSw)
Source: Wet bronbelasting 2021 (BWBR0042952), wetten.overheid.nl, geldig op 01-07-2025 (`nl/law/wbb2021_g2025.txt`).
* art. 2.1 lid 1 a: liable is a body entitled to interest or royalties (art. 3.1) that is established in a low-tax jurisdiction; art. 1.2: a related body is one in which the payer has a kwalificerend belang (or which has one in the payer); a low-tax jurisdiction taxes profits at less than 9 % or appears on the Union list of jurisdictions that do not cooperate
* art. 4.1: "De belasting bedraagt het hoogste percentage, bedoeld in artikel 22 van de Wet op de vennootschapsbelasting 1969": 25,8 % in 2025
* the kwalificerend belang is read as a stake of at least 50 % (minStakeBp 5000); the lowTax flag as a jurisdiction on the ministerial list; dividends (art. 3.1 c, with dividendbelasting set off) are not modelled
* an absent recipient fact books the general rate and lists the payment as unsupported (ifUnknown := .general); never a silent conditional rate


## 1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen): services (pass 10, grade A)
Source: Wet inkomstenbelasting 2001 (BWBR0011353), wetten.overheid.nl, geldig op 01-07-2025 (`nl/law/ib2001_g2025.txt`).
* art. 7.1: the income tax of a buitenlandse belastingplichtige is levied on taxable income from work and home in the Netherlands, from a substantial interest in a Dutch company and from savings and investments in the Netherlands
* art. 7.2 lid 2: income from work and home in the Netherlands is the profit of a Dutch enterprise (permanent establishment or representative), wages for work done in the Netherlands, results from other work in the Netherlands and the listed benefits: all assessed, none withheld by the payer of a fee
* art. 7.2 lid 3: a performing artist or athlete of a non-treaty state on a short engagement is deemed to have a permanent establishment (loonbelasting artiestenregeling): not modelled
-/

namespace NlGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Vennootschapsbelasting",   sched := Schedule.ofList [(0, 1900), (200000, 2580)],   lossFull := 1000000, lossExcessBp := 5000,
    -- F3 (2026-11-25): earningsstrippingmaatregel, Wet Vpb 1969 art. 15b lid 1: the balance of interest is not
    -- deductible above the higher of 24,5 % of the gecorrigeerde winst (20 % until 2024; Belastingplan 2025) and
    -- EUR 1,000,000. Both official2025/2026 art15b(1) bodies now read and
    -- hashed in ownnlb/cell5_law.json. Ordinary assessed prior interest under
    -- art15b(5) is deducted by interestCarryUsed below; special entity profiles
    -- and vintage-level movements require additional facts.
    interestCapBp := 2450, interestSafe := 1000000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

/-- Ordinary available assessed prior-year interest, WetVpb15b(5),2025/2026:
"komt dat in aftrek ... voor zover het saldo aan renten van dat jaar lager is
 dan het hoogste van de bedragen, bedoeld in het eerste lid".
Art15b(1): "24,5% van de gecorrigeerde winst" / "€ 1.000.000";
15b(2): "Het saldo aan renten bedraagt ten minste nihil".
Both dated official bodies and full SHA256: ownnlb/cell5_law.json,
https://wetten.overheid.nl/BWBR0002672/2025-07-01 and /2026-01-01.
The declared bank is available under the inspector's assessment, with ownership,
fiscal-unity and other restrictions already resolved. FIFO vintage movements
are not computed. Net current interest and tax EBITDA retain their input meanings.
The national alias survives the composer's separate generic interest interface. -/
def interestCarryBank (g : CanonGlobal) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  if (j.getObjVal? TaxKernel.K.«nlInterestCarriedForward».name).toOption.isSome then
    pos (TaxKernel.K.«nlInterestCarriedForward».int j)
  else pos (TaxKernel.K.«interestCarriedForward».int j)

def interestCarryUsed (g : CanonGlobal) : Int :=
  if (g.year != 2025 && g.year != 2026) ||
      TaxKernel.K.«realEstateLettingEntity».bool (g.raw.getObjValD TaxKernel.K.«company».name) then 0 else
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let earnings := if (j.getObjVal? TaxKernel.K.«fiscalEbitda».name).toOption.isSome then TaxKernel.K.«fiscalEbitda».int j
    else if (j.getObjVal? TaxKernel.K.«ebitda».name).toOption.isSome then TaxKernel.K.«ebitda».int j
    else CorpRegime.ebitdaOf g.company
  let limit := max 1000000 (pos earnings * 2450 / 10000)
  min (interestCarryBank g) (pos (limit - pos g.company.interestExpense))

def wht : Wht :=
  { name := "Dividendbelasting", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "Wet op de dividendbelasting 1965 art. 5: 15%" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- NL-AL treaty art. 10(2)(a)-(c), official BWBV0001759/2005-11-15,
https://wetten.overheid.nl/BWBV0001759 (read 2026-11-27: in force through today,
including 2025 and 2026; source SHA256 96bb3c9b9712d5e54ea98eefdaff21ebbf0fe1d269fa901cdcacb08ce785940c).
Original English: "5 percent" where the beneficial owner is a company holding
"at least 25 percent"; "0 percent" needs "at least 50 percent" and investment
"more than $ 250.000"; "15 percent ... in all other cases".
`treatyEntitled = true` on the payment explicitly declares beneficial ownership,
treaty residence/eligibility, no effective connection under art. 10(6), and an
ordinary company recipient (special pension-fund relief is outside this input).
The existing `treaty` flag only declares that the agreement is available.
Unknown or denied entitlement retains the domestic rate. Capital investment is
an explicit whole-USD amount, with a strict greater-than boundary. -/
def alDividendWht (rate : Int) : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .dividend, toCompany := some true, minStakeBp := 2500, rateBp := rate, statute := "NL-AL treaty art. 10(2)(a)-(c), 10(6): eligible ordinary company dividends; 5 percent with at least 25 percent holding, 0 percent with at least 50 percent and more than USD 250000 invested; BWBV0001759, in force 2025 and 2026" },
        tests := [.inStates [TaxKernel.Global.Iso3166.AL], .treaty true], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain, round := wht.round }

/-- NL-VE treaty art.10(1)-(3),(7), Protocol I; national Netherlands.
Authentic English art.10(2): "shall not exceed 10 per cent of the gross amount".
Protocol I: foreign-source income "exempt from tax in Venezuela" permits
Netherlands taxation "as if the Convention had not come into effect".
Official https://wetten.overheid.nl/BWBV0002844/1997-12-11, read2026-11-27,
"Geldend van11-12-1997t/mheden": applies2025 and2026 unchanged.
SHA256 2f9d994c262d40154e967e21a0eb7926303eb4ec09fa5e8e71b79309e85b89fa;
original article/protocol, URL/version and conditions: ownnl/ve_treaty_law.json.
Payment flag vePortfolioDividendTreatyEntitled declares a Dutch-resident payer,
Venezuelan treaty-resident beneficial owner, ordinary portfolio dividend outside
art.10(3), no effective connection with a Dutch PE/fixed base under art.10(7),
and applicable relief after Protocol I (no foreign-source exemption there).
The existing treaty flag separately declares treaty availability. This flag
cannot classify a direct-company holding of25% or more; those and their
Protocol VII tests, refund timing, and other payment kinds remain outside this
portfolio rule. Unknown/false eligibility retains the domestic computation. -/
def vePortfolioDividendWht : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "NL-VE treaty art.10(1)-(3),(7), ProtocolI: declared eligible portfolio dividend,10% gross ceiling; officialBWBV0002844/1997-12-11,inforce2025/2026; direct-company and foreign-source-exempt profiles excluded" },
        tests := [.inStates [TaxKernel.Global.Iso3166.VE], .treaty true], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain, round := wht.round }

/-- NL-VE treaty art10(3): "shall not levy a tax" for a share-capital company
holding "directly at least 25 per cent"; Protocol VII: "minder dan 10 percent"
permits Netherlands tax "10 percent ... niet te boven gaat".
National Netherlands, treaty Venezuela; unchanged in 2025/2026, official
BWBV0002844/1997-12-11, SHA2562f9d994c262d40154e967e21a0eb7926303eb4ec09fa5e8e71b79309e85b89fa.
Payment veDividendTreatyEntitled declares Dutch payer and Venezuelan resident
beneficial owner, company capital divided into shares, the stated DIRECT
holding, no art10(7) effective connection, and no Protocol I foreign-source
exemption. veDividendTaxBurdenBp supplies the actual Venezuelan burden on
these dividends under Protocol VII, as nonnegative whole basis points.
Availability alone or missing burden retains domestic taxation; refund timing
under Protocol VIII is not computed. Original text: ownnl/ve_direct_law.json. -/
def veDirectDividendWht (rate : Int) : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .dividend, toCompany := some true, minStakeBp := 2500, rateBp := rate, statute := "NL-VE treaty art10(3),(7), ProtocolsI/VII: declared eligible direct share-capital company holding>=25%; 0% at Venezuelan dividend burden>=10%,10% below; no Venezuelan foreign-source exemption; BWBV0002844/1997-12-11,inforce2025/2026" },
        tests := [.inStates [TaxKernel.Global.Iso3166.VE], .treaty true], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain, round := wht.round }

def dividendCharges (g : CanonGlobal) : List Charge :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | .error _ => Lean.Json.null
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    let pj := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
    let x := paymentXOf g i
    -- NL-VE art10(3), Protocol VII, both2025/2026: known nonnegative burden.
    let veBurdenKnown := match pj.getObjValD TaxKernel.K.«veDividendTaxBurdenBp».name with
      | .num n => n.exponent == 0 && n.mantissa >= 0
      | _ => false
    if (g.year == 2025 || g.year == 2026) &&
        TaxKernel.K.«veDividendTreatyEntitled».optBool pj == some true &&
        p.toCompany && p.stakeBp >= 2500 && veBurdenKnown then
      let rate := if TaxKernel.K.«veDividendTaxBurdenBp».int pj >= 1000 then 0 else 1000
      (veDirectDividendWht rate).chargeOf p x i
    else if (g.year == 2025 || g.year == 2026) &&
        TaxKernel.K.«vePortfolioDividendTreatyEntitled».optBool pj == some true &&
        !(p.toCompany && p.stakeBp >= 2500) then
      vePortfolioDividendWht.chargeOf p x i
    else if TaxKernel.K.«treatyEntitled».optBool pj == some true then
      let rate := if p.stakeBp >= 5000 && TaxKernel.K.«capitalInvestedUsd».int pj > 250000 then 0 else 500
      (alDividendWht rate).chargeOf p x i
    else (StateWht.ofWht wht).chargeOf p x i

def citStatute : String := "Wet Vpb 1969 art.22(1) (19% tot EUR200000,25.8%); art.20(2) (verliesverrekening tot EUR1000000+50%); art.15b(1),(2),(5): ordinary net-interest limit and declared available assessed prior interest within unused annual capacity,2025/2026"

/-- Wet bronbelasting 2021 (conditional withholding on interest and royalties) -/
def p8wht : Wht :=
  { name := "Bronbelasting (rente, royalty's)", rules := [
    { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "Wet bronbelasting 2021: interest bears 25,8 % only when paid to a related entity in a low-tax or listed jurisdiction (or in abuse cases): none otherwise" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "Wet bronbelasting 2021: royalties bear 25,8 % only when paid to a related entity in a low-tax or listed jurisdiction (or in abuse cases): none otherwise" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

/-- Wet op de vennootschapsbelasting 1969 art. 17 lid 1-3 -/
def p9wht2 : Wht :=
  { name := "Geen bronheffing op dienstvergoedingen (lichamen)", rules := [
    { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 0, statute := "Wet Vpb 1969 art. 17 lid 3: the Dutch income of a foreign company is profit of a Dutch enterprise (permanent establishment), an abusive substantial interest or BES profit: none on fees for services" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p9wht2_valid : TaxKernel.Global.Wht.wf p9wht2 = true := by decide

/-- p8wht with the recipient-state rules (kernel 2.4.0 StateWht; an absent fact books the general rate) -/
def p10nlSw : StateWht :=
  { name := p8wht.name, rules := [
     { rule := { kind := .interest, toCompany := some true, minStakeBp := 5000, rateBp := 2580, statute := "Wet bronbelasting 2021 art. 1.2 lid 1 (gelieerd, laagbelastende jurisdictie), 2.1 lid 1 a, 3.1, 4.1: 25,8 % (highest Vpb rate, art. 22 Wet Vpb 1969) on interest to a related body established in a low-tax jurisdiction" }, tests := [.lowTax true], ifUnknown := .general },    { rule := { kind := .royalty, toCompany := some true, minStakeBp := 5000, rateBp := 2580, statute := "Wet bronbelasting 2021 art. 1.2 lid 1 (gelieerd, laagbelastende jurisdictie), 2.1 lid 1 a, 3.1, 4.1: 25,8 % (highest Vpb rate, art. 22 Wet Vpb 1969) on royaltys to a related body established in a low-tax jurisdiction" }, tests := [.lowTax true], ifUnknown := .general }] ++ p8wht.rules.map StateRule.plain, round := p8wht.round }

/-- Wet inkomstenbelasting 2001 art. 7.1, 7.2 -/
def p10whti : Wht :=
  { name := "Geen bronheffing op dienstvergoedingen (natuurlijke personen)", rules := [
    { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 0, statute := "Wet IB 2001 art. 7.1, 7.2: a non-resident individual is assessed on Dutch income (profit of a Dutch enterprise, wages for work in the Netherlands, results from other work in the Netherlands); no tax is withheld on a fee for services" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p10whti_valid : TaxKernel.Global.Wht.wf p10whti = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Vennootschapsbelasting", id := some NlGlobal.FamilyIds.fam1200Vennootschapsbelasting, covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then
          -- Wet Vpb20(2), 2025/2026: the input is an available assessed
          -- loss bank. Accept the explicit brought-forward alias used by the
          -- multi-year input; an explicit canonical bank takes precedence.
          let rawCo := g.raw.getObjValD TaxKernel.K.«company».name
          let carry := match rawCo.getObjValD TaxKernel.K.«lossBroughtForward».name with
            | .num n => numToInt n
            | _ => 0
          let co := if (rawCo.getObjVal? TaxKernel.K.«lossesForward».name).toOption.isSome then g.company
            else { g.company with lossesForward := max 0 carry }
          -- WetVpb15b(5): deduct the available carried interest before art20 losses;
          -- signed adjustment preserves the original tax EBITDA and current interest.
          let interestUsed := interestCarryUsed g
          let co := { co with addBacks := co.addBacks - interestUsed }
          let used := lossOffset cit.lossFull cit.lossExcessBp (cit.beforeLosses co) co.lossesForward
          [cit.citCharge co citStatute] ++
          (if interestCarryBank g > 0 then
            [flatCharge .cit "memo: interestCarryUsed" 0 (base := interestUsed)
               (statute := "WetVpb15b(5): available assessed interest deducted within current annual capacity, before loss relief"),
             flatCharge .cit "memo: interestCarryRemaining" 0 (base := interestCarryBank g - interestUsed)
               (statute := "WetVpb15b(5): unused opening assessed interest bank; current-year denied interest and vintage ordering are separate")]
           else []) ++
          (if co.lossesForward > 0 then
            -- Wet Vpb20(2), ordinary available assessed losses, 2025/2026:
            -- expose the same lossOffset used by cit.taxableProfit above.
            -- Annual tax brackets do not give a proportional tax/profit ratio.
            -- Official Belastingdienst page, read2026-11-27, worked year2026:
            -- "Van de winst 2026 mag u gebruiken voor verliesverrekening:
            -- EUR1.000.000 + EUR4.000.000 (50% van EUR8.000.000) = EUR5.000.000".
            -- "Uw belastbaar bedrag 2026 ... = EUR4.000.000".
            -- https://www.belastingdienst.nl/wps/wcm/connect/bldcontentnl/belastingdienst/zakelijk/winst/vennootschapsbelasting/verrekenen_van_verliezen/verrekenen_van_verliezen
            -- ownnl/vpb_losses_official_20261127.html
            -- SHA256f1718e7341e85533c8bc93aa179fc0d899c92c71913360e7643a683e213f2c57
            -- Existing loss availability and special-restriction classification
            -- remain the inputs; this memo has no tax due and changes no limit.
            [flatCharge .cit "memo: lossUsed" 0 (base := used)
              (statute := "Wet Vpb1969 art.20(2): ordinary available assessed loss used; same annual calculation as taxable profit; 2025/2026")]
           else [])
        else [])
       ++ (if g.entity == .company then dividendCharges g else []) },
   { name := "1200 Bronbelasting (rente, royalty's) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p10nlSw.charges g else []) },
   { name := "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p9wht2.charges g.company else []) },
   { name := "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p10whti.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["NL 1200: wetten.overheid.nl geldend 2025", "NL 1200 withholding pass 8 (interest, royalty): 2025-03-08 (grade B)", "NL 1200 withholding pass 9 (services; companies): wetten.overheid.nl, geldig op 01-07-2025 (`nl/law/vpb_g2025.txt`) (grade A)", "NL 1200 withholding by recipient state pass 10 (p8wht -> p10nlSw): wetten.overheid.nl, geldend op 1 juli 2025 (`nl/law/wbb2021_g2025.txt`)", "NL 1200 withholding pass 10 (services; individuals): wetten.overheid.nl, geldig op 1 juli 2025 (`nl/law/ib2001_g2025.txt`) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (Wet Vpb art.15b:24.5% of tax EBITDA or EUR1,000,000) applied to net company.interestExpense; available assessed prior interest uses nlInterestCarriedForward (or the direct native interestCarriedForward alias); vintage movements and special entity restrictions are not computed"] else [])
  ++ (if interestCarryBank g > 0 && TaxKernel.K.«realEstateLettingEntity».bool (g.raw.getObjValD TaxKernel.K.«company».name) then
        ["WetVpb15b: ordinary prior-interest deduction is not computed for the separately declared real-estate entity profile"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && p.toCompany) then ["1200 withholding: the recipient company is taken to have no permanent establishment in the Netherlands"] else [])
  ++ (if !(p10nlSw.notes g).isEmpty then ["1200 withholding: the 25,8 % of the Wet bronbelasting 2021 (related body in a low-tax jurisdiction) was not tested because lowTax is not given: none is booked"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && !p.toCompany) then ["1200 withholding: the recipient is taken as performing the services outside the Netherlands or without a Dutch enterprise; artists and athletes of non-treaty states (art. 7.2 lid 3; loonbelasting) are not separated"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 19000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 244400
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
-- art. 20 lid 2: profit 3 m, losses 10 m: offset 1 m + 50 % x 2 m = 2 m; taxable 1 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 3000000, lossesForward := 10000000 } == 244400
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard p9wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard (p10nlSw.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 6000 } { lowTax := some true } 0).due == 25800
#guard (p10nlSw.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 6000 } {  } 0).due == 0
#guard (p10nlSw.chargeOf { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 6000 } { lowTax := some false } 0).due == 0
#guard (p10nlSw.chargeOf { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 1000 } { lowTax := some true } 0).due == 0
#guard p10whti.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 0

end NlGlobal.Corporate
