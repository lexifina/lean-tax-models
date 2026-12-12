import ItGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# IT 2025: Imposta sul reddito delle società (IRES) (1200) and withholding on payments abroad

Source: DPR 22 dicembre 1986 n. 917 (TUIR), normattiva Akoma Ntoso export vigente al 2025-07-01 (`it/law/tuir917_akn20250701.xml`); sha256 in `law/SHA256SUMS`.
* art. 77 c. 1: "L'imposta e' commisurata al reddito complessivo netto con l'aliquota del 24 per cento."
* art. 84 c. 1: "La perdita di un periodo d'imposta ... puo' essere computata in diminuzione del reddito dei periodi d'imposta successivi in misura non superiore all'ottanta per cento del reddito imponibile di ciascuno di essi"
* art. 89 c. 2: gli utili distribuiti "non concorrono a formare il reddito ... in quanto esclusi dalla formazione del reddito della societa' o dell'ente ricevente per il 95 per cento del loro ammontare"


## 1200 Ritenuta (lavoro autonomo): services (pass 8, grade A)
Source: DPR 29 settembre 1973 n. 600, normattiva, vigente al 2025-07-01 (`it/law/dpr600_art25.txt`).
* art. 25 c. 1: to non-residents "deve essere operata una ritenuta a titolo d'imposta nella misura del 30 per cento, anche per le prestazioni effettuate nell'esercizio di imprese"; excluded: work performed abroad


## 1200 Ritenuta (dividendi, interessi, canoni): dividend, interest, royalty (pass 8, grade B)
Source: PwC Worldwide Tax Summaries, Italy, Corporate - Withholding taxes, accessed 2025-08-03 (an archived copy; `law/pwc_wht_wb2025.txt`); DPR 600/1973 art. 25-27 (`it/law/dpr600_art25.txt` ... `art27.txt`).
* non-treaty rates: dividends 26 %, interest 26 %, royalties 30 % on 75 % of the amount
* art. 27 c. 3-ter: «1,20 per cento» on qualifying EU/listed-EEA corporate share profits, not connected to an Italian PE; the general 26 % comes from D.L. 66/2014 art. 3.
-/

namespace ItGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Imposta sul reddito delle società (IRES)",   sched := Schedule.flat 2400,   lossFull := 0,   lossExcessBp := 8000,   participationBp := 9500,   participationMinBp := 0 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "TUIR (DPR 917/1986) art. 77 (24 %), art. 84 c. 1 (perdite: 80 % del reddito), art. 89 c. 2 (utili esclusi per il 95 %)"

/-- DPR 600/1973 art. 25 c. 2; TUIR (DPR 917/1986) art. 23 c. 1 d)-e) & art. 151 c. 1-2 (both 2025 & 2026):
30 % final WHT applies to non-resident individuals' lavoro autonomo performed in Italy (`toCompany := some false`).
Ordinary commercial/technical services paid to a non-resident company without an Italian PE are business profits
(TUIR art. 23 c. 1 e): taxable only via a PE), so domestic WHT is 0 %. -/
def p8wht : Wht :=
  { name := "Ritenuta (lavoro autonomo)", rules := [
    { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 3000, statute := "DPR 600/1973 art. 25 c. 2; TUIR art. 23 c. 1 d) (vigenti 2025/2026): 30 % ritenuta a titolo d'imposta on lavoro autonomo performed in Italy by non-resident individuals" },
    { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 0, statute := "TUIR (DPR 917/1986) art. 23 c. 1 e), art. 151 c. 1-2; DPR 600/1973 art. 25 c. 2 (vigenti 2025/2026): 0 % domestic WHT on B2B commercial/technical services paid to non-resident companies without an Italian PE" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

/-- DPR 600/1973 art. 25 c. 4, 26 c. 5, 27 c. 3 (rate 26 %: D.L. 66/2014 art. 3) -/
def p8wht2 : Wht :=
  { name := "Ritenuta (dividendi, interessi, canoni)", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 2600, statute := "DPR 600/1973 art. 27 c. 3: ritenuta a titolo d'imposta on profits paid to non-residents, 26 %" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 2600, statute := "DPR 600/1973 art. 26 c. 5: ritenuta on interest paid to non-residents, 26 %" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 2250, statute := "DPR 600/1973 art. 25 c. 4: 30 % on the taxable part (75 %) of royalties" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

def dividendEuState (state : String) : Bool :=
  ["AT", "BE", "BG", "HR", "CY", "CZ", "DE", "DK", "EE", "ES", "FI", "FR", "GR",
   "HU", "IE", "LT", "LU", "LV", "MT", "NL", "PL", "PT", "RO", "SE", "SI", "SK"].contains state

def dividendEeaOnlyState (state : String) : Bool := ["IS", "LI", "NO"].contains state

def reducedCorporateDividend (year : Int) (payment : Payment) (raw : Lean.Json) : Bool :=
  let facts := raw.getObjValD TaxKernel.K.«itDividend27ter».name
  let state := TaxKernel.K.«recipientState».str raw
  let listedEea := dividendEeaOnlyState state && facts.getObjValD TaxKernel.K.«listedEeaResidence».name == .bool true
  let region := raw.getObjValD TaxKernel.K.«euEea».name
  (year == 2025 || year == 2026) && payment.kind == .dividend && raw.getObjValD TaxKernel.K.«toCompany».name == .bool true &&
    (dividendEuState state || listedEea) && (region == .null || region == .bool true) &&
    facts.getObjValD TaxKernel.K.«ordinaryCompanyShareholding».name == .bool true &&
    facts.getObjValD TaxKernel.K.«subjectToCorporateTaxInResidence».name == .bool true &&
    facts.getObjValD TaxKernel.K.«connectedItalianPE».name == .bool false && facts.getObjValD TaxKernel.K.«profitFromPost2016Period».name == .bool true

def alternativeDividendBasis (payment : Payment) (raw : Lean.Json) : Bool :=
  let facts := raw.getObjValD TaxKernel.K.«itDividend27ter».name
  let state := TaxKernel.K.«recipientState».str raw
  let possibleResidence := state.isEmpty || dividendEuState state ||
    (dividendEeaOnlyState state && facts.getObjValD TaxKernel.K.«listedEeaResidence».name != .bool false)
  let historicalRate := possibleResidence && facts.getObjValD TaxKernel.K.«subjectToCorporateTaxInResidence».name != .bool false &&
    facts.getObjValD TaxKernel.K.«profitFromPost2016Period».name == .bool false -- D.L. 66/2014 art. 3(1),(3),(6),(7)(a): ordinary dividends follow receipt date.
  payment.kind == .dividend && raw.getObjValD TaxKernel.K.«toCompany».name == .bool true &&
    facts.getObjValD TaxKernel.K.«ordinaryCompanyShareholding».name == .bool true &&
    (facts.getObjValD TaxKernel.K.«connectedItalianPE».name == .bool true || historicalRate)

def capitalPaymentCharges (g : CanonGlobal) : List Charge :=
  let raw := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let attributes := (raw[index]?).getD .null
    if reducedCorporateDividend g.year payment attributes then
      let reduced : WhtRule :=
        { kind := .dividend
          toCompany := some true
          minStakeBp := 0
          rateBp := 120 -- DPR 600/1973 art. 27(3-ter): «1,20 per cento».
          statute := "DPR 600/1973 art. 27 c. 3-ter; L. 208/2015 art. 1 c. 62; 1,20 per cento on qualifying EU/listed-EEA corporate dividends not connected to an Italian PE" }
      ({ p8wht2 with rules := [reduced] } : Wht).chargeOf payment index
    else if alternativeDividendBasis payment attributes then
      ({ p8wht2 with rules := [] } : Wht).chargeOf payment index
    else p8wht2.chargeOf payment index

def dividendBasisNotes (g : CanonGlobal) : List String :=
  let raw := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  if g.entity != .company then [] else g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
    let attributes := (raw[index]?).getD .null
    if alternativeDividendBasis payment attributes then
      some s!"1200 payment {index + 1} (dividend): Italian PE attribution or earlier-period profit requires separate treatment; no final withholding amount established (DPR 600/1973 art. 27 cc. 3, 3-ter; L. 208/2015 art. 1 c. 62)."
    else if payment.kind == .dividend && payment.toCompany && !reducedCorporateDividend g.year payment attributes then
      some s!"1200 payment {index + 1} (dividend): general nonresident rate; art. 27 c. 3-ter eligibility, any distinct recipient exemption and treaty relief are not inferred from company status or stake."
    else none

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Imposta sul reddito delle società (IRES)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else []) },
   { name := "1200 Ritenuta (lavoro autonomo) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht.charges g.company else []) },
   { name := "1200 Ritenuta (dividendi, interessi, canoni) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then capitalPaymentCharges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["IT 1200: normattiva vigente 2025-07-01", "IT 1200 withholding pass 8 (services): normattiva vigente 2025-07-01 (`it/law/dpr600_art25.txt`) (grade A)", "IT 1200 withholding pass 8 (dividend, interest, royalty): 2025-08-03 (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  dividendBasisNotes g ++ (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding on services (DPR 600/1973 art. 25 c. 2; TUIR art. 23 c. 1 d)-e), c. 2 d)): B2B service payments to non-resident companies without an Italian PE carry 0 % domestic WHT (TUIR art. 23 c. 2 d) artistic/professional performances physically rendered in Italy via a foreign company not distinguished); payments to non-resident individuals assume lavoro autonomo performed in Italy (services performed abroad are excluded under art. 25 c. 2)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 24000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 240000
#guard cit.citTax { profit := 3000000, lossesForward := 5000000, turnover := 10000000 } == 144000
#guard cit.taxableProfit { profit := 1000000, dividendsReceived := 400000, participationBp := 0 } == 620000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 30000
#guard p8wht2.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 26000
#guard p8wht2.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 26000
#guard p8wht2.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 26000
#guard p8wht2.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 26000
#guard p8wht2.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 22500
#guard p8wht2.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 22500

end ItGlobal.Corporate
