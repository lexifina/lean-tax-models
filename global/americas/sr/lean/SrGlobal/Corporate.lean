import SrGlobal.Pit
import SrGlobal.DividendSource
import TaxKernel.Global2.Sector
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# SR 2025: corporate income tax (1200)

Wet Inkomstenbelasting 1922 (as amended): "De belasting van lichamen wordt geheven … naar een tarief van 36 percent"; the solidarity levy of 2021 "vervalt op 1 januari 2022": art. 36(1)-(2), Belastingdienst consolidation through S.B. 2024 no. 3; S.B. 2025 no. 130 changes art. 18(1)(g) only.

**Pass 7 (2026-11-21), withholding on payments abroad:** Wet Inkomstenbelasting art. 1 lid 3: non-residents are taxed only on binnenlands onzuiver inkomen; art. 27 lid 2 lists the domestic sources: real property, claims secured on Surinamese property, profit shares in a business managed in Suriname (not from securities), PE profits, certain employments and pensions. Unsecured interest, royalties and fees of a non-resident without a PE are not among them: cited 0. Dividends fall under the Wet Dividendbelasting 1973 (not held): grade C.

**Pass 8 (2026-11-21), withholding on payments abroad:** dividends: Wet Dividendbelasting 1973 art. 1: a direct tax on whoever is entitled to the proceeds of shares in a company established in Suriname; art. 5 lid 1: 25 percent; art. 6: withheld by the company. Grade A.
-/

namespace SrGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def regime : CorpRegime :=
  { name := "Inkomstenbelasting van lichamen", sched := Schedule.flat 3600 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Inkomstenbelasting 1922 art. 36(1): naar een tarief van 36 percent"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 0, statute := "Wet Inkomstenbelasting 1922 art. 1 lid 3, art. 27 lid 2 (S.B. 2024 no. 3): not a binnenlandse bron of a non-resident: no tax, none withheld" }, { kind := .royalty, rateBp := 0, statute := "Wet Inkomstenbelasting 1922 art. 1 lid 3, art. 27 lid 2 (S.B. 2024 no. 3): not a binnenlandse bron of a non-resident: no tax, none withheld" }, { kind := .services, rateBp := 0, statute := "Wet Inkomstenbelasting 1922 art. 1 lid 3, art. 27 lid 2 (S.B. 2024 no. 3): not a binnenlandse bron of a non-resident: no tax, none withheld" }, { kind := .dividend, rateBp := 2500, statute := "Wet Dividendbelasting 1973 (G.B. 1973 no. 8, laatstelijk S.B. 1984 no. 109) art. 5 lid 1: 25 percent van de opbrengst, ingehouden (art. 6)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Inkomstenbelasting van lichamen" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

def bondPayment (input : CanonGlobal) (entry : Charge) : Option Charge :=
  if entry.tax != wht.name then some entry else
  let records := (TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name)).toList
  if records.zipIdx.any (fun (facts, index) => TaxKernel.K.«kind».str facts == "dividend" &&
      entry.event == s!"payment {index + 1} (dividend)" && !SrGlobal.DividendSource.ordinaryGross facts) then none else
  match input.company.paymentsAbroad.zipIdx.find? (fun (payment, index) =>
      payment.kind == .interest && entry.event == s!"payment {index + 1} (interest)" &&
      SrGlobal.DividendSource.linkedBond (records.getD index .null)) with
  | none => some entry
  | some (payment, index) =>
    let company := input.raw.getObjValD TaxKernel.K.«company».name
    let raw := records.getD index .null
    let keys := ["issuerLegalForm", "issuerIncorporatedIn", "payerResident", "sourceCountry"]
    let consistent := keys.all fun key => match company.getObjVal? key, raw.getObjVal? key with
      | .ok parent, .ok child => parent == child | _, _ => true
    let facts := keys.foldl (fun obj key => match company.getObjVal? key with
      | .ok value => obj.setObjVal! key value | _ => obj) raw
    if !(consistent && SrGlobal.DividendSource.cashBond facts false && SrGlobal.DividendSource.boolFact facts "recipientResident" false) then none
    else some { (wht.chargeOf { payment with kind := .dividend } index) with
      event := entry.event, statute := SrGlobal.DividendSource.bondStatute }

inductive CasinoScope where
  | ordinary | exclusive | unresolved
  deriving BEq

def casinoActivity (name : String) : Bool := ["casino", "onlineCasino"].contains name

def casinoScope (input : CanonGlobal) : CasinoScope := Id.run do
  if input.entity != .company then return .ordinary
  let company := input.raw.getObjValD TaxKernel.K.«company».name
  let activities := (companySectors input).getD []
  let gambling := (TaxKernel.K.«gambling».arr input.raw).toList
  let casinoOperator := fun (record : Lean.Json) => TaxKernel.K.«role».str record == "operator" &&
    (TaxKernel.K.«kind».str record == "casino" || casinoActivity (TaxKernel.K.«class».str record))
  if !activities.any casinoActivity && !gambling.any casinoOperator then return .ordinary
  let exclusivelyCasino := !activities.isEmpty && activities.all casinoActivity &&
    match company.getObjValD TaxKernel.K.«sector».name with
    | .arr values => values.toList.all (fun item => item.getStr?.isOk)
    | _ => true
  let sourcedHere := fun (facts : Lean.Json) (key : String) =>
    (facts.getObjVal? key).toOption.all fun value => value.getStr?.toOption == some "SR"
  let resident := ["resident", "taxResident", "permitHolder"].all fun key =>
    (company.getObjVal? key).toOption.all fun value => value.getBool?.toOption == some true
  let moneyOK := ["addBacks", "exemptIncome", "lossesForward", "dividendsReceived"].all fun key =>
    (company.getObjVal? key).toOption.all fun value => value.getInt?.toOption.any (fun amount => amount >= 0)
  let conflictingRecord := gambling.any fun record =>
    if TaxKernel.K.«role».str record == "operator" then
      !(casinoOperator record || TaxKernel.K.«kind».str record == "online") ||
      !(["venueCountry", "sourceCountry", "country"].all (sourcedHere record)) ||
      !(record.getObjVal? TaxKernel.K.«permitHolder».name).toOption.all (fun value => value.getBool?.toOption == some true)
    else TaxKernel.K.«winnings».int record != 0
  let companyBase := regime.taxableProfit input.company
  let splitOK := (company.getObjVal? TaxKernel.K.«casinoTaxableIncome».name).toOption.all fun value => value.getInt?.toOption == some companyBase
  let recordsOK := (input.raw.getObjVal? TaxKernel.K.«gambling».name).toOption.all fun value =>
    value == .null || value.getArr?.toOption.any (fun entries => entries.toList.all (fun record => record.getObj?.isOk))
  if exclusivelyCasino && resident && ["residenceCountry", "residentCountry", "sourceCountry", "country", "venueCountry"].all (sourcedHere company) &&
    (company.getObjValD TaxKernel.K.«profit».name).getInt?.isOk && moneyOK && splitOK && recordsOK && !conflictingRecord &&
    input.company.dividendsReceived == 0 && input.company.lossesForward == 0 && !input.company.sales.any (fun item => item.net != 0) &&
    !(TaxKernel.K.«incomes».arr input.raw).toList.any (fun item => TaxKernel.K.«amount».int item != 0 || TaxKernel.K.«withheld».int item != 0) &&
    !input.disposals.any (fun item => item.proceeds != 0 || item.cost != 0 || item.costs != 0) then return .exclusive
  return .unresolved

def casinoNotes (input : CanonGlobal) : List String :=
  if casinoScope input == .unresolved then ["1200 casino income tax not computed: the company’s casino taxable income cannot be isolated, or the source, taxable profit or loss attribution is unresolved (Wet Hazardspelen art. 18(1); Wet IB arts. 19–20). Stakes and winnings do not establish annual taxable profit."] else []

def casinoProfit (input : CanonGlobal) (entry : Charge) : Option Charge :=
  if entry.tax != regime.name then some entry else
  match casinoScope input with
  | .ordinary => some entry
  | .unresolved => none
  | .exclusive => some (({ regime with sched := Schedule.flat 4000 } : CorpRegime).citCharge input.company "Wet Hazardspelen art. 18(1), S.B. 2023 no. 135: \"De inkomstenbelasting van opbrengsten uit het casino en een online casino wordt geheven naar het tarief van 40%.\" Inkomstenbelasting 1922 arts. 19–20: taxable income attributable to the casino.")

/-- Inkomstenbelasting 1922 art. 23 sub 2°: "geen aftrek toegelaten van ... renten van opgenomen gelden ... toekomende
aan personen of lichamen, die tot de belastingplichtige in een bijzondere verhouding staan, tenzij aannemelijk wordt
gemaakt dat de rechtshandelingen ... in overeenstemming zijn met de in het bedrijfsleven gebruikelijke wijze van
voorziening in de behoefte aan gelden ...; in dit geval kunnen die renten ... worden afgetrokken voor zover aannemelijk
is gemaakt dat zij niet hoger zijn dan het geval zou zijn, indien deze bijzondere verhouding niet bestond".
Inputs: `company.relatedLoanInterest` (interest to related parties deducted in the stated profit),
`company.relatedLoanCustomary` (the financing is customary between independent parties; not stated: not shown, so no
deduction), and for the rate test `company.relatedLoanPrincipal` with `company.marketInterestRateBp` (interest above
the principal at the independent rate is not deducted). The amount returned is added back to the profit. -/
def art23Disallowed (input : CanonGlobal) : Int :=
  let company := input.raw.getObjValD TaxKernel.K.«company».name
  let interest := pos (TaxKernel.K.«relatedLoanInterest».int company)
  if input.entity != .company || interest == 0 then 0 else
  if !(TaxKernel.K.«relatedLoanCustomary».bool company) then interest else
  let principal := pos (TaxKernel.K.«relatedLoanPrincipal».int company)
  let rate := pos (TaxKernel.K.«marketInterestRateBp».int company)
  if principal == 0 || rate == 0 then 0 else pos (interest - principal * rate / 10000)

def sourced (year26 : Bool) : Family :=
  { citF with run := fun args input0 prior =>
      let input : CanonGlobal := { input0 with company := { input0.company with addBacks := input0.company.addBacks + art23Disallowed input0 } }
      ((citF.run args input prior).filterMap (bondPayment input) |>.filterMap (casinoProfit input)).map fun entry =>
      let profitTax := entry.tax == regime.name
      let yearNote := if !year26 || (profitTax && casinoScope input == .exclusive) then "" else if profitTax then "; 2026: ordinary corporate rate, Inkomstenbelasting 1922 art. 36(1); the temporary art. 36(2) levy expired on 1 January 2022. No separate 2026 rate instrument verified."
        else if entry.statute.startsWith "Wet Dividendbelasting" then "; 2026: Dividendbelasting 25 % (Wet Dividendbelasting 1973 art. 5 lid 1) unchanged: the 2026 budget states no measure and the amending bill is pending at DNA, not enacted (research sr 6, reviewer R16, B; builder Z3)"
        else "; 2026: carried forward, 2026 unverified (Y26 y26b)"
      let lossNote := if profitTax && input.company.lossesForward > 0 then "; Art. 20(3): the declared carryforward is treated as an eligible unused balance; vintage, start-up status, books and prior use are not established." else ""
      let art23Note := if profitTax && art23Disallowed input0 > 0 then s!"; art. 23 sub 2°: interest of {art23Disallowed input0} to a related party not deducted" else ""
      { entry with statute := entry.statute ++ yearNote ++ lossNote ++ art23Note } }

def families : List Family := [sourced false]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "The declared loss carryforward is deducted as an eligible balance; its age, prior use and start-up conditions under art. 20(3), interest limitation and participation exclusions are not determined."
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "interest secured by a mortgage on Surinamese real property is a domestic source (art. 27 lid 2 b 1°): not distinguished"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "Wet Dividendbelasting art. 4 (no withholding on distributions to Surinamese investment companies and continuous Surinamese shareholders) and art. 5 lid 2 (grossing-up when the company bears the tax) not modelled"
  ++ when (casinoScope g == .unresolved) "1200 casino income tax not computed: the company’s casino taxable income cannot be isolated, or the source, taxable profit or loss attribution is unresolved (Wet Hazardspelen art. 18(1); Wet IB arts. 19–20). Stakes and winnings do not establish annual taxable profit."

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 360000
#guard wht.amount { kind := .interest, amount := 1000000 } == 0
#guard wht.amount { kind := .royalty, amount := 1000000 } == 0
#guard wht.amount { kind := .services, amount := 1000000 } == 0
#guard wht.amount { kind := .dividend, amount := 1000000 } == 250000

end SrGlobal.Corporate
