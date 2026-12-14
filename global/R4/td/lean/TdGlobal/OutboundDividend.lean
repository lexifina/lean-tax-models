import TdGlobal.Corporate
import TdGlobal.EventYear
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.OutboundDividend
open Lean TaxKernel TaxKernel.Global

private def stateCode (row : Json) := (TaxKernel.K.«recipientState».str row).toUpper

private def isoStates := "AD AE AF AG AI AL AM AO AQ AR AS AT AU AW AX AZ BA BB BD BE BF BG BH BI BJ BL BM BN BO BQ BR BS BT BV BW BY BZ CA CC CD CF CG CH CI CK CL CM CN CO CR CU CV CW CX CY CZ DE DJ DK DM DO DZ EC EE EG EH ER ES ET FI FJ FK FM FO FR GA GB GD GE GF GG GH GI GL GM GN GP GQ GR GS GT GU GW GY HK HM HN HR HT HU ID IE IL IM IN IO IQ IR IS IT JE JM JO JP KE KG KH KI KM KN KP KR KW KY KZ LA LB LC LI LK LR LS LT LU LV LY MA MC MD ME MF MG MH MK ML MM MN MO MP MQ MR MS MT MU MV MW MX MY MZ NA NC NE NF NG NI NL NO NP NR NU NZ OM PA PE PF PG PH PK PL PM PN PR PS PT PW PY QA RE RO RS RU RW SA SB SC SD SE SG SH SI SJ SK SL SM SN SO SR SS ST SV SX SY SZ TC TD TF TG TH TJ TK TL TM TN TO TR TT TV TW TZ UA UG UM US UY UZ VA VC VE VG VI VN VU WF WS YE YT ZA ZM ZW".splitOn " "

def foreignState (state : String) := state != "TD" && isoStates.contains state

private def ordinaryRate (year : Nat) (row : Json) (kind : IncomeKind) : Except String Int := do
  let state := stateCode row
  if !foreignState state then
    throw "foreign recipient's ISO state of seat or domicile not established"
  if (row.getObjVal? TaxKernel.K.«whtExempt».name).isOk && TaxKernel.K.«whtExempt».optBool row != some false then
    throw "a separate exemption is asserted or unresolved; its application has not been verified"
  let effective := TaxKernel.K.«beneficialOwner».optBool row
  if effective == some false || ((row.getObjVal? TaxKernel.K.«beneficialOwner».name).isOk && effective.isNone) then
    throw "nominee or unresolved beneficial recipient; the intermediary's residence is insufficient"
  if year != 2025 && year != 2026 then throw "payment date outside the verified years"
  if (TaxKernel.K.«toCompany».optBool row).isNone then throw "recipient legal form not stated"
  let regional := ["CM", "CF", "CG", "GA", "GQ"].contains state
  if kind == .interest then
    if (row.getObjVal? TaxKernel.K.«interestInstrument».name).isOk &&
        !["tradeReceivable", "ordinaryCommercialLoan"].contains (TaxKernel.K.«interestInstrument».str row) then
      throw "special or unclassified instrument; banking, deposit and financing exceptions not determined"
    if (regional || year == 2026) && effective != some true then
      throw "beneficial recipient's seat or domicile required for the interest rate"
    return if regional then 500 else if year == 2026 then 1500 else 1800
  if !regional then
    if year == 2026 && effective != some true then throw "beneficial recipient's seat or domicile required for the extra-regional dividend rate"
    return if year == 2026 then 1500 else 1800
  match TaxKernel.K.«toCompany».optBool row with
  | some false => return 1000
  | none => throw "recipient legal form not stated"
  | some true =>
    let some stake := ((row.getObjVal? TaxKernel.K.«stakeBp».name).toOption.bind (·.getNat?.toOption))
      | throw "company's direct or indirect holding in the payer not stated"
    if stake > 10000 then throw "holding exceeds the share capital"
    if stake < 2500 then return 1000
    if effective == some true then return 500
    throw "beneficial ownership required to decide the 25-percent participation tier"

/- Exact test (reviewer MQ7 2026-12-12, settles A25's flag on `TdGlobal.whtR`): loi n° 008/AN/SENAT/2025 portant loi de
finances 2026 (`law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt`), "Pour compter du 1er janvier 2026": art. 11,
CGI art. 84 (nouveau) « ... sont assujettis à un prélèvement libératoire de 15% » (ancien « de 18% »); art. 9, CGI
art. 77 VI 2° « Retenue à la source au taux de 15% sur le montant brut des intérêts » hors zone CEMAC (V 1°: 5 % CEMAC);
art. 10, CGI art. 82 (nouveau) and art. 77 VI 1°: dividends 15 %. `attach` replaces every withheld interest and dividend
charge of `TdGlobal.corporate` with these dated rates (or books none when a recipient fact is missing), so the 18 %
interest and dividend rules of `TdGlobal.whtR` never reach a 2026 output. -/
private def mq7Row (state : String) : Json :=
  Json.mkObj [("recipientState", state), ("beneficialOwner", true), ("toCompany", true)]
-- provenance: statute (expected value = number printed in the in-force text x model unit; text in the comment above)
#guard (ordinaryRate 2026 (mq7Row "FR") .interest).toOption == some (15 * 100)
#guard (ordinaryRate 2025 (mq7Row "FR") .interest).toOption == some (18 * 100)
#guard (ordinaryRate 2026 (mq7Row "FR") .dividend).toOption == some (15 * 100)
#guard (ordinaryRate 2026 (mq7Row "CM") .interest).toOption == some (5 * 100)

private def rows (g : CanonGlobal) := arrField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null) "paymentsAbroad"

private def capitalPayment (kind : IncomeKind) := kind == .dividend || kind == .interest

private def rateFor (g : CanonGlobal) (row : Json) (kind : IncomeKind) : Except String Int :=
  let year := (EventYear.ofRow (((lineDate? g).bind dateYear?).getD g.year) row).getD 0
  ordinaryRate year row kind

private def replacements (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
    if !capitalPayment payment.kind then none else
      let row := (rows g)[index]?.getD .null
      let cite := if payment.kind == .interest then "CGI arts. 77 V 1°, VI 2° et 84 (LF 2026 arts. 9 et 11, textes anciens et nouveaux); intérêts ordinaires bruts avant convention, hors régimes spéciaux." else "CGI arts. 77 V–VI, 82, 118 (LF 2026 arts. 9, 10, 14, textes anciens et nouveaux); distribution ordinaire, retenue interne avant convention."
      let rules : List WhtRule := match rateFor g row payment.kind with
        | .ok bp => [{ kind := payment.kind, rateBp := bp, statute := cite }]
        | .error _ => []
      let basis := if payment.kind == .interest then { payment with stakeBp := 0 } else payment
      some (({ TdGlobal.whtR with rules }).chargeOf basis index)

private def addressed (g : CanonGlobal) := g.entity == .company && g.company.paymentsAbroad.any (fun payment => capitalPayment payment.kind)

private def family (original : Family) : Family :=
  { original with
    run := fun args g previous =>
      let prior := original.run args g previous
      if !addressed g then prior else
        let changes := replacements g
        prior.map fun booked => if booked.bearer == .withheld then
          (changes.find? fun revised => revised.payment.isSome && revised.payment == booked.payment).getD booked else booked }

def attach (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun existing => if existing.isFamily TdGlobal.corporate then family existing else existing
    unsupported := fun args g => model.unsupported args g ++ (if !addressed g then [] else
      g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
        if !capitalPayment payment.kind then none else match rateFor g ((rows g)[index]?.getD .null) payment.kind with
          | .error reason => some s!"CGI art. 77: {payment.kind.name} payment {index + 1}: {reason}."
          | .ok _ => none) }

end TdGlobal.OutboundDividend
