import MwGlobal.Sub
import MwGlobal.Customs
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

namespace MwGlobal
open TaxKernel TaxKernel.Global

private def decemberChange (date : String) : Bool :=
  date == "2025-12-30" || date == "2025-12-31"

private def decemberVat : Vat := { vatX with standard := 1750 }

-- provenance: property (well-formedness of the parameter record)
private theorem decemberVat_valid : TaxKernel.Global.Vat.wf decemberVat = true := by decide

private def rateCitation : String :=
  "Value Added Tax Act s. 9, as amended by Act No. 37 of 2025 s. 2: 'deleting the word “16.5” and substituting therefor the word “17.5”'; effective 30 December 2025. Undated 2025 basket items retain the ordinary pre-change rate; exempt goods remain exempt."

private inductive ProductVat where
  | ordinary | zeroRated | exempt | unread | conflict | mapRemainder
  deriving BEq

private def productVat (year : Nat) (item : Spend) (facts : SpendX) (entry : CustomsX) : ProductVat := Id.run do
  if item.amount <= 0 then return .ordinary
  let some code := entry.hsRaw.code? | return .ordinary
  let (treatment, goods) : ProductVat × List Good := match code with
    | "23099093" => (.zeroRated, [.other, .food])
    | "49019910" => (.zeroRated, [.other, .books, .education])
    | "49019100" | "49030000" => (.zeroRated, [.other, .books, .education, .recreation])
    | "49052000" | "49059100" => (.zeroRated, [.other, .books, .education, .recreation])
    | "49059000" | "49059900" => (.mapRemainder, [.other, .books, .education, .recreation])
    | "96190010" => (.exempt, [.other, .health])
    | _ => (.ordinary, [])
  if treatment == .ordinary then return .ordinary
  if !goods.contains item.good || (MwGlobal.MwSub.ofText facts.sub != MwGlobal.MwSub.unstated && !(hsNormalize facts.sub).any (fun sub => code.startsWith sub)) then return .conflict
  if treatment == .mapRemainder then return treatment
  if year == 2025 && validDate facts.date.text && "2025-01-01" <= facts.date.text && facts.date.text <= "2025-03-31" then return treatment
  return .unread

def scheduledVatNotes (entity : CanonGlobal) : List String :=
  (consumptionC entity).zipIdx.filterMap fun ((item, facts, entry), index) =>
    match productVat entity.year item facts entry with
    | .unread => some s!"5111 Basket VAT: line {index + 1}, HS {entry.hsRaw}: classification for the supplied date is not verified; no VAT assessed for this item."
    | .conflict => some s!"5111 Basket VAT: line {index + 1}, HS {entry.hsRaw}: product classification facts are inconsistent or insufficient; no VAT assessed for this item."
    | .mapRemainder => some s!"5111 Basket VAT: line {index + 1}, HS {entry.hsRaw}: the map or chart is not identified as a printed book. The import tariff does not establish its domestic VAT treatment; no basket VAT assessed for this item."
    | _ => none

def scopedBasketVat (family : Family) (ordinaryVat : SpendX → Vat) : Family :=
  { family with run := fun args entity previous => Id.run do
      let lines := (consumptionC entity).map fun (item, facts, entry) => (productVat entity.year item facts entry, item, facts)
      let ordinary := family.run args entity previous
      if lines.all (fun (kind, _, _) => kind == .ordinary) then return ordinary
      let due := isum (lines.map fun (kind, item, facts) => if kind == .ordinary then (ordinaryVat facts).embedded item else 0)
      let has := fun kind => lines.any fun (found, _, _) => found == kind
      let evidence := (if has .zeroRated then "; zero-rated: VAT Act Second Schedule paras 36 (fish feed) and 37 (printed books), Act 5/2021 s. 5" else "") ++
        (if has .exempt then "; exempt: VAT Act First Schedule para 27 (sanitary towels and tampons), Act 7/2022 s. 10(e)" else "") ++
        (if has .unread || has .conflict || has .mapRemainder then "; excludes unassessed basket lines identified in unsupported" else "")
      return ordinary.map fun entry => if entry.isEvent .basket then { entry with due := due, gross := due, statute := entry.statute ++ evidence } else entry }

private def calendarRatesVat : Family :=
  { vat with run := fun args entity previous => Id.run do
      let lines := consumptionX entity
      let lateBasket := lines.any fun (_, facts) => decemberChange facts.date.text
      let lateSupplies := decemberChange ((entity.str? "date").getD "")
      let ordinary := vat.run args entity previous
      if !lateBasket && !lateSupplies then return ordinary
      return ordinary.map fun entry =>
        if lateBasket && entry.isEvent .basket then
          let due := isum (lines.map fun (item, facts) =>
            (if decemberChange facts.date.text then decemberVat else vatX).embedded item)
          charge .vat vatX.name entry.base id (fun _ => due) (eventTag := some .basket)
            (bearer := .consumer) (statute := rateCitation)
        else if lateSupplies && entry.isEvent .supplies then
          decemberVat.businessCharge entity.company rateCitation
        else entry }

def calendarVat : Family := scopedBasketVat calendarRatesVat (fun facts => if decemberChange facts.date.text then decemberVat else vatX)

private def decemberExcises : List R4.Exc := accises.map fun rule =>
  if rule.vatBp == vatX.standard then
    { rule with vatBp := decemberVat.standard, statute := rule.statute ++ "; " ++ rateCitation }
  else rule

private def outsideProductScope (facts : SpendX) (entry : CustomsX) (products : List String)
    (uniformHeading : Option String := none) : Bool :=
  let hs := entry.hsRaw.code?
  let codes := [hs, hsNormalize facts.sub].filterMap id
  (entry.hsRaw != TaxKernel.Global.HsIn.absent && hs.isNone) || !(products.any fun product =>
    (codes.any fun code => code.startsWith product || uniformHeading == some code) &&
    codes.all fun code => code.startsWith product || product.startsWith code)

private def unsupportedBeverage (item : Spend) (facts : SpendX) (entry : CustomsX) : Option String :=
  let scope : List String → String → Option String → Option String := fun products description heading =>
    if outsideProductScope facts entry products heading then some description else none
  match item.good with
  | .beer => scope ["22030090"] "beer: the model prices only malt beer under HS 2203.00.90" none
  | .wine => scope ["22042110"] "wine: the model prices only wine under HS 2204.21.10" none
  | .spirits => scope ["22083090", "22085099"] "spirits: the model prices only the lines identified as HS 2208.30.90 or 2208.50.99" none
  | .nonAlcoholic => scope ["22021011", "22021019", "22021021", "22021029"] "non-alcoholic drinks: the model prices only the listed sweetened or flavoured waters of HS 2202.10" (some "220210")
  | _ => none

private def exciseScopeNote (entity : CanonGlobal) (item : Spend) (facts : SpendX) (entry : CustomsX) (index : Nat) : Option String := do
  if let some description := unsupportedBeverage item facts entry then
    return s!"5121 Excise duty: line {index + 1}, {description} (Tariff Order, First Schedule Part III, chapter 22, column 10). This line is not identified as that product; excise is not modelled. No exemption is inferred."
  let product ← match item.good with
    | .petrol => some "27101219"
    | .diesel => some "27101299"
    | _ => none
  let line := ((TaxKernel.K.«consumption».arr entity.raw)[index]?).getD Lean.Json.null
  let supplied := (["hs", "sub", "exciseGood"].map fun key =>
    match line.getObjVal? key with
    | .error _ | .ok .null => ""
    | .ok (.str value) => if key != "hs" && value == item.good.name then "" else value
    | _ => if key == "hs" then ((line.getObjValAs? Nat key).toOption.map toString).getD "?" else "?").filter (· != "")
  guard (!supplied.isEmpty && !(supplied.any (fun value => hsNormalize value == some product) &&
    supplied.all (fun value => (hsNormalize value).any (fun code => product.startsWith code))))
  return s!"5121 Excise duty: line {index + 1}, {item.good.name}: supplied classification does not establish the ordinary fuel line HS {product} (Tariffs Order, First Schedule Part III, chapter 27, column 10). No fuel excise assessed."

def exciseScopeNotes (entity : CanonGlobal) : List String :=
  (consumptionC entity).zipIdx.filterMap fun ((item, facts, entry), index) =>
    exciseScopeNote entity item facts entry index

private def nonRegionalCommonwealthOrigins : List TaxKernel.Global.Iso3166 :=
  [TaxKernel.Global.Iso3166.AG, TaxKernel.Global.Iso3166.AU, TaxKernel.Global.Iso3166.BS, TaxKernel.Global.Iso3166.BD, TaxKernel.Global.Iso3166.BB, TaxKernel.Global.Iso3166.BZ, TaxKernel.Global.Iso3166.BN, TaxKernel.Global.Iso3166.CA, TaxKernel.Global.Iso3166.CY, TaxKernel.Global.Iso3166.DM, TaxKernel.Global.Iso3166.FJ, TaxKernel.Global.Iso3166.GD, TaxKernel.Global.Iso3166.GY, TaxKernel.Global.Iso3166.IN, TaxKernel.Global.Iso3166.JM, TaxKernel.Global.Iso3166.KI, TaxKernel.Global.Iso3166.MY, TaxKernel.Global.Iso3166.MV, TaxKernel.Global.Iso3166.MT, TaxKernel.Global.Iso3166.NR, TaxKernel.Global.Iso3166.NZ, TaxKernel.Global.Iso3166.PK, TaxKernel.Global.Iso3166.PG, TaxKernel.Global.Iso3166.KN, TaxKernel.Global.Iso3166.LC, TaxKernel.Global.Iso3166.VC, TaxKernel.Global.Iso3166.SG, TaxKernel.Global.Iso3166.SB, TaxKernel.Global.Iso3166.LK, TaxKernel.Global.Iso3166.TO, TaxKernel.Global.Iso3166.TT, TaxKernel.Global.Iso3166.TV, TaxKernel.Global.Iso3166.VU, TaxKernel.Global.Iso3166.WS]

private def nonOrdinaryProcedure (line : Lean.Json) : Bool :=
  (line.getObjVal? TaxKernel.K.«mwCustomsProcedure».name).isOk && TaxKernel.K.«mwCustomsProcedure».str line != "4000.000"

private def vehicleProcedure (entity : CanonGlobal) (facts : SpendX) (entry : CustomsX) (index : Nat) : Bool :=
  !tariff.isDomestic entry && (facts.imported || entry.origin != TaxKernel.Global.OriginIn.absent) &&
    (entry.hsRaw.code?).any (·.startsWith "8703") &&
    nonOrdinaryProcedure (((TaxKernel.K.«consumption».arr entity.raw)[index]?).getD Lean.Json.null)

private def vehicleImportExcise (entity : CanonGlobal) (item : Spend) (facts : SpendX)
    (entry : CustomsX) (index : Nat) : Option Charge := do
  guard (entity.year == 2025 && validDate facts.date.text && "2025-01-01" <= facts.date.text && facts.date.text <= "2025-03-31")
  guard (!vehicleProcedure entity facts entry index)
  guard (entry.customsValue > 0 && item.amount >= 0 && (item.good == .transport || item.good == .other))
  let code ← entry.hsRaw.code?
  let rate : Int ← match code with
    | "87032311" => some 15
    | "87032312" | "87032331" => some 45
    | "87032319" => some 75
    | "87032322" => some 60
    | "87032329" => some 90
    | "87032332" => some 70
    | "87032339" => some 100
    | _ => none
  guard (MwGlobal.MwSub.ofText facts.sub == MwGlobal.MwSub.unstated || (hsNormalize facts.sub).any (fun sub => code.startsWith sub))
  let line := ((TaxKernel.K.«consumption».arr entity.raw)[index]?).getD Lean.Json.null
  guard (TaxKernel.K.«imported».bool line true && ["transport", "other"].contains (TaxKernel.K.«good».str line "other"))
  let exciseClass := TaxKernel.K.«exciseGood».str line
  guard (exciseClass == "" || hsNormalize exciseClass == some code)
  guard (!(TaxKernel.K.«exciseExempt».bool line) && !(TaxKernel.K.«exciseTravellerPersonalUse».bool line))
  guard (entry.origin.isOneOf nonRegionalCommonwealthOrigins)
  let .due price duty _ := tariff.outcome entity item facts entry | none
  return charge .excise "Import excise on passenger motor vehicles" (price + duty) pos
    (fun base => divR .down (base * rate) 100) (event := s!"line {index + 1} ({item.good.name})") (bearer := .consumer)
    (statute := s!"Customs and Excise Act s. 82A; Tariffs Order para 3(1), Second Schedule Parts I and II para 2: import price includes customs duty, excluding excise and VAT. First Schedule Part III, HS {code}, column 10: {rate}%. FY 2024/25.")

def scopedExcise (rulesFor : SpendX → List R4.Exc) : Family :=
  { excise with run := fun _ entity _ =>
      let imported := strList entity.raw "importedGoods"
      (consumptionC entity).zipIdx.flatMap fun ((item, facts, entry), index) =>
        if (exciseScopeNote entity item facts entry index).isSome then [] else
          R4.exciseCharges (rulesFor facts) [item] imported ++ (vehicleImportExcise entity item facts entry index).toList }

def calendarExcise : Family :=
  scopedExcise fun facts => if decemberChange facts.date.text then decemberExcises else accises

private def amendedTariff : TariffRule :=
  { tariff with vatOf := some decemberVat, statute := tariff.statute ++
      "; VAT in the inferred import value: VAT Act s. 9, Act 37/2025 s. 2, 17.5% from 30 December 2025" }

private def nationalEntryDuty (entity : CanonGlobal) (item : Spend) (facts : SpendX) (entry : CustomsX) (index : Nat) : Option CustomsOutcome := do
  guard (entity.year == 2025 && !tariff.isDomestic entry && (facts.imported || entry.origin != TaxKernel.Global.OriginIn.absent))
  let code ← entry.hsRaw.code?
  guard (["84807100", "84807900", "25231000", "25232100", "25232900", "25233000", "25239000"].contains code)
  let line := ((TaxKernel.K.«consumption».arr entity.raw)[index]?).getD Lean.Json.null
  if !validDate facts.date.text || facts.date.text < "2025-01-01" || facts.date.text > "2025-03-31" then
    return .unknown s!"HS {code}: no dated national rate verified for this entry date"
  if nonOrdinaryProcedure line then
    return .unknown s!"HS {code}: the declared procedure is not identified as ordinary direct entry for home use (4000.000)"
  if ((line.getObjValAs? String "hs").isOk == false && (line.getObjValAs? Nat "hs").isOk == false) ||
      ((line.getObjVal? TaxKernel.K.«imported».name).isOk && (line.getObjValAs? Bool "imported").toOption != some true) ||
      item.good != .other || ((line.getObjVal? TaxKernel.K.«good».name).isOk && TaxKernel.K.«good».str line != "other") ||
      ((line.getObjVal? TaxKernel.K.«sub».name).isOk && !(line.getObjValAs? String "sub").isOk) ||
      (MwGlobal.MwSub.ofText facts.sub != MwGlobal.MwSub.unstated && !(hsNormalize facts.sub).any (fun sub => code.startsWith sub)) then
    return .unknown s!"HS {code}: inconsistent entry or product classification"
  if !entry.origin.isOneOf nonRegionalCommonwealthOrigins then
    return .unknown s!"HS {code}: duty column not established for this origin; no preference inferred"
  if entry.customsValue <= 0 || item.amount < 0 then
    return .unknown s!"HS {code}: a positive declared customs value for the import is required"
  return .due entry.customsValue (divR .down (entry.customsValue * 10) 100)
    s!"Customs and Excise Act ss. 82(c), 89; GN 30/2022 First Schedule Part II paras 1, 5(a)(ii) and 6, Part III HS {code}, column 6: 10% ad valorem; ordinary entry for home use, FY 2024/25."

private def calendarDutyOutcome (entity : CanonGlobal) (item : Spend) (facts : SpendX) (entry : CustomsX) (index : Nat) : String × CustomsOutcome :=
  if vehicleProcedure entity facts entry index then
    ("Customs import duty (Malawi Tariffs Order)", .unknown s!"HS {entry.hsRaw}: vehicle procedure not identified as ordinary direct entry for home use (4000.000); no customs amount or entitlement assessed") else
  if let some result := nationalEntryDuty entity item facts entry index then ("Customs import duty (Malawi Tariffs Order)", result) else
  let changed := entry.customsValue < 0 && (entity.year == 2026 || decemberChange facts.date.text) &&
    tariff.vatRate item.good != amendedTariff.vatRate item.good
  let tariffRule := if changed then amendedTariff else tariff
  (tariffRule.name, tariffRule.outcome entity item facts entry)

private def calendarDuty (entity : CanonGlobal) (item : Spend) (facts : SpendX) (entry : CustomsX) (index : Nat) : Option Charge :=
  match calendarDutyOutcome entity item facts entry index with
  | (name, .due base due reference) => some (charge tariff.oecd name base pos (fun _ => due)
      (event := s!"line {index + 1} ({item.good.name})") (level := tariff.level) (bearer := .consumer) (statute := reference))
  | _ => none

def calendarDutyNotes (entity : CanonGlobal) : List String :=
  (consumptionC entity).zipIdx.flatMap fun ((item, facts, entry), index) =>
    let ordinary := match calendarDutyOutcome entity item facts entry index with
      | (name, .unknown why) => [s!"{tariff.oecd.code} {name}: line {index + 1} ({item.good.name}): {why} (grade C)"]
      | _ => []
    if !tariff.isDomestic entry && (facts.imported || entry.origin != TaxKernel.Global.OriginIn.absent) && entry.hsRaw.code? == some "25232900" then
      ordinary ++ [s!"5120 Import surcharge: line {index + 1} ({item.good.name}), HS 2523.29.00: separate from ordinary customs duty; the applicable Surcharge Tariff and procedure for this entry are not established (Tariffs Order para 6, Fifth Schedule). No surcharge assessed."]
    else ordinary

def withCalendarCustoms (model : GlobalModel) : GlobalModel :=
  let customs := customsFamily [tariff]
  let datedFamily := { customs with run := fun _ entity _ =>
    (consumptionC entity).zipIdx.filterMap fun ((item, facts, entry), index) => calendarDuty entity item facts entry index }
  { model with families := model.families ++ [datedFamily], unsupported := fun args entity =>
      model.unsupported args entity ++ calendarDutyNotes entity }

def vehicleExciseNotes (entity : CanonGlobal) : List String :=
  if ((lineDate? entity).bind dateYear?).any (· != entity.year) then [] else
  (consumptionC entity).zipIdx.filterMap fun ((item, facts, entry), index) =>
    if vehicleProcedure entity facts entry index then
      some s!"5121 Import excise: line {index + 1}, HS {entry.hsRaw}: vehicle procedure not identified as ordinary direct entry for home use (4000.000); no import excise or entitlement assessed."
    else if !tariff.isDomestic entry && (facts.imported || entry.origin != TaxKernel.Global.OriginIn.absent) &&
        (entry.hsRaw.code?).any (·.startsWith "8703") && (vehicleImportExcise entity item facts entry index).isNone then
      some s!"5121 Import excise: line {index + 1}, HS {entry.hsRaw}: passenger vehicle import excise is not modelled (Customs and Excise Act s. 82A, Second Schedule Part II para 2); no exemption is inferred."
    else none

def calendarNotes (entity : CanonGlobal) : List String :=
  let hasScheduled := (consumptionC entity).any fun (item, facts, entry) => productVat entity.year item facts entry != .ordinary
  let prior := (consumptionNotes entity).map fun note =>
    if hasScheduled && note.startsWith "the First (exempt) and Second" then
      "Only selected VAT Schedule items are classified by exact product code and date. Other basket items retain the existing category treatment."
    else note
  let notes := prior ++ vehicleExciseNotes entity ++ exciseScopeNotes entity ++ scheduledVatNotes entity
  if !((consumptionX entity).any (fun (_, facts) => decemberChange facts.date.text)) then notes else
    notes.map fun note =>
      if note.startsWith "the 17.5 % rate applies only" then rateCitation
      else if note.startsWith "the First (exempt) and Second" then
        "The exempt and zero-rated schedules are not fully modelled. Apart from fuels, basket items use the standard rate in force on their stated date."
      else note

end MwGlobal
