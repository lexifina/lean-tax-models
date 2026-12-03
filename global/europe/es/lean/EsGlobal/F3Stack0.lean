import TaxKernel.Global2
import EsGlobal.Pit

/-!
# ES 0: Gains of individuals on shares and property (savings base) (1100), generated (2026-11-23)

Kind `brackets_on_base`, input `stack`.
2025: Gains of individuals on shares and property join the investment-income (savings) base, taxed by the combined state + regional savings scale 19 % to EUR 6,000, 21 % to 50,000, 23 % to 200,000, 27 % to 300,000 and 30 % above, the same in Deloitte Spain Highlights 2025 (updated January 2025) and 2026 (updated February 2026). The scale applies to the whole savings base (dividends and interest too), so a builder stacks gains on the household savings income. Main-home and over-65 exemptions are outside these sources and not in the params.
2026: Gains of individuals on shares and property join the investment-income (savings) base, taxed by the combined state + regional savings scale 19 % to EUR 6,000, 21 % to 50,000, 23 % to 200,000, 27 % to 300,000 and 30 % above, the same in Deloitte Spain Highlights 2025 (updated January 2025) and 2026 (updated February 2026). The scale applies to the whole savings base (dividends and interest too), so a builder stacks gains on the household savings income. Main-home and over-65 exemptions are outside these sources and not in the params.
Parameters:
* savings-base scale applied to gains of individuals (state + regional), EUR: stacked on the PIT (as stated) (2025) -> stacked on the PIT (as stated) (2026); LIRPF arts. 49, 66, 76 (savings base scale)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below state that each rule's charge equals the 1.x model's own income tax with the included amount less the tax without it (`pitDiff`, computed in Lean on the same PIT line), that the amount moves the 1.x tax, and the empty line.
-/

namespace EsGlobal.F3Stack0
open TaxKernel TaxKernel.Global

def name : String := "1100 Gains of individuals on shares and property (savings base) (F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def tax : String := "Gains of individuals on shares and property (savings base)"

def rules25 : List StackRule :=
  [{ name := "IRPF: ganancias patrimoniales (base del ahorro)", statute := "LIRPF (Ley 35/2006) arts. 33-37, 46 b, 49, 66 and the savings scale of the state and regional quotas; the 1.x model prices the savings base", gainKinds := [.realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .vehicle, .other], into := .capitalGains }]

def rules26 : List StackRule :=
  [{ name := "IRPF: ganancias patrimoniales (base del ahorro)", statute := "LIRPF (Ley 35/2006) arts. 33-37, 46 b, 49, 66 and the savings scale of the state and regional quotas; the 1.x model prices the savings base", gainKinds := [.realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .vehicle, .other], into := .capitalGains }]

/-- The 1.x income tax with `amt` added to the household field `f`, less without it (the stacked charge of an amount that is all included). -/
def pitDiff (m : GlobalModel) (g : CanonGlobal) (f : StackField) (amt : Int) : Int :=
  jsonIncomeTax (bookedPit m [] (f.addTo (m.route g) 0 amt)) - jsonIncomeTax (bookedPit m [] (m.route g))

def famOf (m : GlobalModel) (rs : List StackRule) : Family := stackRuleFamily (bookedPit m) m.route rs name
private def valuedSale? (global : CanonGlobal) (kind : AssetKind) (confirmation : String)
    (minimum : Lean.Json → Option Int) : Option CanonGlobal := do
  let [sale] := global.disposals | none
  let [record] := (arrField global.raw "disposals").toList | none
  let [adult] := (arrField global.household.raw "adults").toList | none
  guard (global.entity == .household && sale.kind == kind && !sale.mainHome && sale.person == 0)
  guard ((adult.getObjValAs? Bool "taxResident").toOption == some true &&
    !boolField adult "inboundRegimeElected" && !boolField adult "impatriateRegime")
  guard (boolField record confirmation && !boolField record "donatedToCharity" &&
    !boolField record "fundTransfer" && sale.proceeds > 0 && sale.cost ≥ 0 && sale.costs ≥ 0) -- LIRPF art. 35.1: the acquisition value may be nil (shares subscribed at no cost)
  let market ← minimum record
  guard (market > 0)
  let valued := { sale with proceeds := max sale.proceeds market } -- LIRPF arts. 35.2, 37.1(a): normal market value for property; disposal-date regulated-market quotation for shares.
  guard (valued.gain ≥ 0)
  return { global with disposals := [valued] }

def ordinaryProperty? (global : CanonGlobal) : Option CanonGlobal :=
  valuedSale? global .realEstate "esArt35OrdinaryTaxableSaleConfirmed" fun record =>
    (record.getObjValAs? Int "marketValueAtDisposal").toOption

/-- Fully taxable onerous equity sale on an art. 37.1(a) regulated market. The quote is the total for the lot
on the transfer date, not a unit price; the acquisition basis includes art. 37.2 FIFO where applicable.
The confirmation excludes special relief, subscription rights, bonus shares, related parties and loss offsets. -/
def quotedShares? (global : CanonGlobal) : Option CanonGlobal := do
  let [record] := (arrField global.raw "disposals").toList | none
  guard ((global.year == 2025 || global.year == 2026) && boolField record "listed" &&
    !boolField record "buyerConnected" && !boolField record "qualifies_under_art94_1a" &&
    (record.getObjValAs? String "acquiredBy").toOption.getD "purchase" == "purchase")
  valuedSale? global .listedShares "esArt37RegulatedEquitySaleConfirmed" fun item =>
    (item.getObjValAs? Int "esArt37DisposalDateQuotation").toOption -- LIRPF art. 37.1(a): «por el precio pactado cuando sea superior a la cotización».

private def unlistedValue? (record : Lean.Json) : Option Int := do
  guard ((record.getObjValAs? Bool "listed").toOption == some false && !boolField record "buyerConnected" &&
    !boolField record "qualifies_under_art94_1a" && (record.getObjValAs? String "acquiredBy").toOption.getD "purchase" == "purchase")
  let price ← (record.getObjValAs? Int "proceeds").toOption
  let _ ← (record.getObjValAs? Int "cost").toOption
  let _ ← (record.getObjValAs? Int "costs").toOption
  let proven ← (record.getObjValAs? Bool "esArt37IndependentPriceProven").toOption
  if proven then return price -- LIRPF art. 37.1(b): «Salvo prueba de que el importe efectivamente satisfecho ...».
  let equity ← (record.getObjValAs? Int "esArt37NetEquityForLot").toOption
  let [first, second, third] := (← (record.getObjValAs? (List Int) "esArt37ThreeClosedResultsForLot").toOption) | none
  let scaled := max (3 * max price equity) (5 * (first + second + third)) -- LIRPF art. 37.1(b): «capitalizar al tipo del 20 por ciento el promedio ... de los tres ejercicios sociales cerrados».
  guard (scaled % 3 == 0)
  return scaled / 3

def unlistedShares? (global : CanonGlobal) : Option CanonGlobal := do
  guard (global.year == 2025 || global.year == 2026)
  valuedSale? global .unlistedShares "esArt37OrdinaryUnlistedEquitySaleConfirmed" unlistedValue? -- LIRPF art. 37.1(b): onerous transfer of ordinary equity outside regulated markets.

def ordinaryDebtRules : List StackRule :=
  [{ name := "IRPF: rendimiento de la transmisión de valores de deuda",
     statute := "LIRPF arts. 25.2(b), 46(a) and 49.1(a): transfer income on an unrelated issuer's debt; documented incidental costs",
     gainKinds := [.bonds], into := .interest }]

private def onlyDebtFields (record : Lean.Json) (allowed : List String) : Bool :=
  match record with
  | .obj fields => fields.toList.all fun (key, _) => allowed.contains key
  | _ => false

def debtWithinMinimum? (global : CanonGlobal) (expense minimum : Int) : Option Charge := do
  let hh := global.household.raw
  let [adult] := (arrField hh "adults").toList | none
  let [sale] := (arrField global.raw "disposals").toList | none
  guard (global.entity == .household && onlyDebtFields global.raw ["schema", "country", "year", "entity", "household", "disposals", "id"] &&
    onlyDebtFields hh ["id", "year", "adults", "married", "children", "interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"] &&
    onlyDebtFields adult ["age", "wages", "pension", "selfEmployment", "taxResident"] &&
    onlyDebtFields sale ["kind", "proceeds", "cost", "costs", "listed", "heldMonths", "acquiredYear"])
  guard (hh.getObjValD "married" == Lean.Json.bool false && hh.getObjValD "children" == Lean.Json.arr #[] &&
    (!(adult.getObjVal? "taxResident").isOk || adult.getObjValD "taxResident" == Lean.Json.bool true) &&
    (adult.getObjValAs? Nat "age").toOption.any (fun age => 18 ≤ age && age < 65) &&
    (sale.getObjValAs? String "kind").toOption == some "bonds")
  let neutral := fun (record : Lean.Json) (key : String) => !(record.getObjVal? key).isOk || ESTax.optionalCentsField record key == some 0
  guard (["pension", "selfEmployment"].all (neutral adult) &&
    ["interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"].all (neutral hh))
  let wage ← ESTax.optionalCentsField adult "wages"
  let proceeds ← (sale.getObjValAs? Int "proceeds").toOption
  let cost ← (sale.getObjValAs? Int "cost").toOption
  let fees ← (sale.getObjValAs? Int "costs").toOption
  guard (wage ≥ 0 && cost > 0 && fees ≥ 0 && proceeds ≥ cost + fees &&
    pos (wage - expense) + 100 * (proceeds - cost) ≤ minimum) -- Arts. 19.2(f), 25.2(b), 56.2: even the yield before incidental costs fits in the remaining minimum.
  return flatCharge .pit "IRPF: rendimiento de la transmisión de valores de deuda" 0 (event := "disposal 1 (bonds)")
    (statute := "LIRPF arts. 19.2(f), 25.2(b), 56.2, 57.1, 66 and 76; Madrid DLeg 1/2010 art. 2(a): even before relief for documented fees the ordinary resident's bases do not exceed either personal minimum")

def ordinaryDebt? (global : CanonGlobal) : Option CanonGlobal := do
  let [sale] := global.disposals | none
  let [record] := (arrField global.raw "disposals").toList | none
  let [adult] := (arrField global.household.raw "adults").toList | none
  guard ((global.year == 2025 || global.year == 2026) && global.entity == .household && global.incomes.isEmpty &&
    sale.kind == .bonds && sale.person == 0 && (adult.getObjValAs? Bool "taxResident").toOption == some true &&
    !boolField adult "inboundRegimeElected" && !boolField adult "impatriateRegime")
  guard (boolField record "esArt25OrdinaryDebtTransferConfirmed" && !boolField record "issuerRelated" &&
    !boolField record "buyerConnected" && !boolField record "fundTransfer" && !boolField record "donatedToCharity" &&
    (record.getObjValAs? String "acquiredBy").toOption.getD "purchase" == "purchase")
  guard (["interest", "dividends", "capitalGains"].all fun key =>
    (global.household.raw.getObjVal? key).isOk == false ||
      (ESTax.optionalCentsField global.household.raw key).any (· ≥ 0))
  let price ← (record.getObjValAs? Int "proceeds").toOption
  let cost ← (record.getObjValAs? Int "cost").toOption
  let expenses ← (record.getObjValAs? Int "costs").toOption
  let documented ← (record.getObjValAs? Int "esArt25DocumentedIncidentalCosts").toOption
  guard (price > 0 && cost > 0 && documented ≥ 0 && documented ≤ expenses && price ≥ cost + documented)
  return { global with disposals := [{sale with costs := documented}] } -- LIRPF art. 25.2(b): «Los gastos accesorios ... en tanto se justifiquen adecuadamente».

def family25 (m : GlobalModel) : Family :=
  let family := famOf m rules25
  { family with run := fun args global previous =>
      if let some entry := debtWithinMinimum? global ESTax.otrosGastos (min ESTax.minContribuyente ESTax.yp2025.minContribuyenteMad) then [entry] else
      match ordinaryDebt? global with
      | some valued => (famOf m ordinaryDebtRules).run args valued previous
      | none => family.run args ((ordinaryProperty? global <|> quotedShares? global <|> unlistedShares? global).getD global) previous }
def family26 (m : GlobalModel) : Family := famOf m rules26

def reasonOf (k : AssetKind) : String :=
  match k with
  | .home => "the principal-home exemptions (over 65, reinvestment) are not in the research"
  | .deposits => "a deposit is not a transmission with a gain"
  | .pensionFund => "pension payouts are work income, not a gain"
  | _ => "no rule of this family takes this kind of asset"

/-- Disposals of a kind no rule takes: listed, never charged 0. -/
def kindNotes (rs : List StackRule) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.disposals.zipIdx.filter fun (d, _) => !(rs.any fun r => r.gainKinds.contains d.kind)).map fun (d, i) =>
    "1100 " ++ tax ++ ": disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): " ++ reasonOf d.kind ++ " (not computed, incomplete)"

def notes25 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if let some valued := ordinaryDebt? g then stackUnknown m.pit m.route ordinaryDebtRules args valued
  else stackUnknown m.pit m.route rules25 args g ++ kindNotes rules25 g
def notes26 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  stackUnknown m.pit m.route rules26 args g ++ kindNotes rules26 g

#guard isum (dues (famOf (base) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")) == pitDiff (base) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}") .capitalGains 60000
#guard 0 < pitDiff (base) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}") .capitalGains 60000
#guard (dues (famOf (base) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":10000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")).all (· == 0)
#guard isum (dues (famOf (base) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")) == 12680
#guard isum (dues (famOf (base) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":420000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")) == 101880
#guard dues (family25 (base)) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (family25 (base)).name == name
#guard (notes25 (base) [] (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end EsGlobal.F3Stack0
