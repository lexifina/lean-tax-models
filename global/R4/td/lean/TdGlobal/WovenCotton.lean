import TdGlobal.OutboundDividend

namespace TdGlobal.WovenCotton
open Lean TaxKernel TaxKernel.Global

private def headings : List (String × String) :=
  [("5208", "11 12 13 19 21 22 23 29 31 32 33 39 41 42 43 49 51 52 59"),
   ("5209", "11 12 19 21 22 29 31 32 39 41 42 43 49 51 52 59"),
   ("5210", "11 19 21 29 31 32 39 41 49 51 59"),
   ("5211", "11 12 19 20 31 32 39 41 42 43 49 51 52 59"),
   ("5212", "11 12 13 14 15 21 22 23 24 25")]

private def tariff (row : Json) :=
  let value := (row.getObjVal? "hs").toOption
  hsDigits ((value.bind (·.getStr?.toOption)).getD ((value.bind (·.getNat?.toOption)).map toString |>.getD ""))

def relevant (row : Json) : Bool :=
  let code := tariff row
  strField row "sub" == "wovenCottonFabric" || (!code.isEmpty && headings.any (fun entry => code.startsWith entry.1))

def lines (g : CanonGlobal) : Bool :=
  let company := (g.raw.getObjVal? "company").toOption.getD .null
  (arrField g.raw "consumption").any relevant || (g.entity == .company &&
    ((arrField company "sales").any relevant || (arrField company "inputs").any relevant))

def classify (year : Nat) (good : Good) (row : Json) (importDefault exported : Bool) : Option Good := do
  let eventYear ← EventYear.ofRow year row
  let val := fun key => (row.getObjVal? key).toOption
  let country := fun key => (strField row key).toUpper
  let code := tariff row
  guard (intField row "net" ≥ 0 && intField row "amount" ≥ 0)
  guard ([Good.other, .clothing].contains good && (val "good").all (fun item => item == .str "other" || item == .str "clothing"))
  guard ((val "sub").all (· == .str "wovenCottonFabric") && ((val "hs").isSome || strField row "sub" == "wovenCottonFabric"))
  if (val "hs").isSome then
    guard (headings.any fun (heading, suffixes) => code == heading || (suffixes.splitOn " ").any (fun suffix => code == heading ++ suffix))
  guard (["serviceKind", "customsProcedure"].all (fun key => (val key).isNone))
  guard (["saleCountry", "supplyCountry", "supplierCountry"].all (fun key => (val key).isNone || country key == "TD"))
  guard (["reverseCharge", "vatExempt"].all (fun key => (val key).all (· == .bool false)))
  guard ((val "export").all (· == .bool exported))
  let destination := country "destinationCountry"
  guard ((val "destinationCountry").isNone || (if exported then OutboundDividend.foreignState destination else destination == "TD"))
  guard ((val "transactionKind").all (· == .str (if exported then "exportSale" else "domesticSale")))
  let states := (["origin", "originCountry", "countryOfOrigin"].filter (fun key => (val key).isSome)).map country
  let localOrigin := states.contains "TD"
  guard (states.all (fun state => (state == "TD" || OutboundDividend.foreignState state) && states.head? == some state))
  guard ((val "imported").all (fun item => item.getBool?.isOk))
  let imported := boolField row "imported" importDefault
  guard (!(localOrigin && imported) && !(importDefault && !imported))
  guard (!(states.any OutboundDividend.foreignState && (val "imported") == some (.bool false)))
  guard (exported || eventYear == 2026 || localOrigin)
  return .clothing

end TdGlobal.WovenCotton
