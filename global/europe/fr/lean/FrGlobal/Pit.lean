import Compare.Legacy
import TaxKernel.Global

/-! # France: the 1.x model is `cmptax fr` (the Compare project around the pre-kernel FrTax model, vendored
unchanged); wrapped by the exe's own per-line function (`GlobalModel.ofLine`; DESIGN §4). -/

namespace FrGlobal
open TaxKernel TaxKernel.Global Lean

/-- Reporting allocation of existing ordinary income tax, for both rule years.
CGI art. 28: "Le revenu net foncier est égal à la différence" between property
receipts and charges; rentalIncome already represents that net amount.
CGI arts. 197 and 200 A govern the existing scale and capital-income election.
The signed counterfactual preserves those computations and all surtaxes; it
does not establish a separate statutory levy or change the election convention.
Dated official copies, hashes and conditions: owners/FR/SOURCES.md. -/
def reportedPit (compute : Compare.Canon → Compare.Out) (c : Compare.Canon) : Json :=
  let result := compute c
  if c.interest == 0 && c.dividends == 0 && c.rentalIncome == 0 then result.toJson
  else
    let without := compute { c with interest := 0, dividends := 0, rentalIncome := 0 }
    ({ result with detail := result.detail ++
      [("capitalIncomeTax", toJson (result.incomeTax - without.incomeTax))] } : Compare.Out).toJson

/-- `cmptax fr`'s output line for one input line (`runOne "fr"`, with the options `cmptax` passes: "fr" first). -/
def pitLine (args : List String) (j : Json) : Json :=
  match Compare.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => reportedPit (fun h => Compare.Fr.out h ("fr" :: args)) c

/-- Split the existing charge without changing its sum, bearer or OECD category. -/
def pitCharges (j : Json) : List Charge :=
  let component := intField (j.getObjValD "detail") "capitalIncomeTax"
  if component == 0 then legacyCharges j else
    (legacyCharges j).map (fun c =>
      if c.tax == "incomeTax" then
        { c with base := c.base - component, relieved := c.relieved - component, gross := c.gross - component, due := c.due - component }
      else c)
    ++ [flatCharge .pit "Income tax on investment and property income" component
          (event := "capital income")
          (statute := "CGI arts. 28, 197 and 200 A; reporting allocation of existing ordinary income tax")]

def base : GlobalModel :=
  { GlobalModel.ofLine "FR" "France" "EUR" "2025" pitLine with pitCharges := pitCharges }

/-- The 1.x income tax of a household (for stacking). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (pitLine args c.raw)

end FrGlobal
