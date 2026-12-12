import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NlGlobal.Box3OpeningAssets
open Lean TaxKernel TaxKernel.Global

/-- Wet IB2001 art5.2(1): "aan het begin van het kalenderjaar (peildatum)";
art5.3(1): "de waarde van de bezittingen verminderd met de waarde van de schulden";
art4.6(a): "voor ten minste 5% van het geplaatste kapitaal aandeelhouder".
The global annual asset value supplies that statutory valuation date. An explicit
valuationDate must equal January1 of the assessment year. Recognised listed
portfolio shares below5% enter the existing household Box3 balance; share-class,
family/deemed substantial interests and valuation qualification remain caller
facts. The existing canonical stake default is zero. National nlOtherAssets is
an authoritative complete balance, including explicit zero, so it takes priority.
This bridge covers one resident or the existing married two-adult household
profile; unrelated adults, companies, other asset classes and debt qualification
remain outside it. If any asset has an attached debt, an explicit complete nlDebts
is required before bridging; its legal qualification remains caller-supplied.
The asset flag nlBox3Excluded declares an item outside the taxable Box3 balance.
Existing nlDebts and actual-return proof retain their meaning.
Netherlands national; both2025/2026 official held dated text, original words,
full hashes and conditions: ownnl/X83_law.json, source URLs
https://wetten.overheid.nl/BWBR0011353/2025-07-19 and /2026-02-21.
No annual tax rate or allowance is changed. -/
def eligible (g : CanonGlobal) (a : Asset) (j : Json) : Bool :=
  let atOpening := match (j.getObjValAs? String "valuationDate").toOption with
    | none => true
    | some d => d == toString g.year ++ "-01-01"
  -- WetIB5.3: declared assets outside Box3 must not enter this balance.
  a.kind == .listedShares && TaxKernel.K.«stakeBp».int j < 500 && a.value >= 0 &&
    a.person < g.household.adults.length && atOpening && !TaxKernel.K.«nlBox3Excluded».bool j

/-- WetIB5.2/5.3: recognised opening portfolio balance, with national totals
and debt qualification supplied by the taxpayer taking priority. -/
def openingBalance (g : CanonGlobal) : Option Int :=
  if g.entity != .household || !(g.year == 2025 || g.year == 2026) ||
      !(g.household.adults.length == 1 ||
        (g.household.adults.length == 2 && g.household.married)) ||
      (g.household.raw.getObjVal? TaxKernel.K.«nlOtherAssets».name).toOption.isSome ||
      -- WetIB5.3(1),(3): attached debt does not determine the taxable debt balance.
      -- Original2025/2026 articles/hash: ownnlb/X83cf66ce_law.json.
      (g.assets.any (fun a => a.debt != 0) && (g.household.int? "nlDebts").isNone) then none else
  let rawAssets := (TaxKernel.K.«assets».arr g.raw).toList
  let selected := g.assets.zipIdx.filter fun p =>
    eligible g p.1 (rawAssets.getD p.2 Json.null)
  if selected.isEmpty then none else
  some (selected.foldl (fun total p => total + p.1.value) (0 : Int))

/-- Translate the declared annual portfolio values before the household model
and all its marginal charge layers run. WetIB5.2/5.3,2025/2026. -/
def normalizeLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
    match parseGlobal j with
    | .error _ => line
    | .ok g =>
      match openingBalance g with
      | none => line
      | some value =>
        (j.setObjVal! TaxKernel.K.«household».name
          (g.household.raw.setObjVal! TaxKernel.K.«nlOtherAssets».name (toJson value))).compress

end NlGlobal.Box3OpeningAssets
