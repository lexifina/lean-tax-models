import Compare.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # France: the 1.x model is `cmptax fr` (the Compare project around the pre-kernel FrTax model, vendored
unchanged); wrapped by the exe's own per-line function (`GlobalModel.ofLine`; DESIGN §4). -/

namespace FrGlobal
open TaxKernel TaxKernel.Global Lean

/-- Reporting allocation of existing ordinary income tax and CEHR, for both rule years.
CGI art. 28: "Le revenu net foncier est égal à la différence" between property
receipts and charges; rentalIncome already represents that net amount.
CGI arts. 197 and 200 A govern the existing scale and capital-income election.
The signed counterfactual preserves those computations and allocates the existing
CGI art. 223 sexies contribution on the same income scope. No liability or
election convention changes; CDHR and social levies remain separate.
Dated official copies, hashes and conditions: owners/FR/SOURCES.md and
owners/FR/CAPITAL_CEHR_SOURCES.md. -/
def reportedPit (compute : Compare.Canon → Compare.Out) (c : Compare.Canon) : Json :=
  let result := compute c
  if c.interest == 0 && c.dividends == 0 && c.rentalIncome == 0 then result.toJson
  else
    -- CGI art. 83: capital-income attribution uses wages already supplied as the taxable box 1AJ amount.
    let attributionCanon := { c with frWagesTaxable := true }
    let attributable := compute attributionCanon
    let without := compute { attributionCanon with interest := 0, dividends := 0, rentalIncome := 0 }
    let cehr := fun (out : Compare.Out) =>
      out.surtaxes.foldl (fun total entry => if entry.1 == "CEHR" then total + entry.2 else total) 0
    ({ result with detail := result.detail ++
      [("capitalIncomeTax", toJson (attributable.incomeTax - without.incomeTax)),
       ("capitalIncomeCehr", toJson (cehr attributable - cehr without))] } : Compare.Out).toJson

/-- Supplied annual AF resource bases for each payment month, January to December.
CSSR532-3: "L'année civile de référence est l'avant-dernière année précédant
la période de paiement"; R532-4 to R532-7 change the assessed resources during
the payment year. The supplied bases include those statutory adjustments; this
function does not infer them from current wages. CSSL521-1 and D521-1 govern
the existing monthly tariff and sliding complement. The dated tariff parameters
are unchanged. Full text, scope and verification limits: owners/FR/AF_RESOURCE_SOURCES.md.
R521-1 (1 March 2026): "18 ans", for children whose "quatorzième anniversaire
intervient à compter du 1er mars 2026". Age14 alone does not resolve that cohort;
the supplied-resource path is unassessed for that case in2026. -/
def withAfResourceBases (j : Json) (c : Compare.Canon) (bases : List Int)
    (monthAmount : Int → Int → Int → Int → Int) (original : Compare.Out) : Compare.Out :=
  if !(c.year == 2025 || c.year == 2026) ||
      (j.getObjVal? TaxKernel.K.«frAfResourceBasesByMonth».name).toOption.isNone then original else
  let kids := c.children.filter (fun x => x.age < 20)
  let n : Int := kids.length
  let at14 := (kids.filter (fun x => x.age == 14)).length
  let eldest := kids.foldl (fun a x => max a x.age) 0
  let unresolvedCohort := c.year == 2026 && n >= 2 && at14 > 0 &&
    !(n == 2 && at14 == 1 && eldest == 14)
  let supplied := (j.getObjValAs? (Array Int) "frAfResourceBasesByMonth").toOption
  let assessed := match supplied with
    | some xs => xs.size == 12 && !unresolvedCohort
    | none => false
  if !assessed then
    { original with
      benefits := 0,
      detail := original.detail.map (fun (key, value) =>
        (key, if ["afResources", "allocationsFamiliales", "crdsOnAllocations"].contains key then Json.null else value))
        ++ [("afAssessment", toJson "unassessed")],
      unsupported := original.unsupported ++
        ["AF unassessed: frAfResourceBasesByMonth requires twelve integer annual statutory resource bases, one for each payment month; age14 in2026 requires birth-cohort facts not represented by this path. The zero benefit placeholder is not a finding of no entitlement."] }
  else
    let resources := (supplied.getD #[]).toList
    let k0 : Int := (kids.filter (fun x => x.age >= 14)).length
    let k := if n == 2 && k0 > 0 then k0 - 1 else k0
    let cents := (resources.zip bases).foldl (fun sum rb => sum + monthAmount rb.2 rb.1 n k) 0
    let af := TaxKernel.divR .halfUp cents 100
    let crds := Compare.Fr.crdsOnBenefits af
    let uniform := resources.all (fun r => r == resources.headD 0)
    { original with
      benefits := af - crds,
      detail := original.detail.map (fun (key, value) =>
        (key, if key == "afResources" then (if uniform then toJson (resources.headD 0) else Json.null)
          else if key == "allocationsFamiliales" then toJson af
          else if key == "crdsOnAllocations" then toJson crds else value))
        ++ [("afResourceBasesByMonth", toJson resources), ("afAssessment", toJson "supplied monthly statutory bases")],
      unsupported := original.unsupported ++
        ["AF: supplied annual resource bases for January-December replace the current-year resource proxy; N-2 income inclusions, household attribution and applicable situation adjustments must already be reflected. Existing fixed annual child ages/eligibility and metropolitan tariff conventions remain; actual birth/entitlement dates, shared custody and other family benefits are not determined here."] }

/-- `cmptax fr`'s output line for one input line (`runOne "fr"`, with the options `cmptax` passes: "fr" first). -/
def pitLine (args : List String) (j : Json) : Json :=
  match Compare.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => reportedPit (fun h => withAfResourceBases j h
      (if args.contains "--june30" then Compare.Fr.bmafMonthsJune30 h.year else Compare.Fr.bmafMonths h.year)
      (fun b r n k => Compare.Fr.monthC (Compare.Fr.ceil1For h.year n) (Compare.Fr.ceil2For h.year n) b r n k)
      (Compare.Fr.out h ("fr" :: args))) c

/-- L057 (reviewer D16 2026-12-12): the CEHR surtax line of the 1.x output (kernel K10 `legacySurtaxId`, set by
`legacyCharges`); `pitCharges` picks it by this id, not by its tax text. -/
def cehrSurtaxId : ChargeId := legacySurtaxId "CEHR"

/-- Split the existing charge without changing its sum, bearer or OECD category. -/
def pitCharges (j : Json) : List Charge :=
  let component := TaxKernel.K.«capitalIncomeTax».int (j.getObjValD TaxKernel.K.«detail».name)
  let cehr := TaxKernel.K.«capitalIncomeCehr».int (j.getObjValD TaxKernel.K.«detail».name)
  if component == 0 && cehr == 0 then legacyCharges j else
    (legacyCharges j).map (fun c =>
      let allocated := if c.isId legacyIncomeTaxId then component else if c.isId cehrSurtaxId then cehr else 0
      if allocated == 0 then c else
        { c with base := c.base - allocated, relieved := c.relieved - allocated,
                 gross := c.gross - allocated, due := c.due - allocated })
    ++ (if component == 0 then [] else
        [flatCharge .pit "Income tax on investment and property income" component
          (event := "capital income")
          (statute := "CGI arts. 28, 197 and 200 A; reporting allocation of existing ordinary income tax")])
    ++ (if cehr == 0 then [] else
        [flatCharge .pit "High-income contribution on investment and property income" cehr
          (event := "capital income")
          (statute := "CGI art. 223 sexies; reporting allocation of existing CEHR; unchanged liability")])


-- provenance: property (L057 reviewer D16: pitCharges reads only the charges of legacyCharges, where the typed CEHR test selects exactly the line whose tax text is "CEHR": checked on a 1.x line with every surtax key of the FR 1.x models)
#guard let cs := legacyCharges (Json.mkObj [("incomeTax", (5 : Int)), ("localIncomeTax", (0 : Int)), ("employeeSocial", (4 : Int)),
    ("surtaxes", Json.mkObj [("CEHR", (1 : Int)), ("CDHR", (2 : Int)), ("PrelevementsSociauxCapital", (3 : Int))])])
  cs.all (fun c => c.isId cehrSurtaxId == (c.tax == "CEHR")) && (cs.filter (·.isId cehrSurtaxId)).length == 1

def base : GlobalModel :=
  { GlobalModel.ofLine "FR" "France" "EUR" 2025 pitLine with pitCharges := pitCharges }

/-- The 1.x income tax of a household (for stacking). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (pitLine args c.raw)

end FrGlobal
