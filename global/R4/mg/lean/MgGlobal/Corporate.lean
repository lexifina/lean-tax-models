import R4Common
import R4Common.K21
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Madagascar 2025: impôt sur les revenus of companies (1200) and withholding

Source: CGI suivant la LFI 2025 (`world/B08-central-africa-fr/mg/law/cdi_lfi2025.txt`).

* **IR** art. 01.01.14 I A: "Le taux de l'impôt est fixé à 20p.100. … le bénéfice imposable est arrondi au millier
  d'Ariary inférieur." Minimum: "En aucun cas, l'impôt calculé au titre d'un exercice ne peut être inférieur au minimum
  fixé ci-dessous: Ar 500 000, majoré de 1p.100 du chiffre d'affaires annuel hors taxe …, pour les personnes imposables
  exerçant des activités agricoles, artisanales, industrielles, minières, hôtelières, touristiques; Ar 1 000 000,
  majoré de 1p.100 … pour les autres entreprises" (petroleum companies 7 per mille, fuel retailers 1 per mille).
* **Déficits** art. 01.01.10 11°: "Ce report peut être effectué sur une période de 5 ans."
* **IRCM** art. 01.04.04: "les revenus imposables sont arrondis au millier d’Ariary inférieur" and "20p.100"
  (ordinary interest, arts. 01.04.02, 01.04.05 and 01.04.08; same rounding and rate in both annual editions).
* **Non-residents** art. 01.01.14 II: "il est appliqué un taux de 10p.100 … A. sur le montant des sommes payées à des
  personnes … qui ne possèdent pas d'installation fixe d'affaires à Madagasikara … en rémunération des prestations de
  services de toute nature …; B. sur les dividendes versés aux personnes non résidentes …; C. sur les redevances de
  toute nature, versées … aux personnes non-résidentes."
-/

namespace MgGlobal
open TaxKernel TaxKernel.Global

def ir : CorpRegime := { name := "Impôt sur les revenus (personnes morales)", sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem ir_valid : TaxKernel.Global.CorpRegime.wf ir = true := by decide

def minimumOf (co : Company) : R4.MinTax :=
  if co.flags.contains "petroleum" then { fixed := 1000000, bp := 70 }
  else if co.flags.contains "fuelRetail" then { bp := 10 }
  else if co.flags.contains "agriIndustryTourism" then { fixed := 500000, bp := 100 }
  else { fixed := 1000000, bp := 100 }

def retenues : Wht :=
  { name := "Retenue (non-résidents)",
    rules := [{ kind := .dividend, rateBp := 1000, statute := "CGI art. 01.01.14 II B (10 %)" },
              { kind := .interest, rateBp := 2000, statute := "CDI arts. 01.04.02, 01.04.04 and 01.04.08 (IRCM 20 %, taxable interest rounded down to Ar 1 000)" },
              { kind := .royalty, rateBp := 1000, statute := "CGI art. 01.01.14 II C (10 %)" },
              { kind := .services, rateBp := 1000, statute := "CGI art. 01.01.14 II A (10 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem retenues_valid : TaxKernel.Global.Wht.wf retenues = true := by decide

def serviceWithholdingExemption (year : Nat) (record : Lean.Json) : Option String :=
  let subtype := TaxKernel.K.«sub».str record
  let asset := TaxKernel.K.«assetKind».str record
  if subtype == "foreignSatelliteCommunication" then
    some s!"DGI CDI-LFI{year} art. 01.01.03(10°): remuneration for communications services supplied from abroad via satellite is exempt from IR."
  else if subtype == "carrierAssetServices" && (asset == "aircraft" || asset == "vessel") &&
      TaxKernel.K.«ownedByNationalMalagasyCarrier».bool record && TaxKernel.K.«performedAbroad».bool record &&
      TaxKernel.K.«unavailableInMadagascar».bool record then
    some s!"DGI CDI-LFI{year} art. 01.01.03(7°): services performed abroad on aircraft or vessels owned by a national Malagasy air or maritime carrier and unavailable locally are exempt from IR."
  else none

def withholdingCharges (g : CanonGlobal) : List Charge :=
  let company := g.raw.getObjVal? TaxKernel.K.«company».name |>.toOption |>.getD Lean.Json.null
  let records := TaxKernel.K.«paymentsAbroad».arr company
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let statute := if payment.kind == .services then
      serviceWithholdingExemption g.year (records[index]?.getD Lean.Json.null)
    else none
    match statute with
    | some citation =>
      let exemption := WhtRule.zero .services citation
      ({ retenues with rules := [exemption] } : Wht).chargeOf payment index
    | none =>
      let taxablePayment := if payment.kind == .interest then
        { payment with amount := (max 0 payment.amount / 1000) * 1000 }
        else payment
      retenues.chargeOf taxablePayment index

def corporate : Family :=
  { name := "1200 impôt sur les revenus", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [(R4.corpRule ir (minimumOf g.company) 1000).citCharge g
        "CGI art. 01.01.14 I A (20 %, base rounded down to Ar 1 000; minimum Ar 1 000 000 / 500 000 + 1 % of turnover)"]
      ++ withholdingCharges g }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if g.company.lossesForward ≠ 0 then ["CGI art. 01.01.10 11°: losses carry forward 5 years; their age is not an input"] else [])
  ++ ["CGI art. 01.01.14 I A: the Ar 500 000 minimum applies to agricultural, craft, industrial, mining, hotel and tourism activities (flag agriIndustryTourism)"]

-- 20 % of 100 000 999 Ar rounded down: 20 000 000; minimum 1 000 000 + 1 % of 500 M = 6 000 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax ir (minimumOf {}) { profit := 100000999, turnover := 500000000 } 1000 == 20000000
#guard R4.corpTax ir (minimumOf {}) { profit := 0, turnover := 500000000 } 1000 == 6000000
#guard R4.corpTax ir (minimumOf { flags := ["agriIndustryTourism"] }) { profit := 0, turnover := 500000000 } 1000 == 5500000


-- kernel 2.1 `CorpRule` gives the R4 figures (each minimum regime)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [([], 100000999, 500000000), ([], 0, 500000000), (["agriIndustryTourism"], 0, 500000000), (["petroleum"], 0, 900000000), (["fuelRetail"], 5000, 900000000)].all fun (f, p, t) => (R4.corpRule ir (minimumOf { flags := f }) 1000).tax 10000 { profit := p, turnover := t, flags := f } == R4.corpTax ir (minimumOf { flags := f }) { profit := p, turnover := t, flags := f } 1000

end MgGlobal
