import R4Common
import R4Common.K21
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import MgGlobal.ChargeIds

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

def ir : CorpRegime := { name := "Impôt sur les revenus (personnes morales)", chargeId := some MgGlobal.ChargeIds.ImpotSurLesRevenusPersonnesMorales, sched := Schedule.flat 2000 }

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

def corporate : Family := Family.withFamilyId (
  { name := "1200 impôt sur les revenus", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [(R4.corpRule ir (minimumOf g.company) 1000).citCharge g
        "CGI art. 01.01.14 I A (20 %, base rounded down to Ar 1 000; minimum Ar 1 000 000 / 500 000 + 1 % of turnover)"]
      ++ withholdingCharges g }) ⟨"MgGlobal.corporate"⟩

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

/-! Exact-value pins (law: DGI CDI-LFI2026 art. 01.01.14, held as `law/mg_cdi_lfi2025_dgi_20261127.txt`; the LFI 2026
`law/mg_lfi2026_loi2025-021_mef_20261127.txt` does not change these figures). -/
-- provenance: statute (art. 01.01.14 I A «Ar 1 000 000, majoré de 7p.1000» for petroleum: 1 000 000 + 987 654 321 × 0,7 % = 1 000 000 + 6 913 580,2 = 7 913 580)
#guard R4.corpTax ir (minimumOf { flags := ["petroleum"] }) { profit := 0, turnover := 987654321 } 1000 == 7913580
-- provenance: statute (art. 01.01.14 I A «1p.1000» for fuel retail, no fixed part: 987 654 321 × 0,1 % = 987 654,3 -> 987 654)
#guard R4.corpTax ir (minimumOf { flags := ["fuelRetail"] }) { profit := 0, turnover := 987654321 } 1000 == 987654
def coT (pays : List Payment) (profit : Int := 0) : CanonGlobal :=
  { id := "c", entity := .company, household := { id := "c" }, company := { profit := profit, turnover := 98765432, paymentsAbroad := pays } }
-- provenance: statute (art. 01.01.14 I A «20p.100», base rounded down to Ar 1 000: 12 345 678 -> 12 345 000 × 20 % = 2 469 000 > minimum 1 000 000 + 1 % × 98 765 432 = 1 987 654)
#guard (corporate.run [] (coT [] 12345678) []).map (·.due) == [2469000]
-- provenance: statute (art. 01.01.14 II B «taux de 10p.100 … sur les dividendes versés aux personnes non résidentes»: 1 234 567 × 10 % = 123 456,7 -> 123 456)
#guard (withholdingCharges (coT [{ kind := .dividend, amount := 1234567 }])).map (·.due) == [123456]
-- provenance: statute (art. 01.01.14 II C «sur les redevances de toute nature»: 1 234 567 × 10 % -> 123 456)
#guard (withholdingCharges (coT [{ kind := .royalty, amount := 1234567 }])).map (·.due) == [123456]
-- provenance: statute (art. 01.01.14 II A «prestations de services de toute nature»: 1 234 567 × 10 % -> 123 456)
#guard (withholdingCharges (coT [{ kind := .services, amount := 1234567 }])).map (·.due) == [123456]
-- provenance: statute (arts. 01.04.02, 01.04.08 IRCM 20 %, interest rounded down to Ar 1 000: 1 234 567 -> 1 234 000 × 20 % = 246 800)
#guard (withholdingCharges (coT [{ kind := .interest, amount := 1234567 }])).map (·.due) == [246800]

end MgGlobal
