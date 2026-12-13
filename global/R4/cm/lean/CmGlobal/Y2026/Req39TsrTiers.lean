import CmGlobal.Model
import CmGlobal.Y2026.Lf2026
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cameroon 2026: Special Tax on Income (TSR) — 15 % general, 10 % average, 3 % reduced tiers, exemptions, and base rules (CGI 2026 arts. 225, 225 ter, 227 & Livre II arts. C 82, C 83)

Model fix mfx39 for tax year 2026 only (wired into `CmGlobal.Y2026.plan`).

## Official source
* Code Général des Impôts — Édition Officielle 2026 (Direction Générale des Impôts, French text, updated to 1 January 2026,
  incorporates LF 2026).
  URL: `https://impots.cm/sites/default/files/documents/code%20general%20des%20impots%202026%20site%20dgi%20version%20francaise.pdf`
  Held copy: `exchange/law/CM/CM_CGI_2026.pdf`
  SHA-256: `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`

## Verbatim statutory provisions (CGI 2026, French official edition)
* **Art. 225 (1)** (pp. 100–101): « Sous réserve des conventions fiscales internationales, il est institué une taxe
  spéciale sur les revenus servis aux personnes morales ou physiques domiciliées hors du Cameroun, par des entreprises ou
  établissements situés au Cameroun, l’État ou les collectivités territoriales décentralisées au titre : ...
  - des sommes versées dans le cadre de la commande publique dont les adjudicataires ne sont pas domiciliés au Cameroun,
    à l’exception de celle relative aux médicaments et consommables médicaux ; ...
  - des sommes versées aux entreprises étrangères qui effectuent des travaux de forage, de recherche ou d’assistance pour
    le compte des compagnies pétrolières et en général, des prestations ponctuelles de toute nature, lorsque ces
    entreprises renoncent à l’imposition d’après la déclaration, conformément aux dispositions de l’article 18 du présent
    Code. Dans ce cas, elles doivent obtenir au préalable l’autorisation du Directeur Général des Impôts ;
  - des sommes versées à l’étranger pour la fourniture de l’accès aux prestations audiovisuelles à contenu numérique ;
  - des rémunérations payées au titre de l’assistance, de la location d’équipement, du matériel et de toutes prestations
    de services rendues aux compagnies pétrolières y compris pendant les phases de recherche et de développement ;
  - d’une manière générale, des sommes versées à l’étranger, en rémunération des prestations de toute nature fournies ou
    utilisées au Cameroun. »
* **Art. 225 (2)** (p. 101): « Sont exonérées de la Taxe Spéciale sur le Revenu (TSR), les rémunérations payées par les
  entreprises titulaires d’un contrat pétrolier et leurs sous-traitants, au titre de l’assistance, de la location
  d’équipements, du matériel et de toutes prestations de services qui leur sont rendues par des prestataires étrangers,
  pendant les phases de recherche et de développement, à condition que ces prestataires :
  - ne disposent pas d’un établissement stable au Cameroun ;
  - fournissent ces prestations à prix coûtant. »
* **Art. 225 (3)** (p. 101): « Les entreprises titulaires d’un contrat pétrolier et leurs sous-traitants qui ne remplissent
  pas les conditions visées à l’alinéa 2 ci-dessus peuvent opter pour le taux réduit de la Taxe Spéciale sur le Revenu
  visé à l’article 225 ter ci-dessous, pendant les phases de recherche et de développement. »
* **Art. 225 ter (1)–(2)** (pp. 101–102):
  - « (1) Sous réserve des conventions fiscales internationales, les taux de la taxe spéciale sur les revenus sont fixés
    ainsi qu’il suit : taux général : 15% ; taux moyen : 10% ; taux réduit : 3% » (4th indent « supprimé »).
  - « (2) Le taux général s’applique à toutes les rémunérations soumises à cet impôt. »
  - « Le taux moyen s’applique aux rémunérations des prestations matérielles ponctuelles versées aux entreprises non
    domiciliées ayant renoncé à l’imposition d’après la déclaration. »
  - « Le taux réduit s’applique :
    - aux rémunérations dans le cadre de la commande publique dont les adjudicataires ne sont pas domiciliés au Cameroun ;
    - aux rémunérations versées à l’étranger pour la fourniture de l’accès aux prestations audiovisuelles à contenu
      numérique ;
    - aux rémunérations des prestations de toutes natures fournies aux compagnies pétrolières lors des phases de recherche
      et de développement ;
    - aux rémunérations versées par les sociétés de transport maritime de droit camerounais pour la location et
      l’affrètement des navires, la location d’espaces sur les navires étrangers et au titre des commissions servies aux
      agents portuaires à l’étranger ;
    - aux commissions versées aux entreprises de transfert de fonds situées à l’étranger, déduction faite de la quote-part
      due aux partenaires locaux. »
* **Art. 227** (p. 102): Gross amount TSR-inclusive; when acquiring goods involving supplier installation, commissioning,
  or operationalization without separated pricing documentation, the taxable service base is fixed at 25 % of goods value
  (« la base de la taxe est forfaitairement fixée à 25 % de la valeur des biens »).
* **Livre II, arts. C 82 & C 83 (2)–(3)** (p. 381): Communal additional centimes (CAC) on TSR = « cinq pour cent (5 %) du
  principal ... de la taxe spéciale sur le revenu »; CAC « suivent le sort des éléments qui leur servent de base ».
  Effective rates including CAC: 15.75 % (general), 10.50 % (average), 3.15 % (reduced), 0 % (exempt/excluded).

## Conditions matrix
| Condition | Status |
|---|---|
| Payment abroad for royalties or services (`paymentsAbroad[i].kind ∈ {"royalty", "services"}`) | Modelled |
| Recipient type (`toCompany`: 1200 CIT vs 1100 PIT withholding heading) | Modelled |
| General 15 % tier (default when no category/tier supplied) | Modelled |
| Average 10 % tier: `tsrCategory = "occasional_material_services"` + `waivedDeclarationTaxation` (art. 18) + `dgiAuthorization` (art. 225(1) 8th indent) | Input flags (fallback to 15 % + note if unmet) |
| Reduced 3 % tier: `tsrCategory ∈ {"public_procurement", "digital_audiovisual", "petroleum_rd", "maritime_shipping", "money_transfer_commissions"}` | Input flag + category conditions |
| Art. 225(1) public procurement exclusion for medicines & medical consumables (`medicinesOrMedicalConsumables`) | Input flag (0 % excluded) |
| Art. 225(2) petroleum R&D 0 % exemption (`atCost` = true, `hasPermanentEstablishment` = false) vs art. 225(3) / 225 ter(2) 3 % | Input flags |
| Art. 225 ter(2) 4th indent Cameroonian-law shipping company payer (`cameroonianShippingCompany`, default true for category) | Input flag (fallback to 15 % if false) |
| Art. 225 ter(2) 5th indent deduction of local partner share (`localPartnerShare`) on money transfer commissions | Input field |
| Art. 227 deemed 25 % service base on bundled goods + installation (`bundledGoodsValue`, `hasSeparatedServiceDocumentation`) | Input fields |
| Backwards-compatible `tsrTier` (`"general"` / `"average"` / `"reduced"` / `"exempt"`) when `tsrCategory` omitted | Input flag (with note) |
| Bilateral tax treaty rate caps (`Sous réserve des conventions fiscales internationales`, `destCountry`) | Not modelled (domestic CGI rate applied) |
| Expense deductibility / deemed profit distribution recharacterisation (art. 226) | Not modelled |

## Input keys (all optional, on each element of `company.paymentsAbroad`)
* `tsrCategory` (String): `"general"` | `"occasional_material_services"` | `"public_procurement"` |
  `"digital_audiovisual"` | `"petroleum_rd"` | `"maritime_shipping"` | `"money_transfer_commissions"`.
* `tsrTier` (String, backwards-compatible fallback if `tsrCategory` absent): `"general"` | `"average"` | `"reduced"` | `"exempt"`.
* `waivedDeclarationTaxation` (Bool): art. 18 declaration waiver (required for 10 % `occasional_material_services`).
* `dgiAuthorization` (Bool): prior DGI authorization under art. 225(1) 8th indent (required for 10 % `occasional_material_services`).
* `medicinesOrMedicalConsumables` (Bool): art. 225(1) exclusion for `public_procurement` (0 %).
* `atCost` (Bool): art. 225(2) at-cost condition (`à prix coûtant`) for `petroleum_rd`.
* `hasPermanentEstablishment` (Bool, default `false`): art. 225(2) no-PE condition for `petroleum_rd`.
* `cameroonianShippingCompany` (Bool, default `true` for `maritime_shipping`): art. 225 ter(2) 4th indent payer qualification.
* `localPartnerShare` (Int, default `0`): art. 225 ter(2) 5th indent local partner share deducted for `money_transfer_commissions`.
* `bundledGoodsValue` (Int, default `0`) and `hasSeparatedServiceDocumentation` (Bool, default `false`): art. 227 25 % deemed base.
-/

namespace CmGlobal.Y2026.Req39TsrTiers
open TaxKernel TaxKernel.Global

structure TsrEval where
  grossBase : Int
  taxableBase : Int
  rateBp : Int
  statute : String
  cacStatute : String
  note? : Option String := none
  deriving Repr, BEq

def hasKey (j : Lean.Json) (k : String) : Bool :=
  CmGlobal.Y2026.Lf2026.has j k

/-- Compute (grossBase, taxableBase, baseStatuteSuffix) under CGI 2026 arts. 227 and 225 ter (2). -/
def computeBase (p : Payment) (j : Lean.Json) (cat : String) : Int × Int × String :=
  let bundled := pos (TaxKernel.K.«bundledGoodsValue».int j)
  let sepDoc := TaxKernel.K.«hasSeparatedServiceDocumentation».bool j
  if bundled > 0 && !sepDoc then
    let deemed := divR .down (2500 * bundled) BP
    (bundled, deemed, "; CGI 2026 art. 227 : base forfaitaire de 25 % de la valeur des biens (absence de pièces justificatives isolant la valeur des prestations)")
  else
    let gross := pos p.amount
    if cat == "money_transfer_commissions" then
      let share := pos (TaxKernel.K.«localPartnerShare».int j)
      let net := pos (gross - share)
      let suffix := if share > 0 then "; déduction faite de la quote-part due aux partenaires locaux (art. 225 ter (2))" else ""
      (gross, net, suffix)
    else
      (gross, gross, "")

def cacStatuteFor (rateBp : Int) : String :=
  if rateBp == 0 then
    "CGI 2026 Livre II arts. C 82, C 83 (2)-(3) : 5 % du principal de la TSR (les CAC suivent le sort de la taxe de base : 0 %)"
  else if rateBp == 300 then
    "CGI 2026 Livre II arts. C 82, C 83 (2)-(3) : 5 % du principal de la TSR (taux réduit 3 % -> 0,15 % CAC, total 3,15 %)"
  else if rateBp == 1000 then
    "CGI 2026 Livre II arts. C 82, C 83 (2)-(3) : 5 % du principal de la TSR (taux moyen 10 % -> 0,50 % CAC, total 10,50 %)"
  else
    "CGI 2026 Livre II arts. C 82, C 83 (2)-(3) : 5 % du principal de la TSR (taux général 15 % -> 0,75 % CAC, total 15,75 %)"

/-- Resolve statutory TSR base, rate (basis points), citation, and any condition/input note for payment `i`. -/
def evalPayment (i : Nat) (p : Payment) (j : Lean.Json) : TsrEval :=
  let cat := TaxKernel.K.«tsrCategory».str j
  let tier := TaxKernel.K.«tsrTier».str j
  let (grossBase, taxableBase, baseSuffix) := computeBase p j cat
  let mk (rateBp : Int) (st : String) (note? : Option String := none) : TsrEval :=
    { grossBase, taxableBase, rateBp, statute := st ++ baseSuffix, cacStatute := cacStatuteFor rateBp, note? }
  if cat != "" then
    match cat with
    | "general" =>
      mk 1500 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux général 15 %"
    | "occasional_material_services" =>
      let waived := TaxKernel.K.«waivedDeclarationTaxation».bool j
      let auth := TaxKernel.K.«dgiAuthorization».bool j
      if waived && auth then
        mk 1000 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux moyen 10 % (prestations matérielles ponctuelles versées aux entreprises non domiciliées ayant renoncé à l'imposition d'après la déclaration art. 18 avec autorisation préalable du DGI)"
      else
        mk 1500 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux général 15 % (conditions du taux moyen 10 % non réunies : renonciation art. 18 et autorisation préalable du DGI requises)"
          (some s!"1200 TSR payment {i + 1} ({p.kind.name}): tsrCategory 'occasional_material_services' fell back to 15 % general rate because waivedDeclarationTaxation and dgiAuthorization (CGI 2026 arts. 18, 225 (1), 225 ter (2)) were not both true")
    | "public_procurement" =>
      if TaxKernel.K.«medicinesOrMedicalConsumables».bool j then
        mk 0 "CGI 2026 art. 225 (1) : commande publique relative aux médicaments et consommables médicaux exclue de la TSR (0 %)"
      else
        mk 300 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux réduit 3 % (commande publique dont les adjudicataires ne sont pas domiciliés au Cameroun)"
    | "digital_audiovisual" =>
      mk 300 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux réduit 3 % (fourniture de l'accès aux prestations audiovisuelles à contenu numérique)"
    | "petroleum_rd" =>
      let atCost := TaxKernel.K.«atCost».bool j
      let hasPe := TaxKernel.K.«hasPermanentEstablishment».bool j
      if atCost && !hasPe then
        mk 0 "CGI 2026 art. 225 (2) : exonération TSR (0 %) des prestations de recherche et développement aux compagnies pétrolières fournies à prix coûtant par des prestataires étrangers sans établissement stable au Cameroun"
      else
        mk 300 "CGI 2026 arts. 225 (1), 225 (3), 225 ter (1)-(2) : taux réduit 3 % (prestations de toutes natures fournies aux compagnies pétrolières lors des phases de recherche et de développement)"
    | "maritime_shipping" =>
      let cmShip := if hasKey j TaxKernel.K.«cameroonianShippingCompany».name then TaxKernel.K.«cameroonianShippingCompany».bool j else true
      if cmShip then
        mk 300 "CGI 2026 art. 225 ter (1)-(2) : taux réduit 3 % (sociétés de transport maritime de droit camerounais : location et affrètement de navires, location d'espaces, commissions d'agents portuaires à l'étranger)"
      else
        mk 1500 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux général 15 % (condition de société de transport maritime de droit camerounais non remplie)"
          (some s!"1200 TSR payment {i + 1} ({p.kind.name}): tsrCategory 'maritime_shipping' fell back to 15 % general rate because cameroonianShippingCompany is false (CGI 2026 art. 225 ter (2))")
    | "money_transfer_commissions" =>
      mk 300 "CGI 2026 art. 225 ter (1)-(2) : taux réduit 3 % (commissions versées aux entreprises de transfert de fonds situées à l'étranger)"
    | _ =>
      mk 1500 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux général 15 %"
        (some s!"1200 TSR payment {i + 1} ({p.kind.name}): tsrCategory '{cat}' not recognised (expected general, occasional_material_services, public_procurement, digital_audiovisual, petroleum_rd, maritime_shipping, or money_transfer_commissions); 15 % general rate applied")
  else if tier != "" then
    match tier with
    | "average" =>
      mk 1000 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux moyen 10 % (prestations matérielles ponctuelles, non-domiciliés ayant renoncé à l'imposition d'après la déclaration)"
    | "reduced" =>
      mk 300 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux réduit 3 %"
    | "exempt" =>
      mk 0 "CGI 2026 art. 225 (1)-(2) : exonération ou exclusion TSR 0 %"
        (some s!"1200 TSR payment {i + 1} ({p.kind.name}): tsrTier 'exempt' applied without tsrCategory; statutory exemption conditions (CGI 2026 art. 225 (1)-(2)) are not checked")
    | "general" =>
      mk 1500 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux général 15 %"
    | _ =>
      mk 1500 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux général 15 %"
        (some s!"1200 TSR payment {i + 1} ({p.kind.name}): tsrTier '{tier}' not recognised (expected general, average, reduced, or exempt); 15 % general rate applied")
  else
    mk 1500 "CGI 2026 arts. 225 (1), 225 ter (1)-(2) : taux général 15 %"

def tsrPayments (g : CanonGlobal) : List (Nat × Payment × Lean.Json) :=
  if g.entity != .company then [] else
  let raws := TaxKernel.K.«paymentsAbroad».arr (CmGlobal.Y2026.Lf2026.cj g)
  g.company.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
    if p.kind == .royalty || p.kind == .services then
      let j := match raws[i]? with | some x => x | none => Lean.Json.mkObj []
      some (i, p, j)
    else none

def principalAmount (e : TsrEval) : Int :=
  CmGlobal.tsr.round.ofTicks (e.rateBp * pos e.taxableBase)

def cacAmount (principal : Int) : Int :=
  divR .down (500 * principal) BP

def chargesFor (i : Nat) (p : Payment) (j : Lean.Json) : List Charge :=
  let e := evalPayment i p j
  let principal := principalAmount e
  let oecd := if p.toCompany then Oecd.cit else Oecd.pit
  let ev := s!"payment {i + 1} ({p.kind.name})"
  [ charge oecd CmGlobal.tsr.name (chargeId := some CmGlobal.ChargeIds.Tsr) e.grossBase (fun _ => e.taxableBase) (fun _ => principal)
      (event := ev) (bearer := .withheld) (statute := e.statute),
    charge oecd "Centimes additionnels communaux (TSR)" (chargeId := some CmGlobal.ChargeIds.CacTsr) principal id cacAmount
      (event := ev) (level := .local) (bearer := .withheld) (statute := e.cacStatute) ]

def tsrCharges (g : CanonGlobal) : List Charge :=
  (tsrPayments g).flatMap fun (i, p, j) => chargesFor i p j

def family : Family :=
  { name := "1200 Taxe spéciale sur les revenus (TSR) — 15 % / 10 % / 3 % et exonérations (CGI 2026 arts. 225, 225 ter, 227 & C 83)",
    covers := [],
    run := fun _ g _ => tsrCharges g }

/-- L057 (reviewer D17): the legacy TSR principal and CAC(TSR) by their typed ids; the placeholders of payments no
withholding rule matches (`unreadWht`, due 0) go too, as `computeGlobal` drops them for a company in any case. -/
def isLegacyTsrCharge (c : Charge) : Bool :=
  c.isId CmGlobal.ChargeIds.Tsr || c.isId CmGlobal.ChargeIds.CacTsr || c.unreadWht

/-- Wrap `Lf2026.corporate26` without its legacy TSR/CAC(TSR) charges so `Req39TsrTiers.family` is the single TSR source in 2026. -/
def corporate26WithoutTsr : List Family :=
  CmGlobal.Y2026.Lf2026.corporate26.map fun f =>
    { f with run := fun args g prev => (f.run args g prev).filter fun c => !isLegacyTsrCharge c }

def unsupported (g : CanonGlobal) : List String :=
  (tsrPayments g).filterMap fun (i, p, j) => (evalPayment i p j).note?

/-! ## Self-checks (`#guard`) -/

private def sampleP (k : IncomeKind := .services) (amt : Int := 100000000) : Payment :=
  { kind := k, amount := amt, toCompany := true }

private def evalPair (p : Payment) (j : Lean.Json) : Int × Int :=
  let e := evalPayment 0 p j
  let pr := principalAmount e
  (pr, cacAmount pr)

-- 1. Plain royalty 100M -> 15 % general = 15,000,000 + 5 % CAC = 750,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .royalty 100000000) (Lean.Json.mkObj []) == (15000000, 750000)

-- 2. Occasional material services with art. 18 waiver + DGI auth -> 10 % average = 10,000,000 + 500,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "occasional_material_services"),
                    ("waivedDeclarationTaxation", Lean.toJson true),
                    ("dgiAuthorization", Lean.toJson true)]) == (10000000, 500000)

-- 3. Occasional material services WITHOUT DGI auth -> falls back to 15 % = 15,000,000 + 750,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "occasional_material_services"),
                    ("waivedDeclarationTaxation", Lean.toJson true),
                    ("dgiAuthorization", Lean.toJson false)]) == (15000000, 750000)

-- 4. Public procurement non-domiciled -> 3 % reduced = 3,000,000 + 150,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "public_procurement")]) == (3000000, 150000)

-- 5. Public procurement of medicines/medical consumables -> 0 % excluded (art. 225 (1))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "public_procurement"),
                    ("medicinesOrMedicalConsumables", Lean.toJson true)]) == (0, 0)

-- 6. Digital audiovisual content -> 3 % reduced = 3,000,000 + 150,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "digital_audiovisual")]) == (3000000, 150000)

-- 7. Petroleum R&D not at cost -> 3 % reduced = 3,000,000 + 150,000; at cost & no PE -> 0 % exempt (art. 225 (2))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "petroleum_rd"), ("atCost", Lean.toJson false)]) == (3000000, 150000)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "petroleum_rd"), ("atCost", Lean.toJson true)]) == (0, 0)

-- 8. Maritime shipping (Cameroonian shipping company) -> 3 %; non-Cameroonian -> 15 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "maritime_shipping")]) == (3000000, 150000)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "maritime_shipping"),
                    ("cameroonianShippingCompany", Lean.toJson false)]) == (15000000, 750000)

-- 9. Money transfer commissions 100M less 20M local partner share -> base 80M at 3 % = 2,400,000 + 120,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("tsrCategory", Lean.toJson "money_transfer_commissions"),
                    ("localPartnerShare", Lean.toJson (20000000 : Int))]) == (2400000, 120000)

-- 10. Art. 227 bundled goods 100M without separated service docs -> 25 % deemed base = 25M -> 15 % = 3,750,000 + 187,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .services 100000000)
  (Lean.Json.mkObj [("bundledGoodsValue", Lean.toJson (100000000 : Int)),
                    ("hasSeparatedServiceDocumentation", Lean.toJson false)]) == (3750000, 187500)

-- 11. Backwards-compatible tsrTier ("average" -> 10 %, "reduced" -> 3 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evalPair (sampleP .royalty 100000000)
  (Lean.Json.mkObj [("tsrTier", Lean.toJson "average")]) == (10000000, 500000)
#guard evalPair (sampleP .royalty 100000000)
  (Lean.Json.mkObj [("tsrTier", Lean.toJson "reduced")]) == (3000000, 150000)

end CmGlobal.Y2026.Req39TsrTiers
