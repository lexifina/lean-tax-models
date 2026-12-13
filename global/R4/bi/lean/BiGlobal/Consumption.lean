import BiGlobal.Sub
import TaxKernel.Global2
import R4Common
import R4Common.K21
import R4Common.Dated
import TaxKernel.WellFormed

/-!
# Burundi 2025: VAT (5111) and excises (5121) (generated from `R4/specs/bi.json` by `R4/tools/gen_country.py`)

No usable 2025 text for these headings: the income tax laws (2013, 2020) and the LF 2025-26 OCR are held; the VAT law is not; the company rate was not mapped in this pass. Second pass: Loi n°1/14 du 24 décembre 2020 (impôts sur les revenus) with the LF 2025/2026 derogations; LF 2021-2025 not held. Pass 10 (TVA, taxe de consommation): Loi n°1/10 du 16 novembre 2020 portant modification de la Loi n°1/12 du 29 juillet 2013 (TVA), scanned PDF from obr.bi (`www.obr.bi/images/LOI_N1_10_DU_16_NOVEMBRE_2020_…TVA_.pdf`, an archived copy is truncated; the live file is complete), OCR (tesseract fra) in `R4/fetch/bi10/` (SHA256SUMS); LF 2025/2026 OCR already held (`world/B08-central-africa-fr/bi/law/lf2025_26.ocr1-70.txt`). The LF 2023/24 PDFs held are corrupt (no xref).

Loi n°1/10 du 16 novembre 2020, art. 19: "Le taux ordinaire de la TVA est fixé à dix-huit pour cent (18%) de la base taxable. Le taux intermédiaire de la TVA est fixé à dix pour cent (10%) de la base taxable. Ce taux s'applique aux produits suivants : a) les intrants agricoles ; b) les produits agricoles transformés au Burundi ; c) les importations et les achats locaux des denrées alimentaires dont la liste est établie par une ordonnance du Ministre ; d) les produits et services délivrés par des établissements hôteliers. Le taux particulier de zéro pour cent (0%) s'applique aux : a) exportations ...". Art. 10: "Les opérations suivantes sont exonérées de la TVA : a) les opérations d'assurances-vie, d'assurances-maladies, d'assurances-santé ...; b) les opérations financières suivantes ...; e) les livraisons de bâtiments ... à usage d'habitation; ... l'affermage, la location et la cession de bail de biens immeubles, à l'exception de ... iv. la location d'immeubles à usage autre que d'habitation; les soins médicaux, paramédicaux et dentaires, y compris les importations et les livraisons de médicaments ...; h) l'éducation scolaire ou universitaire ...". LF 2025/2026: "Pour le sucre importé ou produit localement : - la taxe de consommation est supprimée ; - le taux de la TVA applicable est de 10% ..."; "Article 164 : La TVA sur les opérations bancaires et financières est supprimée."

LF 2025/2026: "Il est opéré une taxe ad valorem et une taxe spécifique sur les vins et les spiritueux, la bière, les eaux minérales et les eaux gazéifiées, même aromatisées, les limonades, les sodas et les boissons non-alcoolisées, les jus de toute nature, les véhicules ... a) La taxe ad valorem s'applique aux produits ci-dessous énumérés et aux taux fixés comme suit : 1. les vins mousseux autres que les champagnes : 100% ; 2. les champagnes et les liqueurs : 200% ; 3. les autres vins : 80% ; 4. les eaux minérales et les eaux gazéifiées même aromatisées : 13% ... b) La taxe spécifique s'applique aux produits ci-dessous énumérés et au tarif fixé comme suit : 1. la bière : 40 000 BIF/hl à l'exception des bières produites avec 100% de matières premières locales. Pour cette catégorie de bière, la taxe est fixée à 12 430 BIF/hl ; 2. les limonades, soda, jus de toute nature et autres boissons non alcoolisées non repris dans cet article : 30 400 BIF/hl ; 3. les vins mousseux : 500 BIF/litre ; 4. autres vins : 130 BIF/litre ; 5. alcool, liqueurs et autres boissons ; les rubriques tarifaires comprises entre 22 08 20 00 et 22 08 90 90 : 500 BIF/litre ; 6. le carburant : 210 BIF/litre ..." "A l'importation, la taxe ad-valorem est appliquée sur la valeur coût, assurance fret (CAF) ... augmenté des droits de douane, tandis que pour les produits fabriqués localement, elle est appliquée sur le prix de vente." "La taxe de consommation de toute nature est incluse dans la base taxable de la TVA." Art. 114: "Le montant de la taxe spécifique applicable est de quarante francs Burundi (40 BIF) par tige de cigarette."
-/

namespace BiGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1800, reduced := 1000, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | .hotels => .reduced
      | .financial | .insurance | .rent | .health | .medicines | .education => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat0 : Family := R4.vatFamily vatX "Loi n°1/10 du 16 novembre 2020 (TVA) art. 19 (taux ordinaire 18 %; taux intermédiaire 10 %; 0 % exportations) and art. 10 (exonérations; art. 10 b): credit, exchange, securities, bank investment income and financial intermediation exempt, 'la liste des opérations bancaires taxables est déterminée par une ordonnance du Ministre'), text as published (obr.bi scan, R4/fetch/bi10/tva2020.pdf); 1 January-30 June 2025: Loi n°1/19 du 28 juin 2024 (budget général 2024/2025) as modified by the Loi n°1/.. du 30 décembre 2024 (cover page read on an archived copy of finances.gov.bi/wp-content/uploads/2025/01/Loi-de-Finances-2024-2025-Modifiee.pdf, captured 26 March 2025, truncated at 5 MB after Article 1: R4/fetch/p19/bi_lf2425_mod_wb20250326.pdf); sugar at 10 % per the OBR news page 'les contribuables de la province de Cankuzo sensibilisés à la mise en application de la Loi budgétaire révisée 2024-2025' (workshop of 22 January 2025; an archived copy 20250214212240): the revised law's articles 56-147 set the specific tax on beer at 40 000 BIF/hl except beer made from 100 % local raw materials, remove the consumption tax on sugar and lower the VAT on sugar from 18 % to 10 %; 1 July-31 December 2025: LF 2025/2026 (art. 164: 'La TVA sur les opérations bancaires et financières est supprimée'; art. 155-158: Taxe sur les Activités Financières 8 % of the net banking product instead)"

-- the standard rate as printed: 18 % inside a tax-inclusive 11800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11800 } == 1800
#guard vatX.embedded { good := .hotels, amount := 11000 } == 1000
#guard vatX.embedded { good := .financial, amount := 10000 } == 0
#guard vatX.embedded { good := .insurance, amount := 10000 } == 0
def accises : List R4.Exc :=
  [ { good := .beer, name := "Taxe de consommation (bière)", perUnitNum := 400000, perUnitDen := 1000, vatBp := 1800, statute := "beer 40 000 BIF/hl (400 BIF a litre) all 2025: January-June revised LF 2024/25 (Loi du 30 décembre 2024, per the OBR page of 22 January 2025), July-December LF 2025/2026 b) 1." },
    { good := .wine, name := "Taxe de consommation (autres vins)", perUnitNum := 130000, perUnitDen := 1000, advBp := 8000, vatBp := 1800, statute := "LF 2025/2026, a) 3. 80 % and b) 4. 130 BIF/litre (from 1 July 2025)" },
    { good := .spirits, name := "Taxe de consommation (alcool et autres boissons, 22 08)", perUnitNum := 500000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 5.: 500 BIF/litre (from 1 July 2025)" },
    { good := .nonAlcoholic, name := "Taxe de consommation (limonades, sodas, jus)", perUnitNum := 304000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 2.: 30 400 BIF/hl (304 BIF per litre) (from 1 July 2025)" },
    { good := .cigarettes, name := "Taxe de consommation (cigarettes)", perUnitNum := 40000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026 art. 114: 40 BIF par tige (from 1 July 2025)" },
    { good := .petrol, name := "Taxe de consommation (carburant)", perUnitNum := 210000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025)" },
    { good := .diesel, name := "Taxe de consommation (carburant)", perUnitNum := 210000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025)" } ]
def exciseWin : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay) := [(none, none), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), none), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), none), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), none), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), none), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), none), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), none)]
/-- the rates with their date windows (kernel 2.1 `ExciseRule.validFrom/validTo`; an undated line is taken for the window's share of the year) -/
def accisesD : List ExciseRule := (accises.zip exciseWin).map fun (e, w) => { e.toRule with validFrom := w.1, validTo := w.2 }
/-- OBR Law1/12of24June2025 FY2025/26 arts84/101/114: declaredordinarynon-sparklingwine80percentstatutorydomesticsaleprice+130BIF/L; cigarettes40BIF/stick; fuel210BIF/Lconsumptiontax+75BIF/Lroad/environmentlevy. Qualifiedroute1Julythrough30December2025 only;31Decemberamendmentandotherperiodsnotextended. Wineclassificationandlegallyestablishedbasecertifiedbycaller. https://www.obr.bi/ Caller supplies the complete legal base and stated classification. -/
def declaredDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if g.year != 2025 || s.amount < 0 || s.quantity < 0 then none else
  if x.imported || x.date.text < "2025-07-01" || x.date.text >= "2025-12-31" then none else
  if s.good == .wine && BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«statutoryExciseValue» then
    some (divR .down (s.amount * 800 + s.quantity * 130) 1000)
  else if s.good == .cigarettes && BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«kingSizeStatutoryValue» then
    some (divR .down (s.quantity * 40) 1000)
  else if (s.good == .petrol || s.good == .diesel) && BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«statutoryExciseValue» then
    some (divR .down (s.quantity * (210 + 75)) 1000)
  else none

def declaredCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    match declaredDuty2025 g s x with
    | some due => [charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := "OBR Law1/12of24June2025 FY2025/26 arts84/101/114: declaredordinarynon-sparklingwine80percentstatutorydomesticsaleprice+130BIF/L; cigarettes40BIF/stick; fuel210BIF/Lconsumptiontax+75BIF/Lroad/environmentlevy. Qualifiedroute1Julythrough30December2025 only;31Decemberamendmentandotherperiodsnotextended. Wineclassificationandlegallyestablishedbasecertifiedbycaller. https://www.obr.bi/")]
    | none => (accisesD.filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

def excise : Family := Family.withFamilyId (
  { (exciseRuleFamily "Taxe de consommation" accisesD) with run := fun _ g _ => declaredCharges2025 g }) ⟨"BiGlobal.excise"⟩
def excT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
/-- 2025 fix BI 2025-FIX-B17 (builder B17; research bi 0, reviewer R17, errata "BI | 0"): from 1.7.2025 communication services
(mobile calls, SMS, data, value-added services) are outside VAT (LF 2025/2026, Loi n°1/12 du 24.6.2025, arts. 116-117 and the
data and value-added-services articles; specific taxes in place, not modelled: no quantities). A dated communication line
(`"date"`) on or after 1 July is not charged; an undated line keeps the share of the year before 1 July (181/365, the kernel's
`scaleDays` convention of `DatedVat`). Other lines are untouched. A company's supplies of communications are taxed as before
(listed). -/
def commAdjust (g : CanonGlobal) : CanonGlobal :=
  if g.year != 2025 then g else
  { g with consumption := (consumptionX g).filterMap fun (s, x) =>
      if s.good != .communication then some s else
      match dayOfYear? g.year x.date.text with
      | some d => if d < startDay g.year "2025-07-01" then some s else none
      | none => some { s with amount := scaleDays s.amount (startDay g.year "2025-07-01") (daysInYear g.year) } }

def commNote : String :=
  "; communication services outside VAT from 1.7.2025 (LF 2025/2026 arts. 116-117 and the data and value-added-services articles; BI 2025-FIX-B17): 181/365 of an undated communication line is charged, a line dated from 1 July none"

def vat : Family :=
  { vat0 with run := fun a g p =>
      (vat0.run a (commAdjust g) p).map fun ch =>
        if g.year == 2025 && g.consumption.any (·.good == .communication) then { ch with statute := ch.statute ++ commNote } else ch }

def commT (line : String) : CanonGlobal :=
  excT ("{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[" ++ line ++ "]}")
-- a communication line of 11 800 (18 % inside): charged before 1 July, not from it, a share when undated; other lines as before
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vat.run [] (commT "{\"good\":\"communication\",\"amount\":11800,\"date\":\"2025-03-01\"}") []).map (·.due) == [1800]
#guard (vat.run [] (commT "{\"good\":\"communication\",\"amount\":11800,\"date\":\"2025-07-01\"}") []).map (·.due) == []
#guard (vat.run [] (commT "{\"good\":\"communication\",\"amount\":11800}") []).all fun ch => 0 < ch.due && ch.due < 1800
#guard (vat.run [] (commT "{\"good\":\"food\",\"amount\":11800}") []).map (·.due) == (vat0.run [] (commT "{\"good\":\"food\",\"amount\":11800}") []).map (·.due)

-- beer 40 000 BIF/hl (400 BIF a litre) all 2025: January-June revised LF 2024/25 (Loi du 30 décembre 2024, per the OBR page of 22 January 2025), July-December LF 2025/2026 b) 1.: dated 2025-01-01 (inside 1 Jan-31 Dec): 400
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-01-01\"}]}")).map (·.due) == [400]
-- LF 2025/2026, a) 3. 80 % and b) 4. 130 BIF/litre (from 1 July 2025): dated 2025-07-01 (inside 2025-07-01-31 Dec): 3838
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-07-01\"}]}")).map (·.due) == [3838]
-- undated 365 000 paid for 365 units: 184/365 of the year -> 184000 for 184 units -> 82592
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":365000,\"quantity\":365000,\"abvBp\":1200}]}")).map (·.due) == [82592]
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- LF 2025/2026, b) 5.: 500 BIF/litre (from 1 July 2025): dated 2025-07-01 (inside 2025-07-01-31 Dec): 500
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-07-01\"}]}")).map (·.due) == [500]
-- undated 365 000 paid for 365 units: 184/365 of the year -> 184000 for 184 units -> 92000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":365000,\"quantity\":365000,\"abvBp\":4000}]}")).map (·.due) == [92000]
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- LF 2025/2026, b) 2.: 30 400 BIF/hl (304 BIF per litre) (from 1 July 2025): dated 2025-07-01 (inside 2025-07-01-31 Dec): 304
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-07-01\"}]}")).map (·.due) == [304]
-- undated 365 000 paid for 365 units: 184/365 of the year -> 184000 for 184 units -> 55936
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":365000,\"quantity\":365000,\"abvBp\":0}]}")).map (·.due) == [55936]
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- LF 2025/2026 art. 114: 40 BIF par tige (from 1 July 2025): dated 2025-07-01 (inside 2025-07-01-31 Dec): 40
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-07-01\"}]}")).map (·.due) == [40]
-- undated 365 000 paid for 365 units: 184/365 of the year -> 184000 for 184 units -> 7360
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":365000,\"quantity\":365000,\"abvBp\":0}]}")).map (·.due) == [7360]
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025): dated 2025-07-01 (inside 2025-07-01-31 Dec): 210
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-07-01\"}]}")).map (·.due) == [210]
-- undated 365 000 paid for 365 units: 184/365 of the year -> 184000 for 184 units -> 38640
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":365000,\"quantity\":365000,\"abvBp\":0}]}")).map (·.due) == [38640]
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025): dated 2025-07-01 (inside 2025-07-01-31 Dec): 210
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-07-01\"}]}")).map (·.due) == [210]
-- undated 365 000 paid for 365 units: 184/365 of the year -> 184000 for 184 units -> 38640
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":365000,\"quantity\":365000,\"abvBp\":0}]}")).map (·.due) == [38640]
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- beer 40 000 BIF/hl (400 BIF a litre) all 2025: January-June revised LF 2024/25 (Loi du 30 décembre 2024, per the OBR page of 22 January 2025), July-December LF 2025/2026 b) 1.: 10000 paid for 1 unit(s) at 5 % vol → 400
#guard (R4.exciseCharges [{ good := .beer, name := "Taxe de consommation (bière)", perUnitNum := 400000, perUnitDen := 1000, vatBp := 1800, statute := "beer 40 000 BIF/hl (400 BIF a litre) all 2025: January-June revised LF 2024/25 (Loi du 30 décembre 2024, per the OBR page of 22 January 2025), July-December LF 2025/2026 b) 1." }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [400]
-- LF 2025/2026, a) 3. 80 % and b) 4. 130 BIF/litre (from 1 July 2025): 10000 paid for 1 unit(s) at 12 % vol → 3838
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .wine, name := "Taxe de consommation (autres vins)", perUnitNum := 130000, perUnitDen := 1000, advBp := 8000, vatBp := 1800, statute := "LF 2025/2026, a) 3. 80 % and b) 4. 130 BIF/litre (from 1 July 2025)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3838]
-- LF 2025/2026, b) 5.: 500 BIF/litre (from 1 July 2025): 10000 paid for 1 unit(s) at 40 % vol → 500
#guard (R4.exciseCharges [{ good := .spirits, name := "Taxe de consommation (alcool et autres boissons, 22 08)", perUnitNum := 500000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 5.: 500 BIF/litre (from 1 July 2025)" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [500]
-- LF 2025/2026, b) 2.: 30 400 BIF/hl (304 BIF per litre) (from 1 July 2025): 10000 paid for 1 unit(s) at 0 % vol → 304
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .nonAlcoholic, name := "Taxe de consommation (limonades, sodas, jus)", perUnitNum := 304000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 2.: 30 400 BIF/hl (304 BIF per litre) (from 1 July 2025)" }] [{ good := .nonAlcoholic, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [304]
-- LF 2025/2026 art. 114: 40 BIF par tige (from 1 July 2025): 10000 paid for 1 unit(s) at 0 % vol → 40
#guard (R4.exciseCharges [{ good := .cigarettes, name := "Taxe de consommation (cigarettes)", perUnitNum := 40000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026 art. 114: 40 BIF par tige (from 1 July 2025)" }] [{ good := .cigarettes, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [40]
-- LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025): 10000 paid for 1 unit(s) at 0 % vol → 210
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .petrol, name := "Taxe de consommation (carburant)", perUnitNum := 210000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025)" }] [{ good := .petrol, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [210]
-- LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025): 10000 paid for 1 unit(s) at 0 % vol → 210
#guard (R4.exciseCharges [{ good := .diesel, name := "Taxe de consommation (carburant)", perUnitNum := 210000, perUnitDen := 1000, vatBp := 1800, statute := "LF 2025/2026, b) 6.: 210 BIF/litre (from 1 July 2025)" }] [{ good := .diesel, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [210]

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["the 10 % rate for listed foodstuffs and for agricultural products processed in Burundi is not applied to the processed-food basket line (list by ordinance not held; basket convention)", "hotels are at 10 % (art. 19 d); restaurants outside hotels at 18 %", "nineteenth pass (year in force, FT reviewer 7): the computed lines use art. 19 and art. 10 only; no LF read changes art. 19 rates in 2025 (the revised LF 2024/25 per the OBR page: sugar only; LF 2025/26: sugar, art. 164). Sugar at 10 % holds all 2025 (revised LF 2024/25 of 30 December 2024, then LF 2025/26) but is not a basket line", "financial line: exempt all year under art. 10 b) (credit, exchange, placements, intermediation); bank charges on the Minister's list of taxable banking operations were at 18 % until 30 June 2025 (ordinance not held) and leave VAT from 1 July 2025 (LF 2025/26 art. 164; the 8 % TAF on banks' net banking product is a tax on the bank, not modelled): the model's exempt line understates January-June bank charges on that list, hence B", "the finance laws 2021/22 to 2023/24 were not read (2023/24 copies truncated); the tax articles of the revised LF 2024/25 are known only from the OBR page (copy truncated)", "beer made from 100 % local raw materials pays 12 430 BIF/hl in LF 2025/2026 (not separated; the OBR page names the exception for the revised LF 2024/25 without its amount); imported beer bears a 100 % surtax on the customs value (customs surcharge, not modelled)", "nineteenth pass (year in force, FT reviewer 7): the LF 2025/2026 rates hold from 1 July 2025 only; for January-June 2025 the revised LF 2024/2025 (Loi du 30 décembre 2024) governs and only its beer rate is known (OBR page of 22 January 2025, same 40 000 BIF/hl)", "twentieth pass: wine (80 % + 130 BIF/litre), spirits (500 BIF/litre), soft drinks (30 400 BIF/hl), cigarettes (40 BIF par tige, art. 114) and fuel (210 BIF/litre) are computed from 1 July 2025 (a line dated before is not charged and is listed, an undated line is charged on 184/365 of it and its January-June part listed: grade C); no full copy of the original or revised LF 2024/25 is archived (Internet Archive CDX of obr.bi and finances.gov.bi, 21 Nov 2026: only the 2025/26 and 2026/27 laws and articles)"] ++ R4.exciseGapNotes "Taxe de consommation" [.wine, .spirits, .nonAlcoholic, .cigarettes, .petrol, .diesel] none (some (TaxKernel.Global.CalDay.ymd 2025 7 1)) "January-June 2025 rate (revised LF 2024/25 of 30 December 2024, articles 56-147) not held" g

/- hand arithmetic (LF 2026/2027 art. 90 a) 3 « autres vins : 80% » and b) 4 « autres vins : 130 BIF/litre », VAT 18 %
Loi TVA 2020 art. 19, base before excise and VAT): 987.654 l paid 123 456 789: specific 987654 x 130 / 1000 = 128 395;
net of VAT 123456789 x 10000 / 11800 = 104 624 397; less specific 104 496 002; / 1.8 = 58 053 334; x 80 % = 46 442 667;
duty 128 395 + 46 442 667 = 46 571 062. Beer (art. 90 b) 1 « 40 000 BIF/hl »): 987654 x 400 / 1000 = 395 061 (no ad
valorem part, so the beer line's vatBp has no effect). -/
-- provenance: statute (law/lf2026_27_ocr.txt art. 90; law/loi_tva_2020_p11_ocr.txt art. 19)
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":123456789,\"quantity\":987654,\"abvBp\":1200,\"date\":\"2026-03-01\"}]}")).map (·.due) == [46571062]
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":123456789,\"quantity\":987654,\"abvBp\":500,\"date\":\"2026-03-01\"}]}")).map (·.due) == [395061]
/- hand arithmetic (LF 2025/2026 arts. 84/101/114 as quoted above, year 2025, 15 September 2025): wine declared value
12 345 678, 987.654 l: (12345678 x 800 + 987654 x 130) / 1000 = 10 004 937; cigarettes 12 345 678 sticks x 40 / 1000
(quantity in thousandths) = 493 827; diesel 12 345.678 l x (210 + 75) = 3 518 518 (floor). -/
-- provenance: statute (LF 2025/2026 arts. 84, 101, 114 as quoted in the declaredDuty2025 docstring)
#guard declaredDuty2025 { (default : CanonGlobal) with year := 2025 } { good := .wine, amount := 12345678, quantity := 987654 } { (default : SpendX) with sub := "statutoryExciseValue", date := DateIn.ofString "2025-09-15" } == some 10004937
#guard declaredDuty2025 { (default : CanonGlobal) with year := 2025 } { good := .cigarettes, amount := 0, quantity := 12345678 } { (default : SpendX) with sub := "kingSizeStatutoryValue", date := DateIn.ofString "2025-09-15" } == some 493827
#guard declaredDuty2025 { (default : CanonGlobal) with year := 2025 } { good := .diesel, amount := 0, quantity := 12345678 } { (default : SpendX) with sub := "statutoryExciseValue", date := DateIn.ofString "2025-09-15" } == some 3518518

end BiGlobal
