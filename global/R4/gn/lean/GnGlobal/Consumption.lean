import GnGlobal.Sub
import TaxKernel.Global2
import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Guinea 2025: VAT (5111) and excises (5121) (generated from `R4/specs/gn.json` by `R4/tools/gen_country.py`)

Sources: CGI 2021 (`world/B07-west-africa-fr-pt/gn/src/cgi2021.txt`), Loi 2024-23 (LF) OCR.

art. 373: "Le taux de droit commun de la Taxe sur la Valeur Ajoutée est de dix-huit pourcent (18%). II. Toutefois … sont imposables au taux de zéro pourcent (0%)" (exports). Exemptions not read.

art. 435 I (layout extraction): "a. Produits du tabac et produits du vapotage 35% b. Bières et boissons maltées (Malta) 12% c. Vins 12% d. Spiritueux 15% e. Boissons alcoolisées autres que les bières, boissons maltées, vins et spiritueux 30% f. jus de fruit ... 0% g. eau ... et autres boissons non alcooliques ... 0% h. Boissons énergisantes 0%"; II: "Les tarifs des droits d'accises sur les produits imposables importés sont fixés dans le TARIF DES DOUANES" (not held). Art. 436 III: "La base d'imposition des produits fabriqués en Guinée soumis à un droit d'accise ad valorem est le prix de vente ex-usine hors TVA".
-/

namespace GnGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1800, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := R4.vatFamily vatX "CGI art. 373 (18 %)"

-- the standard rate as printed: 18 % inside a tax-inclusive 11800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11800 } == 1800
def accises : List R4.Exc :=
  [ { good := .beer, name := "Droit d'accise bières", advBp := 1200, vatBp := 1800, imported := some false, statute := "CGI art. 435 I b (12 %)" },
    { good := .wine, name := "Droit d'accise vins", advBp := 1200, vatBp := 1800, imported := some false, statute := "CGI art. 435 I c (12 %)" },
    { good := .spirits, name := "Droit d'accise spiritueux", advBp := 1500, vatBp := 1800, imported := some false, statute := "CGI art. 435 I d (15 %)" },
    { good := .cigarettes, name := "Droit d'accise produits du tabac", advBp := 3500, vatBp := 1800, imported := some false, statute := "CGI art. 435 I a (35 %)" } ]
/-- OfficialGuinea LawL2021/032 CGI435/436III-IV: domesticbeer/wine12percent,spirits15percent,tobacco35percent ofcertifiedex-factorypriceexcludingVAT withrequiredarms-lengthadjustmentalreadyestablished. LF2023/2024/2025searched,noexciseamendmentfound. Noimporttarifforfuelclaim. https://journal-officiel.sgg.gov.gn/textes-officiels/lois/2021/Guinee-Loi-2021-32.pdf Caller supplies the complete legal base and stated classification. -/
def declaredDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  -- 2026: DGI Précis fiscal 10 avril 2026 §5.2, CGI 435/436 III-IV: "Pour les produits fabriqués en Guinée, la base d’imposition correspond au prix de vente ex-usine hors TVA. Ce prix doit correspondre à ceux du marché. ... produits du tabac et produits du vapotage : 35 % ... bières et boissons maltées (malta) : 12 % ... vins : 12 % ... spiritueux : 15 %". https://dgi.gov.gn/wp-content/uploads/2026/04/Guinee-Precis-fiscal-2026.04.10-VF-2.docx
  -- Generated from owners/GN/excise_2026_overlay.json; late-2026 amendment unread.
  if (g.year != 2025 && !(g.year == 2026 && x.date.text >= "2026-04-10" && x.date.text <= "2026-09-30")) || s.amount < 0 || s.quantity < 0 then none else
  if x.imported || GnGlobal.GnSub.ofText x.sub != GnGlobal.GnSub.«statutoryExciseValue» then none else
  if s.good == .beer || s.good == .wine then some (divR .down (s.amount * 12) 100)
  else if s.good == .spirits then some (divR .down (s.amount * 15) 100)
  else if s.good == .cigarettes then some (divR .down (s.amount * 35) 100)
  else none

/-- A 2025 declared domestic factory-value input with invalid numeric facts. -/
def invalidDeclaredExcise2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  g.year == 2025 && !x.imported && GnGlobal.GnSub.ofText x.sub == GnGlobal.GnSub.«statutoryExciseValue» &&
  (s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes) &&
  (decide (s.amount < 0) || decide (s.quantity < 0))

/-- Input with a declared domestic factory value but no supported 2026 calculation. -/
def unpricedDeclaredExcise2026 (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  g.year == 2026 && !x.imported && GnGlobal.GnSub.ofText x.sub == GnGlobal.GnSub.«statutoryExciseValue» &&
  (s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes) &&
  (declaredDuty2025 g s x).isNone

def declaredCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    match declaredDuty2025 g s x with
    | some due => [charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := "OfficialGuinea LawL2021/032 CGI435/436III-IV: domesticbeer/wine12percent,spirits15percent,tobacco35percent ofcertifiedex-factorypriceexcludingVAT withrequiredarms-lengthadjustmentalreadyestablished. LF2023/2024/2025searched,noexciseamendmentfound. Noimporttarifforfuelclaim. https://journal-officiel.sgg.gov.gn/textes-officiels/lois/2021/Guinee-Loi-2021-32.pdf")]
    | none =>
      if unpricedDeclaredExcise2026 g s x || invalidDeclaredExcise2025 g s x then []
      else R4.exciseCharges accises [s] (strList g.raw "importedGoods")

def excise : Family :=
  { (R4.exciseFamily "Droits d'accises (produits fabriqués en Guinée)" accises) with run := fun _ g _ => declaredCharges2025 g }
-- CGI art. 435 I b (12 %): 10000 paid for 1 unit(s) at 5 % vol → 907
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .beer, name := "Droit d'accise bières", advBp := 1200, vatBp := 1800, imported := some false, statute := "CGI art. 435 I b (12 %)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [907]
-- CGI art. 435 I c (12 %): 10000 paid for 1 unit(s) at 12 % vol → 907
#guard (R4.exciseCharges [{ good := .wine, name := "Droit d'accise vins", advBp := 1200, vatBp := 1800, imported := some false, statute := "CGI art. 435 I c (12 %)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [907]
-- CGI art. 435 I d (15 %): 10000 paid for 1 unit(s) at 40 % vol → 1105
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .spirits, name := "Droit d'accise spiritueux", advBp := 1500, vatBp := 1800, imported := some false, statute := "CGI art. 435 I d (15 %)" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [1105]
-- CGI art. 435 I a (35 %): 10000 paid for 1 unit(s) at 0 % vol → 2196
#guard (R4.exciseCharges [{ good := .cigarettes, name := "Droit d'accise produits du tabac", advBp := 3500, vatBp := 1800, imported := some false, statute := "CGI art. 435 I a (35 %)" }] [{ good := .cigarettes, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [2196]

def companyConsumptionNotes (g : CanonGlobal) : List String :=
  if g.companyOnly && (TaxKernel.K.«consumption».arr g.raw).any
      (fun j => TaxKernel.K.«amount».int j != 0 || TaxKernel.K.«quantity».int j != 0)
  then ["Company consumption inputs: not parsed; consumption taxes not computed"] else []

def consumptionNotes (g : CanonGlobal) : List String :=
  companyConsumptionNotes g ++
  (if (consumptionX g).any (fun (s,x) => invalidDeclaredExcise2025 g s x)
   then ["Excise: declared domestic factory value has invalid amount or quantity; not computed"] else []) ++
  if g.consumption.isEmpty then [] else
  ["Guinea: CGI 2021 (LF 2025 not held); VAT exemptions not read", "CGI art. 435 II: imported goods bear the customs tariff's excise rates (not held): only locally made goods are charged here; soft drinks, water and juices are at 0 % (art. 435 I f-h)"]

end GnGlobal

-- O3b literal pins: begin (expected values by hand from the law; arithmetic in comments)
-- provenance: statute (CGI L/2021/032 art. 373: "Le taux de droit commun de la Taxe sur la Valeur Ajoutée est de dix-huit pourcent (18%)")
-- 12345679 tax-inclusive: VAT inside = 12345679*1800/11800 = 1883239.17 -> 1883239
#guard GnGlobal.vatX.embedded { good := .other, amount := 12345679 } == 1883239
-- provenance: statute (CGI art. 435 I: "b. Bières et boissons maltées (Malta) 12%"; art. 436 III: base "prix de vente ex-usine hors TVA"; art. 373 VAT 18 %)
-- 12345679 paid: net of VAT 12345679*10000/11800 = 10462439; base 10462439*10000/11200 = 9341463; duty 9341463*1200/10000 = 1120975
#guard (R4.exciseCharges GnGlobal.accises [{ good := .beer, amount := 12345679, quantity := 1000 }] []).map (·.due) == [1120975]
-- provenance: statute (CGI art. 435 I: "c. Vins 12%"; art. 436 III: base "prix de vente ex-usine hors TVA"; art. 373 VAT 18 %)
-- 12345679 paid: net of VAT 12345679*10000/11800 = 10462439; base 10462439*10000/11200 = 9341463; duty 9341463*1200/10000 = 1120975
#guard (R4.exciseCharges GnGlobal.accises [{ good := .wine, amount := 12345679, quantity := 1000 }] []).map (·.due) == [1120975]
-- provenance: statute (CGI art. 435 I: "d. Spiritueux 15%"; art. 436 III: base "prix de vente ex-usine hors TVA"; art. 373 VAT 18 %)
-- 12345679 paid: net of VAT 12345679*10000/11800 = 10462439; base 10462439*10000/11500 = 9097773; duty 9097773*1500/10000 = 1364665
#guard (R4.exciseCharges GnGlobal.accises [{ good := .spirits, amount := 12345679, quantity := 1000 }] []).map (·.due) == [1364665]
-- provenance: statute (CGI art. 435 I: "a. Produits du tabac et produits du vapotage 35%"; art. 436 III: base "prix de vente ex-usine hors TVA"; art. 373 VAT 18 %)
-- 12345679 paid: net of VAT 12345679*10000/11800 = 10462439; base 10462439*10000/13500 = 7749954; duty 7749954*3500/10000 = 2712483
#guard (R4.exciseCharges GnGlobal.accises [{ good := .cigarettes, amount := 12345679, quantity := 1000 }] []).map (·.due) == [2712483]
-- provenance: statute (DGI Précis fiscal 2026 §5.2 / CGI art. 435 I-436 III: declared ex-factory value; beer and wine 12 %, spirits 15 %, tobacco 35 %)
-- declared value 12345679 x 12 % = 1481481.48 -> 1481481
#guard GnGlobal.declaredDuty2025 ({ id := "g", household := { id := "g" }, year := 2025 } : TaxKernel.Global.CanonGlobal) { good := .beer, amount := 12345679, quantity := 1000 } ({ sub := "statutoryExciseValue" } : TaxKernel.Global.SpendX) == some 1481481
-- provenance: statute (DGI Précis fiscal 2026 §5.2 / CGI art. 435 I-436 III: declared ex-factory value; beer and wine 12 %, spirits 15 %, tobacco 35 %)
-- declared value 12345679 x 12 % = 1481481.48 -> 1481481
#guard GnGlobal.declaredDuty2025 ({ id := "g", household := { id := "g" }, year := 2025 } : TaxKernel.Global.CanonGlobal) { good := .wine, amount := 12345679, quantity := 1000 } ({ sub := "statutoryExciseValue" } : TaxKernel.Global.SpendX) == some 1481481
-- provenance: statute (DGI Précis fiscal 2026 §5.2 / CGI art. 435 I-436 III: declared ex-factory value; beer and wine 12 %, spirits 15 %, tobacco 35 %)
-- declared value 12345679 x 15 % = 1851851.85 -> 1851851
#guard GnGlobal.declaredDuty2025 ({ id := "g", household := { id := "g" }, year := 2025 } : TaxKernel.Global.CanonGlobal) { good := .spirits, amount := 12345679, quantity := 1000 } ({ sub := "statutoryExciseValue" } : TaxKernel.Global.SpendX) == some 1851851
-- provenance: statute (DGI Précis fiscal 2026 §5.2 / CGI art. 435 I-436 III: declared ex-factory value; beer and wine 12 %, spirits 15 %, tobacco 35 %)
-- declared value 12345679 x 35 % = 4320987.65 -> 4320987
#guard GnGlobal.declaredDuty2025 ({ id := "g", household := { id := "g" }, year := 2025 } : TaxKernel.Global.CanonGlobal) { good := .cigarettes, amount := 12345679, quantity := 1000 } ({ sub := "statutoryExciseValue" } : TaxKernel.Global.SpendX) == some 4320987
-- O3b literal pins: end
