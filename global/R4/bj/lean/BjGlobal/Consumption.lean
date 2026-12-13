import BjGlobal.Sub
import TaxKernel.Global2
import R4Common
import TaxKernel.WellFormed

/-!
# Benin 2025: VAT (5111) and excises (5121) — grade B (2023 edition of the code)

Source: Code général des impôts 2023 (DGI, "officiel"; `world/B07-west-africa-fr-pt/bj/src/CGI-2023.txt`).
The LF 2024 and LF 2025 were not available: values are the 2023 text's (grade B, flagged).

* **TVA** art. 241: "Le taux de la taxe sur la valeur ajoutée est fixé à 18%." Exemptions (art. 238) not read.
* **Taxe sur certains produits** art. 277 as rewritten by LF 2025 (loi n° 2024-34 du 12.12.2024, in force 1.1.2025;
  official CGI 2026 edition, which tags the article "Modifié par la loi de finances pour 2025", read by reviewer R8):
  "cigarettes, cigares, cigarillos, tabac à fumer et autres succédanés de tabacs : 40% ; 2) boissons alcoolisées : 15 %";
  non-alcoholic drinks other than still water 7 %, energy drinks 20 % (explicit energy-drinks subtype unsupported).
  **2025 fix BJ 2025-FIX-1 (builder B9; reviewer R8 errata 'BJ | 1, 0, 19'):** the model had the CGI 2023 rates (tobacco
  50 %, beer 20 %, wine 40 %, spirits 45 %). Base (art. 276): the
  sale price excluding VAT (`R4.Exc`).
* **Taxe sur les produits pétroliers** art. 283 2): "65 francs CFA/litre pour le super carburant; … 20 francs
  CFA/litre pour le gas-oil".
-/

namespace BjGlobal
open TaxKernel TaxKernel.Global

def tva : Vat := { name := "Taxe sur la valeur ajoutée", standard := 1800 }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

def vat : Family := R4.vatFamily tva "CGI 2023 art. 241 (18 %); exemptions (art. 238) not read"

def accises : List R4.Exc :=
  [ { good := .cigarettes, name := "Taxe sur les tabacs", advBp := 4000, vatBp := 1800, statute := "CGI art. 277 1) as rewritten by LF 2025 (loi 2024-34 du 12.12.2024, from 1.1.2025; 2025 fix BJ 2025-FIX-1) (40 %)" },
    { good := .tobaccoOther, name := "Taxe sur les tabacs", advBp := 4000, vatBp := 1800, statute := "CGI art. 277 1) as rewritten by LF 2025 (loi 2024-34 du 12.12.2024, from 1.1.2025; 2025 fix BJ 2025-FIX-1) (40 %)" },
    { good := .beer, name := "Taxe sur les boissons alcoolisées", advBp := 1500, vatBp := 1800, statute := "CGI art. 277 2) as rewritten by LF 2025 (loi 2024-34 du 12.12.2024, from 1.1.2025; 2025 fix BJ 2025-FIX-1) (boissons alcoolisées 15 %)" },
    { good := .wine, name := "Taxe sur les boissons alcoolisées", advBp := 1500, vatBp := 1800, statute := "CGI art. 277 2) as rewritten by LF 2025 (loi 2024-34 du 12.12.2024, from 1.1.2025; 2025 fix BJ 2025-FIX-1) (boissons alcoolisées 15 %)" },
    { good := .spirits, name := "Taxe sur les boissons alcoolisées", advBp := 1500, vatBp := 1800, statute := "CGI art. 277 2) as rewritten by LF 2025 (loi 2024-34 du 12.12.2024, from 1.1.2025; 2025 fix BJ 2025-FIX-1) (boissons alcoolisées 15 %)" },
    { good := .nonAlcoholic, name := "Taxe sur les boissons non alcoolisées", advBp := 700, vatBp := 1800, statute := "CGI 2023 art. 277 3) (7 %)" },
    { good := .petrol, name := "Taxe sur les produits pétroliers", perUnitNum := 65, vatBp := 1800, statute := "CGI 2023 art. 283 2) (65 F/l super)" },
    { good := .diesel, name := "Taxe sur les produits pétroliers", perUnitNum := 20, vatBp := 1800, statute := "CGI 2023 art. 283 2) (20 F/l gas-oil)" } ]

/-- OfficialDGI CGI2026arts276-277, art277 explicitlymodifiedbyLF2025:40%tobacco,15%alcohol; suppliedlegalfactorysalepriceexcludingVAT, includingapplicablerelatedparty/consignmentadjustments. Fuelregulatoryoverride unverified andunchanged. https://www.impots.bj/ Caller supplies the complete legal base and stated classification. -/
def declaredDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if (g.year != 2025 && g.year != 2026) || s.amount < 0 || s.quantity < 0 then none else
  if x.imported || BjGlobal.BjSub.ofText x.sub != BjGlobal.BjSub.«statutoryExciseValue» then none else
  if s.good == .cigarettes then some (divR .down (s.amount * 40) 100)
  else if s.good == .beer || s.good == .wine || s.good == .spirits then
    some (divR .down (s.amount * 15) 100)
  else none

def declaredCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    match declaredDuty2025 g s x with
    | some due => [charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := "OfficialDGI CGI2026arts276-277, art277 explicitlymodifiedbyLF2025:40%tobacco,15%alcohol; suppliedlegalfactorysalepriceexcludingVAT, includingapplicablerelatedparty/consignmentadjustments. Fuelregulatoryoverride unverified andunchanged. https://www.impots.bj/")]
    | none => if s.good == .nonAlcoholic && BjGlobal.BjSub.ofText x.sub == BjGlobal.BjSub.«energyDrinks» then []
        else R4.exciseCharges accises [s] (strList g.raw "importedGoods")

def excise : Family :=
  { (R4.exciseFamily "taxes spécifiques (CGI 2023 art. 275-283)" accises) with run := fun _ g _ => declaredCharges2025 g }

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["Benin: CGI 2023 edition, art. 277 as rewritten by LF 2025 (official CGI 2026 edition: the other modelled articles read as in 2023); energy drinks 20 % (art. 277) not computed: statutory excise base not established",
   "CGI art. 238 VAT exemptions not read: every basket line at 18 %"]

-- beer 1 180 with VAT: net 1 000, base 1 000 / 1,15 = 869, 15 % = 130 (2025 fix; was 166 at 20 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1180, quantity := 1000 }]).map (·.due) == [130]
-- spirits 1 180: 130 (15 %; was 45 %); cigarettes 1 180: net 1 000, base 714, 40 % = 285
#guard (R4.exciseCharges accises [{ good := .spirits, amount := 1180, quantity := 1000 }]).map (·.due) == [130]
#guard (R4.exciseCharges accises [{ good := .cigarettes, amount := 1180, quantity := 1000 }]).map (·.due) == [285]
#guard (R4.exciseCharges accises [{ good := .petrol, amount := 0, quantity := 1000000 }]).map (·.due) == [65000]

end BjGlobal
