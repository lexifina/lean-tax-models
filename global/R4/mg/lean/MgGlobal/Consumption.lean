import MgGlobal.Sub
import TaxKernel.Global2
import R4Common
import R4Common.K21
import TaxKernel.WellFormed

/-!
# Madagascar 2025: VAT (5111) and excises (5121)

Source: Code général des impôts suivant la LFI 2025 (DGI): `world/B08-central-africa-fr/mg/law/cdi_lfi2025.txt`.

* **TVA** art. 06.01.12: "Le taux normal de la Taxe sur la Valeur Ajoutée est fixé à 20p.100. Les importations et les
  ventes de gaz butanes … sont taxées au taux réduit de 10p.100." Exemptions art. 06.01.06: 1° "Les écolages …
  d'enseignement"; 4° a- bank interest; 6° domestic water and electricity up to 10 m³ and 100 kWh; 7° "Les
  prestations fournies dans le cadre de la profession de la santé"; 8° "L'importation et la vente des médicaments";
  9° newspapers and periodicals; 11° educational and school books; 20° "pétrole lampant"; 21° "La vente de maïs".
* **Droit d'accises** art. 03.01.01 and the annex 2 table "TAUX ET TARIF" (columns LOCAL / IMPORTE): beer 2203
  "12,5% 50%"; wines 2204.21 "12,5% 50%"; whiskies 2208.30 "10% 275%"; gin, vodka, liqueurs, others 2208 "10% 260%";
  rum 2208.40 "Ar 500/L 260%"; cigarettes 2402.20 "Ar 1440 325 %" ("Par paquet de 20"); sweetened waters 2202.10
  "2,5% 10%". Base art. 03.01.04: imports "la valeur CAF des marchandises majorée des droits de douanes"; local "le
  prix de vente pratiqué à la sortie de l'usine" (`R4.Exc`, VAT stripped).
-/

namespace MgGlobal
open TaxKernel TaxKernel.Global

def tva : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 2000, reduced := 1000,
    classOf := fun gd => match gd with
      | .gas => .reduced
      | .health | .medicines | .education | .financial | .newspapers => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

def vat : Family := R4.vatFamily tva "CGI art. 06.01.12 (20 %; butane 10 %), art. 06.01.06 1°, 4°, 7°-9° (exemptions)"

def mk (gd : Good) (nm : String) (loc imp : Int) (st : String) (spLoc : Int := 0) (spDen : Int := 1) : List R4.Exc :=
  [{ good := gd, name := nm, advBp := loc, perUnitNum := spLoc, perUnitDen := spDen, vatBp := 2000, imported := some false,
     statute := s!"CGI art. 03.01.01, 03.01.04, annex 2 {st} (local)" },
   { good := gd, name := nm, advBp := imp, vatBp := 2000, imported := some true,
     statute := s!"CGI art. 03.01.01, 03.01.04, annex 2 {st} (imported)" }]

def accises : List R4.Exc :=
  mk .beer "Droit d'accises (bières)" 1250 5000 "2203 (12,5 % / 50 %)"
  ++ mk .wine "Droit d'accises (vins)" 1250 5000 "2204.21 (12,5 % / 50 %)"
  ++ mk .spirits "Droit d'accises (eaux-de-vie)" 1000 26000 "2208 (10 % / 260 %)"
  ++ mk .nonAlcoholic "Droit d'accises (boissons sucrées)" 250 1000 "2202.10 (2,5 % / 10 %)"
  ++ mk .cigarettes "Droit d'accises (cigarettes)" 0 32500 "2402.20 (Ar 1 440 per pack of 20 / 325 %)" (spLoc := 1440) (spDen := 20)

/-- OfficialDGI Code2025art03.01.04/annex2203.00.90,2204.21.00,2208.30.10,2402.20.00. Declaredstatutorybaseincludesproductioncost+marginfloor/importCIF+customsduty; wine/whiskycontainer<=2L. Domesticbeer12.5%min850Ar/L,wine12.5%min100/L,whisky10%min1920/L; imports50/50/275%respectively. Cigs1440/20packdomestic,325%import. PDF94/97visuallycheckedLOCALminimacolumn. https://www.impots.mg/ Caller supplies the complete legal base and stated classification. -/
def declaredDuty (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if (g.year != 2025 && g.year != 2026) || s.amount < 0 || s.quantity < 0 then none else
  if (s.good == .beer && MgGlobal.MgSub.ofText x.sub == MgGlobal.MgSub.«statutoryExciseValue») ||
     (s.good == .wine && MgGlobal.MgSub.ofText x.sub == MgGlobal.MgSub.«stillWineStatutoryValue») ||
     (s.good == .spirits && MgGlobal.MgSub.ofText x.sub == MgGlobal.MgSub.«whiskyStatutoryValue» && s.abvBp > 0 && s.abvBp < 8000) then
    let bp := if x.imported then (if s.good == .spirits then 27500 else 5000)
      else if s.good == .spirits then 1000 else 1250
    let floorPerL := if x.imported then 0 else if s.good == .beer then 850 else if s.good == .wine then 100 else 1920
    some (divR .down (max (s.amount * bp) (s.quantity * floorPerL * 10)) 10000)
  else if s.good == .cigarettes && MgGlobal.MgSub.ofText x.sub == MgGlobal.MgSub.«statutoryExciseValue» then
    some (if x.imported then divR .down (s.amount * 325) 100 else divR .down (s.quantity * 1440) 20000)
  else none

def declaredCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    match declaredDuty g s x with
    | some due => [charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := if g.year == 2026 then
          "DGI CDI-LFI2026 arts. 03.01.01–04 and annex 2 (2203.00.90, 2204.21.00, 2208.30.10, 2402.20.00); declared legal base and origin. Local beer 12.5%, min MGA 850/L; still wine 12.5%, min MGA 100/L; whisky 10%, min MGA 1,920/L. Import rates 50%, 50%, 275%. Tobacco cigarettes MGA 1,440 per 20 local, 325% imported. Signed Loi 2026-004 does not amend these lines."
          else "OfficialDGI Code2025art03.01.04/annex2203.00.90,2204.21.00,2208.30.10,2402.20.00. Declaredstatutorybaseincludesproductioncost+marginfloor/importCIF+customsduty; wine/whiskycontainer<=2L. Domesticbeer12.5%min850Ar/L,wine12.5%min100/L,whisky10%min1920/L; imports50/50/275%respectively. Cigs1440/20packdomestic,325%import. PDF94/97visuallycheckedLOCALminimacolumn. https://www.impots.mg/")]
    | none => ((accises.map R4.Exc.toRule).filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

def excise : Family :=
  { (exciseRuleFamily "droit d'accises (CGI art. 03.01.01-03.01.05)" (accises.map R4.Exc.toRule)) with run := fun _ g _ => declaredCharges g }

/-- kernel 2.1 `ExciseRule` (value before tax) gives the R4 figures on a mixed basket (local and imported). -/
def excT : CanonGlobal := { id := "x", household := { id := "x" }, consumption := [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }, { good := .wine, amount := 3540, quantity := 1000, abvBp := 1200 }, { good := .spirits, amount := 9000, quantity := 700, abvBp := 4000 }, { good := .cigarettes, amount := 1500, quantity := 20000 }, { good := .petrol, amount := 100000, quantity := 100000 }, { good := .nonAlcoholic, amount := 1180, quantity := 1000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges (accises.map R4.Exc.toRule) excT).map (·.due) == (R4.exciseCharges accises excT.consumption).map (·.due)

def consumptionNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .water || s.good == .electricity) then
     ["CGI art. 06.01.06 6°: domestic water up to 10 m³ and electricity up to 100 kWh are exempt; the whole line is taxed at 20 %"] else [])
  ++ (if g.consumption.any (·.good == .books) then ["CGI art. 06.01.06 11°: only educational and school books are exempt"] else [])
  ++ (if g.consumption.any (·.good == .spirits) then ["annex 2: whiskies 275 % and local rum Ar 500/L not separated from spirits (10 % / 260 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
     ["fuel: no droit d'accises line in the CGI table was read for petrol and gas oil; fuel taxes not modelled"] else [])

-- 1 200 Ar of local beer: net of VAT 1 000, base 1 000 / 1,125 = 888, 12,5 % = 111
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1200, quantity := 1000 }]).map (·.due) == [111]
-- a pack of 20 local cigarettes: Ar 1 440 (specific only)
#guard (R4.exciseCharges accises [{ good := .cigarettes, amount := 0, quantity := 20000 }]).map (·.due) == [1440]
#guard tva.embedded { good := .gas, amount := 11000 } == 1000

/-! Exact-value pins of `declaredDuty` (2026 key; law: DGI CDI-LFI2026 art. 03.01.04 and annex 2, held as
`law/mg_cdi_lfi2025_dgi_20261127.txt` with `law/mg_lfi2026_loi2025-021_mef_20261127.txt`, which does not amend these lines).
Duty = max(base × rate, litres × floor) with quantity in thousandths of a litre, rounded down. -/
def dg26 : CanonGlobal := { excT with year := 2026 }
def xLoc (sub : String) : SpendX := { sub := sub, imported := false }
def xImp (sub : String) : SpendX := { sub := sub, imported := true }
-- provenance: statute (annex 2 2203.00.90 «12,5% Sans être inférieur à Ar 850/L»; 98 765 432 × 12,5 % = 12 345 679 > 7 654,321 L × 850 = 6 506 172,85)
#guard declaredDuty dg26 { good := .beer, amount := 98765432, quantity := 7654321 } (xLoc "statutoryExciseValue") == some 12345679
-- provenance: statute (annex 2 2203.00.90 floor: 1 234 567 × 12,5 % = 154 320 < 7 654,321 L × Ar 850 = 6 506 172,85 -> 6 506 172)
#guard declaredDuty dg26 { good := .beer, amount := 1234567, quantity := 7654321 } (xLoc "statutoryExciseValue") == some 6506172
-- provenance: statute (annex 2 2203.00.90 import column «50%»: 98 765 432 × 50 % = 49 382 716, no floor)
#guard declaredDuty dg26 { good := .beer, amount := 98765432, quantity := 7654321 } (xImp "statutoryExciseValue") == some 49382716
-- provenance: statute (annex 2 2204.21.00 «12,5% … Ar 100/L»: 1 234 567 × 12,5 % = 154 320 < 7 654,321 L × 100 = 765 432,1 -> 765 432)
#guard declaredDuty dg26 { good := .wine, amount := 1234567, quantity := 7654321 } (xLoc "stillWineStatutoryValue") == some 765432
-- provenance: statute (annex 2 2204.21.00 local 12,5 %: 98 765 432 × 12,5 % = 12 345 679 > 765 432)
#guard declaredDuty dg26 { good := .wine, amount := 98765432, quantity := 7654321 } (xLoc "stillWineStatutoryValue") == some 12345679
-- provenance: statute (annex 2 2208.30.10 «10% … Ar 1920/L»: 98 765 432 × 10 % = 9 876 543,2 > 1 234,567 L × 1 920 = 2 370 368)
#guard declaredDuty dg26 { good := .spirits, amount := 98765432, quantity := 1234567, abvBp := 7999 } (xLoc "whiskyStatutoryValue") == some 9876543
-- provenance: statute (annex 2 2208.30.10 floor: 7 654,321 L × Ar 1 920 = 14 696 296,3 > 9 876 543)
#guard declaredDuty dg26 { good := .spirits, amount := 98765432, quantity := 7654321, abvBp := 4000 } (xLoc "whiskyStatutoryValue") == some 14696296
-- provenance: statute (annex 2 2208.30.10 import column «275%»: 98 765 432 × 275 % = 271 604 938)
#guard declaredDuty dg26 { good := .spirits, amount := 98765432, quantity := 7654321, abvBp := 4000 } (xImp "whiskyStatutoryValue") == some 271604938
-- provenance: property (the declared whisky line is limited to strengths below 80 % vol; at 80 % no declared duty applies)
#guard declaredDuty dg26 { good := .spirits, amount := 98765432, quantity := 1234567, abvBp := 8000 } (xLoc "whiskyStatutoryValue") == none
-- provenance: statute (annex 2 2402.20.00 «Ar 1440» «Par paquet de 20»: quantity 7 654 321 thousandths of a cigarette = 382,716 packs × 1 440 = 551 111,1 -> 551 111)
#guard declaredDuty dg26 { good := .cigarettes, amount := 1234567, quantity := 7654321 } (xLoc "statutoryExciseValue") == some 551111
-- provenance: statute (annex 2 2402.20.00 import «325 %»: 1 234 567 × 325 % = 4 012 342,75 -> 4 012 342)
#guard declaredDuty dg26 { good := .cigarettes, amount := 1234567, quantity := 7654321 } (xImp "statutoryExciseValue") == some 4012342
-- provenance: statute (CGI art. 06.01.12 «taux réduit de 10p.100» for butane: VAT inside 1 234 567 = 1 234 567 × 10/110 = 112 233,4 -> 112 233)
#guard tva.embedded { good := .gas, amount := 1234567 } == 112233

end MgGlobal
