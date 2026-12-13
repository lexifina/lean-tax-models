import TaxKernel.Global2
import R4Common
import TaxKernel.WellFormed

/-!
# Mauritania 2025: VAT (5111) and excises (5121) (generated from `R4/specs/mr.json` by `R4/tools/gen_country.py`)

Sources: CGI 2023 French (`world/B06-mena/mr/law/cgi2023fr.txt`).

art. 230: "Les taux de la taxe sur la valeur ajoutée sont les suivants : 1) Taux normal : 16 %. 2) Taux zéro (0 %) : exportations de biens et services". Exemptions not read; the Arabic LF 2025 not read.

art. 258: production and import of petroleum products, alcohols, tobacco, mineral water, dairy products, ... are subject to a taxe de consommation; art. 262: base = customs value plus import duties, or the ex-factory selling price for local products, VAT and the tax itself excluded; art. 263: "1) Produits pétroliers : essence auto ordinaire : 5,7 Ouguiya/l; super carburant : 5,8 Ouguiya/l; gazole (gas-oil) : 3,67 Ouguiya/l ... 2) Alcools : a) bière : 195 % b) vins ordinaires : 209 % c) vins mousseux et champagne : 229 % d) whisky, vodka, rhum, gin, eau de vie : 294 % 3) Tabac : 29 % 4) Eaux minérales importées : 80 %".
-/

namespace MrGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1600, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := R4.vatFamily vatX "CGI art. 230 (16 %; 0 % exports)"

-- the standard rate as printed: 16 % inside a tax-inclusive 11600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11600 } == 1600
def accises : List R4.Exc :=
  [ { good := .beer, name := "Taxe de consommation bière", advBp := 19500, vatBp := 1600, statute := "CGI art. 263 2) a (195 %)" },
    { good := .wine, name := "Taxe de consommation vins ordinaires", advBp := 20900, vatBp := 1600, statute := "CGI art. 263 2) b (209 %)" },
    { good := .spirits, name := "Taxe de consommation whisky, vodka, rhum, gin, eau de vie", advBp := 29400, vatBp := 1600, statute := "CGI art. 263 2) d (294 %)" },
    { good := .cigarettes, name := "Taxe de consommation tabac", advBp := 2900, vatBp := 1600, statute := "CGI art. 263 3) (29 %)" },
    { good := .petrol, name := "Taxe de consommation super carburant", perUnitNum := 5800, perUnitDen := 1000, vatBp := 1600, statute := "CGI art. 263 1) (5,8 MRU per litre)" },
    { good := .diesel, name := "Taxe de consommation gazole", perUnitNum := 3670, perUnitDen := 1000, vatBp := 1600, statute := "CGI art. 263 1) (3,67 MRU per litre)" } ]
/-- OfficialJO1574Bis30January2025 Law2025-001art3.2.4: contribution-climat400MRU/tonneCO2 on importedcombustiblehydrocarbons; incorporatedADEMEfactorstable gasoline2.79kgCO2/L,diesel3.17kgCO2/L. Explicitimportedfuel origin, no inferredretailorigin. RouteFebruary-December2025only, othergoods/yearsunchanged. https://www.msgg.gov.mr/ -/
def climateCharges2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  (consumptionX g).filterMap fun (s,x) =>
    if !x.imported || s.quantity <= 0 || x.date.text < "2025-02-01" || x.date.text > "2025-12-31" then none else
    let factor := if s.good == .petrol then 279 else if s.good == .diesel then 317 else 0
    if factor == 0 then none else
    some (charge .excise "Contribution-climat" s.quantity id
      (fun q => divR .down (q * factor * 400) 100000000)
      (event := "imported fuel release") (bearer := .consumer)
      (statute := "OfficialJO1574Bis30January2025 Law2025-001art3.2.4: contribution-climat400MRU/tonneCO2 on importedcombustiblehydrocarbons; incorporatedADEMEfactorstable gasoline2.79kgCO2/L,diesel3.17kgCO2/L. Explicitimportedfuel origin, no inferredretailorigin. RouteFebruary-December2025only, othergoods/yearsunchanged. https://www.msgg.gov.mr/"))

def excise : Family :=
  { (R4.exciseFamily "Taxe de consommation" accises) with run := fun a g p =>
      (R4.exciseFamily "Taxe de consommation" accises).run a g p ++ climateCharges2025 g }
-- CGI art. 263 2) a (195 %): 10000 paid for 1 unit(s) at 5 % vol → 5697
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .beer, name := "Taxe de consommation bière", advBp := 19500, vatBp := 1600, statute := "CGI art. 263 2) a (195 %)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [5697]
-- CGI art. 263 2) b (209 %): 10000 paid for 1 unit(s) at 12 % vol → 5829
#guard (R4.exciseCharges [{ good := .wine, name := "Taxe de consommation vins ordinaires", advBp := 20900, vatBp := 1600, statute := "CGI art. 263 2) b (209 %)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [5829]
-- CGI art. 263 2) d (294 %): 10000 paid for 1 unit(s) at 40 % vol → 6429
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .spirits, name := "Taxe de consommation whisky, vodka, rhum, gin, eau de vie", advBp := 29400, vatBp := 1600, statute := "CGI art. 263 2) d (294 %)" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [6429]
-- CGI art. 263 3) (29 %): 10000 paid for 1 unit(s) at 0 % vol → 1937
#guard (R4.exciseCharges [{ good := .cigarettes, name := "Taxe de consommation tabac", advBp := 2900, vatBp := 1600, statute := "CGI art. 263 3) (29 %)" }] [{ good := .cigarettes, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [1937]
-- CGI art. 263 1) (5,8 MRU per litre): 10000 paid for 1 unit(s) at 0 % vol → 5
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .petrol, name := "Taxe de consommation super carburant", perUnitNum := 5800, perUnitDen := 1000, vatBp := 1600, statute := "CGI art. 263 1) (5,8 MRU per litre)" }] [{ good := .petrol, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [5]
-- CGI art. 263 1) (3,67 MRU per litre): 10000 paid for 1 unit(s) at 0 % vol → 3
#guard (R4.exciseCharges [{ good := .diesel, name := "Taxe de consommation gazole", perUnitNum := 3670, perUnitDen := 1000, vatBp := 1600, statute := "CGI art. 263 1) (3,67 MRU per litre)" }] [{ good := .diesel, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [3]

/-- 2025 fix MR 2025-FIX-1 (builder B9; reviewer R8 errata 'MR | 1'): LF 2026 (Loi 2026-001) art. 3.2.1 cites CGI
art. 263 "as set by" the LFR 2025 (Loi 2025-040 of 21.8.2025), which also created a climate contribution; the LFR
2025 is not in the msgg.gov.mr Journal officiel list and was not read, so its petroleum amounts are unknown: the model
keeps 5,8 / 3,67 MRU per litre and lists them as stale from the LFR 2025 for lines buying fuel. -/
def fuelNote (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
    ["CGI art. 263 petroleum excise: the LFR 2025 (Loi 2025-040 of 21.8.2025) reset the per-litre amounts and created a climate contribution; its text was not read: the 5,8 (super) and 3,67 (gas-oil) MRU per litre of LFI/LFR 2020 charged here are stale from its commencement (not modelled; LF 2026 sets 9,45 / 5,89 from 15.1.2026)"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuelNote { id := "h", household := { id := "h" }, consumption := [{ good := .petrol, amount := 1000, quantity := 1000 }] } != []
#guard fuelNote { id := "h", household := { id := "h" }, consumption := [{ good := .beer, amount := 1000, quantity := 1000 }] } == []

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["Mauritania: CGI 2023 French text (LF 2025 Arabic not read); VAT exemptions not read", "CGI art. 263: sparkling wine 229 %, ordinary petrol 5,7 MRU/l, imported mineral water 80 % and dairy products not separable from the basket lines (still wine, premium petrol taken)"] ++ fuelNote g

end MrGlobal
