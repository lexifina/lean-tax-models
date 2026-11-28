import FiGlobal.Wealth

/-!
# FI 2026: perintö- ja lahjavero, veroluokat I ja II

Laki 1349/2025 (in force 1.1.2026; finland-law, read): inheritance class I (14 §) from 30 000 EUR (2025:
20 000): 30 000-40 000 100 + 7 %; 40 000-60 000 800 + 10 %; 60 000-200 000 2 800 + 13 %; 200 000-1 000 000 21 000 + 16 %;
above 149 000 + 19 %. Gift tax threshold 7 500 EUR (19 §; 2025: 5 000), class I (19 a §): 7 500-25 000 100 + 8 %;
25 000-55 000 1 500 + 10 %; 55 000-200 000 4 500 + 12 %; 200 000-1 000 000 21 900 + 15 %; above 141 900 + 17 %.
The EUR 100 at the threshold is a 1-euro band at 1 000 000 bp, as in the 2025 model. Class II added from PerVL 14 § and 19 a §, Laki 1349/2025 (Finlex text read 2026-11-26).
-/

/- Perintö- ja lahjaverolaki 31 § (4): taxable inheritance share is
rounded down to whole hundreds of euros after deductions; this schedule applies to inheritances. Official2025 text:
https://www.finlex.fi/fi/lainsaadanto/1940/378 (held2025-08-04 capture, read2026-11-26). -/

namespace FiGlobal.Y2026.Wealth
open TaxKernel TaxKernel.Global FiGlobal.Wealth

def p6perint26 : InheritanceTax :=
  { p6perint with classes := [{ allowance := 0, baseRound := Rule.downTo 100, sched := Schedule.ofList [(0, 0), (29999, 1000000), (30000, 700), (40000, 1000), (60000, 1300), (200000, 1600), (1000000, 1900)] }, { allowance := 0, baseRound := Rule.downTo 100, sched := Schedule.ofList [(0, 0), (29999, 1000000), (30000, 1900), (40000, 2500), (60000, 2900), (200000, 3100), (1000000, 3300)] }] }
/- PerVL31(4), national Finland,2025 and2026: "Verotettavan perintöosuuden tai lahjan arvo vahvistetaan täysin sadoin euroin siten, että ylimenevät eurot jätetään ottamatta huomioon." Taxable value must be floored to EUR100 after deductions regardless of valuation flags. This change implements ordinary classII; the ordinary classI branch outside the declarednetprofile remains incomplete pending independent referee correction (REFEREE_NOTES.md). Official https://www.finlex.fi/fi/lainsaadanto/1940/378; held2025-08-04 SHA256c5d628ef841912bcf0e71d894be00406d95f2ffe6bbd92f176d39a6601f2c16a; fetched2026-11-28 current SHA2561f9b61ad659baa3ff9bc70b4d64b4dc68a8aa0103b119cab83a7950ba39d7bed. No tariff rate changes. -/
def p6lahja26 : InheritanceTax :=
  { p6lahja with classes := [{ allowance := 0, baseRound := Rule.downTo 100, sched := Schedule.ofList [(0, 0), (7499, 1000000), (7500, 800), (25000, 1000), (55000, 1200), (200000, 1500), (1000000, 1700)] }, { allowance := 0, baseRound := Rule.downTo 100, sched := Schedule.ofList [(0, 0), (7499, 1000000), (7500, 1900), (25000, 2500), (55000, 2900), (200000, 3100), (1000000, 3300)] }] }

set_option linter.unusedVariables false in
def perintFamily : Family :=
  { name := "4300 Perintövero (veroluokat I ja II)", covers := [.estate],
    run := fun args g prev => p6perint26.charges g.transfers "Perintö- ja lahjaverolaki 14 § (veroluokat I ja II), laki 1349/2025 (from 1.1.2026)" }
/- The declared net movable-acquisition flags describe valuation facts.
PerVL31(4) whole-hundred assessment now applies to ordinary classII,
including records outside this narrower declared valuation profile. -/
def netGiftFacts26 (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  g.year == 2026 && g.transfers.length == 1 && t.kind == .gift
    && decide (t.recipientAge >= 18) && t.prior.isEmpty
    && t.homeValue == 0 && t.businessValue == 0
    && boolField j "fullOwnership" && boolField j "declaredValueIsNet"
    && strField j "assetCountry" == "FI"
    && ((strField j "assetKind" == "movable") || (strField j "assetKind" == "deposits"))
    && (strField j "date").startsWith "2026-"

def netGiftTax26 : InheritanceTax :=
  { p6lahja26 with classes := p6lahja26.classes.map fun c => { c with baseRound := Rule.downTo 100 } }

/-- National Finland, PerVL378/1940 section18(1), version8.12.1995/1392:
"Lahjaveroa on suoritettava, kun omaisuus lahjana siirtyy toiselle".
Gift kind is modelled; domestic residence/situs and diplomatic exemptions
remain outside this existing ordinary gift profile. Section16(2):
"Perintöverosta vähennetään ... se lahjavero, joka aikaisemmin on suoritettu";
that inheritance aggregation/paid-credit calculation remains unsupported.
Gift-kind condition unchanged in2025/2026. Official
https://www.finlex.fi/fi/lainsaadanto/1940/378; held2025-08-04 SHA256
c5d628ef841912bcf0e71d894be00406d95f2ffe6bbd92f176d39a6601f2c16a;
fetched2026-11-28 current SHA256
1f9b61ad659baa3ff9bc70b4d64b4dc68a8aa0103b119cab83a7950ba39d7bed. -/
def giftCharges26 (g : CanonGlobal) : List Charge :=
  let js := (arrField g.raw "transfers").toList
  (giftReceiptsCurrentYear g).map fun (t, i) =>
    let netFacts := netGiftFacts26 g t (js.getD i Lean.Json.null)
    let it := if netFacts then netGiftTax26 else p6lahja26
    charge .estate it.name t.statutoryValue
      -- PerVL18(1): gift tax requires a gift transfer; prior gifts do not make an inheritance a gift.
      (fun v => if t.kind != .gift || it.exemptRelations.contains t.relation then 0 else it.taxableOf t (it.priorWithin t + v))
      (fun _ => if t.kind == .gift then it.tax t else 0)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}")
      (statute := if netFacts then "Perintö- ja lahjaverolaki 19 §, 19 a §, 21 §, 31 § (4); Laki 1349/2025 (2026 declared net domestic movable acquisition)"
        else "Perintö- ja lahjaverolaki 19 §, 19 a § (veroluokat I ja II), laki 1349/2025 (from 1.1.2026); PerVL31(4) taxable-value rounding; valuation and net acquisition facts incomplete")

set_option linter.unusedVariables false in
def lahjaFamily : Family :=
  { name := "4300 Lahjavero (veroluokat I ja II)", covers := [.estate],
    run := fun args g prev => giftCharges26 g }

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  FiGlobal.Wealth.unsupported args g
  ++ (let js := (arrField g.raw "transfers").toList
      if g.transfers.zipIdx.any (fun (t, i) => t.kind == .gift && !(netGiftFacts26 g t (js.getD i Lean.Json.null))) then
        ["FI 2026 gift valuation, deductions, earlier-year gifts and acquisition scope: facts remain incomplete outside one dated fully owned net domestic movable acquisition; PerVL 31 § (4) whole-hundred rounding is applied to ordinary classII and the declarednetprofile; ordinary classI outside that profile remains incomplete"]
      else [])

-- inheritance 100 000: 2 800 + 13 % x 40 000 = 8 000 (2025: 8 700); 25 000: 0 (2025: 450); threshold 30 000: 100
#guard p6perint26.tax { kind := .inheritance, value := 100000, relation := .child } == 8000
#guard p6perint.tax { kind := .inheritance, value := 100000, relation := .child } == 8700
#guard p6perint26.tax { kind := .inheritance, value := 1000000, relation := .child } == 149000
#guard p6perint26.tax { kind := .inheritance, value := 25000, relation := .child } == 0
#guard p6perint.tax { kind := .inheritance, value := 25000, relation := .child } == 450
#guard p6perint26.tax { kind := .inheritance, value := 30000, relation := .child } == 100
#guard p6perint26.tax { kind := .inheritance, value := 29999, relation := .child } == 0
-- gift 100 000: 4 500 + 12 % x 45 000 = 9 900 (2025: 10 100); 6 000: 0 (2025: 180); 7 500: 100
#guard p6lahja26.tax { kind := .gift, value := 100000, relation := .child } == 9900
#guard p6lahja.tax { kind := .gift, value := 100000, relation := .child } == 10100
#guard p6lahja26.tax { kind := .gift, value := 1000000, relation := .child } == 141900
#guard p6lahja26.tax { kind := .gift, value := 6000, relation := .child } == 0
#guard p6lahja.tax { kind := .gift, value := 6000, relation := .child } == 180
#guard p6lahja26.tax { kind := .gift, value := 7500, relation := .child } == 100

-- PerVL 14 § class II: 7 000 + 29% of 40 000; 19 a § class II: 10 925 + 29% of 45 000.
#guard p6perint26.tax { kind := .inheritance, value := 100000, relation := .sibling } == 18600
#guard p6lahja26.tax { kind := .gift, value := 100000, relation := .sibling } == 23975
#guard p6perint26.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
end FiGlobal.Y2026.Wealth
