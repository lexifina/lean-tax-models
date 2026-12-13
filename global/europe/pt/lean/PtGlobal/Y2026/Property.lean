import PtGlobal.Property
import TaxKernel.Global2

/-!
# PT 2026: IMT (4400) (builder 5, errata reviewer L pt 10)

* CIMT art. 17.º n.º 1 as updated by Lei 73-A/2025 (OE 2026), from 1.1.2026 (portugal-law, reviewer L): a) habitação
  própria e permanente 0 % to 106 346, 2 % to 145 470, 5 % to 198 347, 7 % to 330 539, 8 % to 660 982 (marginal), 6 %
  taxa única to 1 150 853, 7,5 % above (2025: 104 261 / 142 618 / 194 458 / 324 058 / 648 022 / 1 128 287); A.
* c) other dwellings: the same limits from 1 %, the marginal table to 633931 (2025: 621 501), then 6 % / 7,5 %: read in
  portugal-law HEAD codigos/codigo-do-imi-e-do-imt/anexo-ii/artigo-017.md ("De mais de 330 539 e até 633 931", 8 %); A.
* DL 97/2026, art. 17.º n.º 10, from 25.5.2026: "a taxa é sempre de 7,5 %" on a non-resident's acquisition of a dwelling
  (Purchase.nonResident; the listed exceptions are not modelled); A.
* d) rústicos 5 %, e) other urban 6,5 % unchanged.
-/

namespace PtGlobal.Y2026.Property
open TaxKernel TaxKernel.Global PtGlobal.Property

def imtWhole26 (top : Int) (b : List (Int × Int)) (v : Int) : Int :=
  if v ≤ top then (Schedule.ofList b).tax {} v else if v ≤ 1150853 then divR .down (600 * v) 10000 else divR .down (750 * v) 10000

/-- `nr`: art. 17.º n.º 10 in force (from 25.5.2026) -/
def imt26 (nr : Bool) (p : Purchase) : Int :=
  match p.kind with
  | .home => if nr && p.nonResident then divR .down (750 * pos (imtValue p)) 10000
             else if p.additionalHome then imtWhole26 633931 [(0, 100), (106346, 200), (145470, 500), (198347, 700), (330539, 800)] (imtValue p)
             else imtWhole26 660982 [(0, 0), (106346, 200), (145470, 500), (198347, 700), (330539, 800)] (imtValue p)
  | .realEstate => divR .down (650 * pos (imtValue p)) 10000
  | .land => divR .down (500 * pos (imtValue p)) 10000
  | _ => 0

def imtStatute (nr : Bool) : String :=
  "CIMT art. 12(1): higher of contract price and VPT; art. 17.º n.º 1 a), c), d), e) with the 2026 limits of Lei 73-A/2025 (OE 2026)" ++
  (if nr then "; art. 17.º n.º 10 (DL 97/2026, from 25.5.2026): 7,5 % on a non-resident's acquisition of a dwelling" else "")

def imtCharges26 (nr : Bool) (ps : List Purchase) : List Charge :=
  (ps.zipIdx.filter fun (p, _) => [AssetKind.home, .realEstate, .land].contains p.kind).map fun (p, i) =>
    charge .transactions "Imposto municipal sobre as transmissões onerosas de imóveis (IMT)" (imtValue p) (fun v => v) (fun _ => imt26 nr p) (event := s!"purchase {i + 1}") (statute := imtStatute nr)

/-- Código do Imposto do Selo, Tabela Geral verba 1.1: 0,8 % on the onerous acquisition of the right of property in real
estate, on the value on which the IMT is assessed (CIS art. 9.º n.º 4 with CIMT art. 12.º: the higher of price and VPT). -/
def seloCharges26 (ps : List Purchase) : List Charge :=
  (ps.zipIdx.filter fun (p, _) => [AssetKind.home, .realEstate, .land].contains p.kind).map fun (p, i) =>
    charge .transactions "Imposto do Selo (TGIS verba 1.1, aquisição de imóveis)" (imtValue p) (fun v => v) (fun _ => divR .down (80 * pos (imtValue p)) 10000) (event := s!"purchase {i + 1}") (statute := "Código do Imposto do Selo, TGIS verba 1.1 (0,8 %) on the IMT value: CIMT art. 12.º (higher of the price and the VPT)")

def imtName : String := "4400 Imposto municipal sobre as transmissões onerosas de imóveis (IMT)"
def imtFamily (nr : Bool) : Family :=
  { name := imtName, covers := [.transactions], run := fun _ g _ => imtCharges26 nr g.purchases ++ seloCharges26 g.purchases }

def families : List Family :=
  [Family.dated imtName [.transactions] (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), imtFamily false), ((TaxKernel.Global.CalDay.ymd 2026 5 25), imtFamily true)])]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  imtValuationNotes g ++
  (if g.purchases.any (·.kind == .home) then ["4400 IMT: a home is taken as habitação própria e permanente unless additionalHome; IMT Jovem (art. 9.º n.º 2-5), the 10 % rate for buyers in listed tax havens and the exceptions to art. 17.º n.º 10 are not applied"] else [])
  ++ (if g.entity == .company then ["4100 AIMI on companies (0,4 % without the deduction, art. 135.º-F n.º 1) not modelled: a company's urban property is not in the input as dwellings"] else [])
  ++ (if g.assets.any (fun a => a.kind == .realEstate) then ["4100 AIMI: real estate other than the home is taken as residential (habitacional); commercial, industrial and service buildings are excluded by art. 135.º-B n.º 2 and cannot be told apart in the input"] else [])
  ++ (if g.assets.any (fun a => a.kind == .land) then ["4100 AIMI: land is left out (a terreno para construção is in the base, a rústico is not; the input does not say which)"] else [])

-- HPP limit 106 346: 0 in 2026, > 0 in 2025; 1 150 000: 6 % = 69 000 (2025: above 1 128 287, 7,5 % = 86 250);
-- 1 150 853 / 1 150 854 both sides of the 2026 top; 655 000: marginal in 2026, 6 % single (39 300) in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard imt26 false { kind := .home, price := 106346 } == 0
#guard (seloCharges26 [{ kind := .home, price := 250000 }]).map (·.due) == [2000]
#guard p7imt { kind := .home, price := 106346 } > 0
#guard imt26 false { kind := .home, price := 1150000 } == 69000
#guard p7imt { kind := .home, price := 1150000 } == 86250
#guard imt26 false { kind := .home, price := 1150853 } == 69051
#guard imt26 false { kind := .home, price := 1150854 } == 86314
#guard p7imt { kind := .home, price := 655000 } == 39300
#guard imt26 false { kind := .home, price := 655000 } < 39300
-- c) other dwelling 630 000: marginal in 2026, 6 % (37 800) in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p7imt { kind := .home, price := 630000, additionalHome := true } == 37800
#guard imt26 false { kind := .home, price := 630000, additionalHome := true } < 37800
-- n.º 10: a non-resident's home of 300 000 from 25.5.2026: 22 500; before: the a) table; other urban 6,5 % either way
#guard imt26 true { kind := .home, price := 300000, nonResident := true } == 22500
#guard imt26 false { kind := .home, price := 300000, nonResident := true } == imt26 true { kind := .home, price := 300000 }
#guard imt26 false { kind := .home, price := 300000, nonResident := true } < 22500
#guard imt26 true { kind := .realEstate, price := 300000, nonResident := true } == 19500

end PtGlobal.Y2026.Property
