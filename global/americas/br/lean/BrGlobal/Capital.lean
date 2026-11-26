import BrGlobal.Pit

/-!
# Brazil 2025: capital income and gains (1100): stacking on the 1.x model and the ganho de capital

* (unchanged): additional interest, dividends, rent and listed-share gains held over 12 months are routed into the
  1.x household and charged as `stackedTax`.
* **Ganho de capital** (Lei 8.981/1995 compilada, planalto, fetched 2026-11-21): **art. 21** "O ganho
  de capital percebido por pessoa física em decorrência da alienação de bens e direitos de qualquer natureza sujeita-se
  à incidência do imposto sobre a renda, com as seguintes alíquotas: I - 15% ... que não ultrapassar R$ 5.000.000,00;
  II - 17,5% ... entre R$ 5.000.000,00 e R$ 10.000.000,00; III - 20% ... entre R$ 10.000.000,00 e R$ 30.000.000,00; IV -
  22,5% ... que ultrapassar R$ 30.000.000,00" (Lei 13.259/2016). Charged per disposal on the gain (price less historical
  cost). the exemptions and reductions of other acts (Lei 9.250 art. 23 single property up to R$ 440,000; Lei
  11.196 arts. 39-40 home reinvestment and reduction factors; Lei 7.713 art. 18 pre-1988 reduction) are not applied
  (upper bound, flagged); stock-exchange gains (Lei 11.033) are left to the stacking family or listed.
-/

namespace BrGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon BrGlobal

def capF : Family := stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)"

/-- Lei 8.981/1995 art. 21 (Lei 13.259/2016): 15 % to R$ 5,000,000; 17.5 % to R$ 10,000,000; 20 % to R$ 30,000,000;
22.5 % above. -/
def gcSched : Schedule := Schedule.ofList [(0, 1500), (5000000, 1750), (10000000, 2000), (30000000, 2250)]
/-- Disposals outside the stock-exchange regime (listed shares are left to the stacking family or listed). -/
def isGc (d : Disposal) : Bool := d.kind != .listedShares && d.kind != .deposits && d.kind != .pensionFund
def gcTax (gain : Int) : Int := gcSched.tax {} (pos gain)

def gcF : Family :=
  { name := "1100 ganho de capital de pessoa física (Lei 8.981 art. 21)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => isGc d).map fun (d, i) =>
        charge .pit "Imposto sobre a renda: ganho de capital" d.gain (fun _ => pos d.gain) gcTax (event := s!"disposal {i + 1}")
          (statute := "Lei 8.981/1995 art. 21 I-IV (Lei 13.259/2016): 15 %, 17,5 %, 20 %, 22,5 %") }

/-- F3 (2026-11-25). The 1.x model leaves capital gains out ("taxed separately (ganho de capital) - not modelled"), so a
gain on listed shares, routed to it by the stacking family, and a gain given only as the household total bore no tax.
Listed shares: Lei 11.033/2004 art. 2 II (ganhos líquidos em operações em bolsa: 15 %; the 20 % of day-trade and the
exemption of art. 3 I for sales up to R$ 20,000 in the month are not applied); shares held abroad: Lei 14.754/2023 art. 2
§ 1 and art. 3 (aplicações financeiras no exterior: 15 % in the annual return, from 1.1.2024). A gain given as the
household total `capitalGains`: Lei 8.981/1995 art. 21 I-IV. (provisions cited from their known terms). -/
def bolsaF : Family :=
  { name := "1100 ganho líquido em ações e ganho de capital agregado (Lei 11.033 art. 2; Lei 14.754 art. 2; Lei 8.981 art. 21)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.disposals.zipIdx.filter fun (d, _) => d.kind == .listedShares).map fun (d, i) =>
        charge .pit "Imposto sobre a renda: ganho líquido em ações" d.gain (fun _ => pos d.gain) (fun x => pos x * 1500 / 10000) (event := s!"disposal {i + 1}")
          (statute := "Lei 11.033/2004 art. 2 II (bolsa: 15 %); Lei 14.754/2023 art. 2 § 1, art. 3 (ativos no exterior: 15 %)"))
      ++ (if g.household.capitalGains > 0 then
        [charge .pit "Imposto sobre a renda: ganho de capital (total informado)" g.household.capitalGains (fun _ => pos g.household.capitalGains) gcTax
          (statute := "Lei 8.981/1995 art. 21 I-IV (Lei 13.259/2016): 15 %, 17,5 %, 20 %, 22,5 %")] else []) }

def families : List Family := [capF, gcF, bolsaF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := stackUnsupported g
  ++ when (g.entity != .company && g.disposals.any isGc) "ganho de capital at the art. 21 rates on the historical gain; exemptions and reductions (Lei 9.250 art. 23, Lei 11.196 arts. 39-40, Lei 7.713 art. 18) not applied: upper bound"
  ++ when (g.entity != .company && g.disposals.any fun d => d.kind == .listedShares && !isLongListed d) "stock-exchange gains held 12 months or less (Lei 11.033, monthly R$ 20,000 exemption) not modelled"

example (args : List String) (c : Canon) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy _ _ args c []
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0
#guard gcTax 1000000 == 150000
#guard gcTax 6000000 == 925000
#guard gcTax 40000000 == 7875000
#guard isGc { kind := .listedShares, proceeds := 10, cost := 5 } == false

#guard (bolsaF.run [] { (default : CanonGlobal) with disposals := [{ (default : Disposal) with kind := .listedShares, proceeds := 1000000, cost := 100000 }] } []).map (·.due) == [135000]

end BrGlobal.Capital
