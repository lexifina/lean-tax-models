import SvGlobal.Pit

/-!
# SV: household capital gains (1100)

The wage model does not assess the household capital fields. Supported itemized disposals use `cgF`; the household
overlay handles dividends and rent separately. The legacy stack family name is retained for the generated 2026 plan,
but it does not emit a charge for an assessment the wage model does not make.

## Pass 11 (2026-11-21): capital gains of individuals

LISR D.L. 134 (`americas/sv/law/ssf_lisr.txt`, reforms to D.L. 233 of 14 Dec 2012): **art. 42** 10 % on the net gain unless
the asset is sold within 12 months of acquisition (then ordinary income: grade C), **art. 14** gain = transaction value
less basic cost, improvements and costs, **art. 14-A** securities at 10 % separately. Grade B (later reforms not checked).
-/

namespace SvGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon SvGlobal

def capF : Family :=
  { name := "1100 capital income and gains stacked on the 1.x model", covers := [], run := fun _ _ _ => [] }

/-- One charge per taxable disposal: base = the price, relieved = the taxable gain, due = `tax d`. -/
def cgtCharges (name statute : String) (taxable : Disposal → Bool) (gain tax : Disposal → Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.disposals.zipIdx.filter fun (d, _) => taxable d).map fun (d, i) =>
    charge .pit name d.proceeds (fun _ => gain d) (fun _ => tax d) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := statute)

def other3 (d : Disposal) : Bool := d.kind == .deposits || d.kind == .pensionFund

def isSec (d : Disposal) : Bool := d.kind == .listedShares || d.kind == .unlistedShares || d.kind == .bonds

def isReportedMainHome (d : Disposal) : Bool := d.kind == .home && d.mainHome

/-- Art. 42: 10 % when held more than 12 months (sold within 12 months: ordinary income, not here); art. 14-A securities
10 % separately. The model does not assess homes reported as a main residence. -/
def taxable (_g : CanonGlobal) (d : Disposal) : Bool :=
  !other3 d && !isReportedMainHome d && (isSec d || decide (d.heldMonths > 12))
def gainOf (d : Disposal) : Int := pos (d.proceeds - d.cost - d.costs)
def taxOf (d : Disposal) : Int := divR .down (1000 * gainOf d) BP

def cgF : Family :=
  { name := "1100 ganancia de capital (LISR arts. 14, 14-A, 42)", covers := [.pit],
    run := fun _ g _ => cgtCharges "Impuesto sobre la ganancia de capital (10 %)" "LISR (D.L. 134, text with reforms to D.L. 233 of 2012) art. 42: \"EL DIEZ POR CIENTO (10%) DE DICHAS GANANCIAS, SALVO CUANDO EL BIEN SE REALICE DENTRO DE LOS DOCE MESES SIGUIENTES A LA FECHA DE SU ADQUISICIÓN\"; art. 14 (valor de la transacción less costo básico, mejoras and gastos); art. 14-A (securities: \"A UNA TASA DEL DIEZ POR CIENTO, LA CUAL SE LIQUIDARÁ SEPARADAMENTE\")" (taxable g) gainOf taxOf g }

def families : List Family := [capF, cgF]

def absent : List Absent :=
  []

def notes : List String := []

def mainHomeScopeNotes (g : CanonGlobal) : List String :=
  when (g.entity != .company && g.disposals.any isReportedMainHome)
    ("Disposals of homes reported as a main residence are not assessed. " ++
      "The model does not verify the statutory first-home conditions or the transaction-value limit.")

def unassessedCapitalInputs (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    when (g.household.interest != 0 || g.incomes.any (fun income => income.kind == .interest && income.amount != 0))
      "Reported household interest is not assessed. A missing charge does not establish an exemption or final withholding."
    ++ when (g.household.capitalGains != 0)
      "The household capitalGains total is not assessed. Supported disposals are calculated from itemized disposal records."

def unsupported (_ : List String) (g : CanonGlobal) : List String := (if g.entity == .company then [] else
  when (g.disposals.any fun d => !other3 d && !isSec d && decide (d.heldMonths ≤ 12)) "assets other than securities sold within 12 months: ganancia added to the renta neta imponible ordinaria (art. 42): not modelled (grade C)"
  ++ mainHomeScopeNotes g
  ++ when (g.disposals.any fun d => taxable g d) "ganancia de capital: held LISR text has reforms to 2012 only (later reforms not checked); each disposal on its own (loss offset and 5-year carry-forward not modelled)")
  ++ when (g.incomes.any fun income => income.kind != .interest && income.kind != .dividend && income.kind != .rent) "additional income items other than interest, dividends and rent: not taxed by this family"
  ++ unassessedCapitalInputs g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf { kind := .realEstate, proceeds := 200000, cost := 120000, heldMonths := 36 } == 8000
#guard taxable { id := "g", household := { id := "g" } } { kind := .realEstate, proceeds := 1, cost := 0, heldMonths := 12 } == false
#guard taxable { id := "g", household := { id := "g" } } { kind := .unlistedShares, proceeds := 1, cost := 0, heldMonths := 3 } == true

-- provenance: statute (LISR art. 42, law/ssf_lisr.txt: "DIEZ POR CIENTO (10%) DE DICHAS GANANCIAS, SALVO CUANDO EL BIEN SE
-- REALICE DENTRO DE LOS DOCE MESES"): real estate held 13 months is taxed at 10 %: gain 1,234,567 -> 123,456 (down)
#guard taxable { id := "g", household := { id := "g" } } { kind := .realEstate, proceeds := 1, cost := 0, heldMonths := 13 } == true
#guard taxOf { kind := .realEstate, proceeds := 2234567, cost := 1000000, heldMonths := 36 } == 123456

end SvGlobal.Capital
