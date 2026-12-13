import TaxKernel.World
import UyTax.Basic
import TaxKernel.WellFormed

/-!
# Uruguay 2026: IRPF (Título 7, T.O. 2023), BPS montepío, FONASA, FRL (`UyTax26`)

2026 statutory parameters (all held in `americas/uy/law/`):
* BPC 2026 = $ 6.864 from 01.01.2026 (`Decreto Nº 11/026 de 20.01.026`, DGI BPC table `dgi_bpc.html`,
  SHA-256 `823da4b416877417d9a21914865288917f304a36ad39be93a14d60ec6e08bf28`; BPS `bps_valores_hist_id20_bpc.html`,
  SHA-256 `6500adea879454b83a4a1fd0cabaa881264d012dc8fe250fd054a79b563e5411`).
* BPS personal jubilatorio monthly ceiling (`Topes Art. 7º y 8º Ley 16.713 - C` / `Niveles Art. 22 Ley 20.130 - B`):
  Febrero/2026 = $ 288.836/month ($ 3.466.032/year), `bps_valores_hist_id12_tope_c.html`
  (SHA-256 `de0e2caf51c7a0b1047cdee7a5ac34482e93e426b953c496f9eaa9f2cd38a6d0`) and `bps_valores_hist_id36_nivel_b.html`
  (SHA-256 `ae6c9346ab725291e4c3c76d1a5f14b1dccb0d17cae988050cb593d10ee734d7`).
* FONASA personal rates (3 % / 4,5 % / 6 % under Ley 18.211 art. 61 + 2 % dependent-spouse surcharge under
  Ley 18.211 art. 66, Decreto 2/008 art. 20, Decreto 318/010 arts. 1, 8, 9) and FRL 0,10 % (Ley 19.689 art. 17)
  in force unchanged in 2026 (`bps_tasas_fonasa_10314.html`, `bps_tributacion_24270.pdf`).
-/

namespace UyTax26
open TaxKernel Lean

/-- Decreto 11/026 (DGI BPC table): BPC from 01.01.2026 = $ 6.864. -/
def bpc : Int := 6864
def montepioMonthlyCap : Int := 288836
def montepioAnnualCap : Int := 12 * montepioMonthlyCap

def art37AUnits : List (Int × Int) := UyTax.art37AUnits
def scaleA : Schedule := Schedule.ofUnits art37AUnits .halfUp 1 bpc

-- provenance: property (well-formedness of the parameter record)
theorem scaleA_valid : TaxKernel.Schedule.wf scaleA = true := by decide

def fonasaRate (monthlyWage : Int) (children : Bool) (depSpouse : Bool := false) : Int :=
  UyTax.fonasaRateFor bpc monthlyWage children depSpouse

def person (wage se : Int) (nKids : Nat) (childShareTenths : Int) (useFrl : Bool := true)
    (depSpouse : Bool := false) (mandatoryBonus : Int := 0) : UyTax.Person :=
  UyTax.personFor bpc UyTax.montepioMonthlyCap montepioMonthlyCap scaleA wage se nKids childShareTenths useFrl depSpouse mandatoryBonus

def out (c : HouseholdLine) : Out :=
  UyTax.out { c with year := 2026 }

def country : Country :=
  { code := "UY", name := "Uruguay (IRPF Categorias I y II; BPS montepio, FONASA)", currency := "UYU", year := "2026",
    compute := out }

/- Art. 48 A at BPC 6.864: 84 BPC = 576.576 exempt; the next 36 BPC at 10 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard scaleA.tax { mode := .halfUp, step := 1 } (84 * bpc) == 0
#guard scaleA.tax { mode := .halfUp, step := 1 } (120 * bpc) == 24710

/- BPS 2026: January 272.564 + February-December 11 × 288.836 = 3.449.760;
Ley 16.713 art. 181 gives 15 %, or UYU 517.464; below the cap unchanged. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 4000000 0 0 10).montepio == 517464
#guard (person 1000000 0 0 10).montepio == 150000

/- Mandatory bonus proportional rate (T.O. 2023 Título 7 arts. 47-49): 780.000 regular + 65.000 bonus -> 3.655 in 2026. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 780000 0 0 10 true false 65000).irpf == 3655

/- D9 review: FRL 0,10 % of 1.000.000 = 1.000; deducted at the art. 49 rate; `uyFrl := false` gives the old person. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 1000000 0 0 10).frl == 1000 ∧ (person 1000000 0 0 10 false).frl == 0
#guard (person 1000000 0 0 10).deductions == (person 1000000 0 0 10 false).deductions + 1000

end UyTax26
