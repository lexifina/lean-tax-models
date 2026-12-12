import DoGlobal.Social
import TaxKernel.WellFormed

/-! Dominican Republic 2026: 2200 SDSS employer contributions (builder 5, errata reviewer L5 do 16, B).
TSS Resolución 01-2025 (11.3.2025), Segundo and Tercero: salario mínimo nacional for the caps RD$ 21,674.80 from 1.4.2025
and RD$ 23,223.00 from 1.2.2026; caps SRL 4, SFS 10 and SVDS 20 salarios mínimos: RD$ 92,892.00, 232,230.00 and
464,460.00 a month from 1.2.2026 (86,699.20 / 216,748.00 / 433,496.00 before). Rates per TSS FAQ no. 13 read 2026-11-22
(employer SFS 7.09 %, SVDS 7.10 %, SRL 1 % + 0.10 %), unchanged; grade B as in 2025 (FAQ, not a statute). No later cap
resolution in the TSS list (latest Res. 03-2025). -/
namespace DoGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon DoGlobal DoGlobal.Social

/-- Annual caps 2026 (whole pesos, down, as the 2025 ones): January at the 1.4.2025 step, February-December at the
1.2.2026 step: SVDS 433,496 + 11 x 464,460; SFS 216,748 + 11 x 232,230; SRL 86,699.20 + 11 x 92,892. -/
def topeSvds26 : Int := 5542556
def topeSfs26 : Int := 2771278
def topeSrl26 : Int := 1108511
def sfs26 : Contribution := Contribution.flatCapped "Seguro Familiar de Salud (empleador)" 709 topeSfs26

-- provenance: property (well-formedness of the parameter record)
theorem sfs26_valid : TaxKernel.Contribution.wf sfs26 = true := by decide
def svds26 : Contribution := Contribution.flatCapped "Seguro de Vejez, Discapacidad y Sobrevivencia (empleador)" 710 topeSvds26

-- provenance: property (well-formedness of the parameter record)
theorem svds26_valid : TaxKernel.Contribution.wf svds26 = true := by decide
def srl26 : Contribution := Contribution.flatCapped "Seguro de Riesgo Laboral (empleador, lowest class)" 110 topeSrl26

-- provenance: property (well-formedness of the parameter record)
theorem srl26_valid : TaxKernel.Contribution.wf srl26 = true := by decide
def fam1 : Family := employerFamily "2200 SDSS employer contributions" [sfs26, svds26, srl26] "TSS FAQ no. 13 (read 2026-11-22): employer SFS 7.09 %, SVDS 7.10 %, SRL 1 % + 0.10 % (lowest risk factor); caps 10/20/4 salarios minimos (Ley 87-01 arts. 143, 57; CNSS Res. 151-10) at TSS Res. 01-2025: RD$ 23,223 from 1.2.2026 (January at RD$ 21,674.80)" (inBp := 10000) (oecd := .sscEmployer) (level := .social)
def families : List Family := [fam1]

def notes26 (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "SDSS employer 7.09 % + 7.10 % + 1.10 % up to the 2026 caps (annual sums of the monthly caps, January at the 1.4.2025 step: even monthly pay assumed); SRL at the lowest risk factor"

-- guards: the caps are the sums of the monthly caps; above the 2026 cap the 2026 cap binds; between the 2025 and the
-- 2026 caps 2026 charges more than 2025; below the 2025 caps both years agree
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard topeSvds26 == 433496 + 11 * 464460 && topeSfs26 == 216748 + 11 * 232230 && topeSrl26 == (8669920 + 11 * 9289200) / 100
#guard svds26.amount 9000000 == svds26.amount topeSvds26 && sfs26.amount 9000000 == sfs26.amount topeSfs26 && srl26.amount 9000000 == srl26.amount topeSrl26
#guard svds26.amount 5542556 > svds.amount 5542556 && sfs26.amount 2771278 > sfs.amount 2771278 && srl26.amount 1108511 > srl.amount 1108511
#guard svds.amount 5542556 == svds.amount topeSvds
#guard sfs26.amount 1000000 == 70900 && svds26.amount 1000000 == 71000 && srl26.amount 1000000 == 11000

end DoGlobal.Y2026.Social
