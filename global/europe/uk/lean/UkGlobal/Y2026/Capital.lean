import UkGlobal.ChargeIds
import UkGlobal.Capital
import UkGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import UkGlobal.FamilyIds

/-!
# United Kingdom 2026-27: 1100 CGT on disposals, stacked on the 2026-27 PIT

TCGA 1992 ss. 1H (18 % / 24 %), 222-223 and the annual exempt amount (£3,000) are not amended by FA 2026 (research
`y2026/research/uk.json`: contents and ss. 1-4, 9, 11, 12, 65, 89-92, 97 read). The stack is the 2026-27 PIT
(`pitOf26`: bands frozen, dividend rates 10.75 % / 35.75 %), so the family is rewritten, not reused.
-/

namespace UkGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global UkGlobal.Capital

/-- Temporary non-residence (2 Dec 2026). TCGA 1992 s. 1M (1): a gain or loss accruing to an individual «who is
temporarily non-resident» in the temporary period of non-residence «is treated instead as accruing to the individual
in the period of return», unless the asset is excluded by s. 1N (assets acquired in that period). FA 2013 Sch. 45
para. 110 (1): temporarily non-resident needs (c) sole UK residence in at least 4 of the 7 tax years before the year
of departure and (d) «the temporary period of non-residence is 5 years or less». So a disposal made while abroad is
charged in the year of return only inside those limits. Disposal keys: `accruedWhileNonResident` true (the line is
the year of return), `yearsNonResident` or `monthsNonResident` (length of the period), `residentFourOfSevenBefore`
(absent: true), `acquiredWhileNonResident` (s. 1N). Such a disposal is left out of the year's gains when the period
is longer than 5 years, the 4-of-7 test fails or the asset was acquired while abroad. No key: charged as before. -/
def notChargedOnReturn (j : Lean.Json) : Bool :=
  TaxKernel.K.«accruedWhileNonResident».bool j &&
    (let m := if TaxKernel.K.«monthsNonResident».int j > 0 then TaxKernel.K.«monthsNonResident».int j else 12 * TaxKernel.K.«yearsNonResident».int j
     m > 60 || !TaxKernel.K.«residentFourOfSevenBefore».bool j true || TaxKernel.K.«acquiredWhileNonResident».bool j)

def chargeable (g : CanonGlobal) : List Disposal :=
  let raw := TaxKernel.K.«disposals».arr g.raw
  (g.disposals.zipIdx.filter fun (_, i) => !notChargedOnReturn (raw.getD i Lean.Json.null)).map (·.1)

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || (chargeable g).isEmpty then [] else
  let ds := chargeable g
  let x := gains ds
  [charge .pit "Capital gains tax (disposals, stacked on the 2026-27 PIT)" (isum (ds.map (·.gain))) (fun _ => x)
     (fun _ => stackedTax (Y2026.pitOf26 args) g.household { capitalGains := x }) (event := "disposals") (onDisposal := true) (chargeId := some UkGlobal.ChargeIds.CapitalGainsTax)
     (statute := "TCGA 1992 ss. 1H, 222-223 (not amended by FA 2026); rates, bands and annual exempt amount of the 2026-27 PIT")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 CGT on disposals", id := some UkGlobal.FamilyIds.fam1100CgtOnDisposals, covers := [],
     run := fun args g prev => charges args g }]

end UkGlobal.Y2026.Capital
