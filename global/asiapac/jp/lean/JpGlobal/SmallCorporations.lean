import JpGlobal.Corporate
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
/-!
Supply statutory size/parent/period facts before every corporate family, including
the existing Cover replacement of the base Corporate family. Otherwise the base
family's eligibility calculation is bypassed. Source: Corporate.corporationFacts;
official e-Gov asof2025-07-01 and2026-07-01; hashes in XK1/sources.
-/
namespace JpGlobal.SmallCorporations
open TaxKernel TaxKernel.Global Lean
def adjust (g : CanonGlobal) : CanonGlobal :=
  if g.entity != .company then g else
  let co := Corporate.corporationFacts g
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let j := j.setObjVal! TaxKernel.K.«flags».name (toJson co.flags)
  let j := if TaxKernel.K.«paidUpCapital».int j (TaxKernel.K.«capital».int j) > 100000000 then
    j.setObjVal! TaxKernel.K.«small».name (Json.bool false) else j
  { g with company := co, raw := g.raw.setObjVal! TaxKernel.K.«company».name j }
def wrapF (f : Family) : Family := { f with run := fun a g p => f.run a (adjust g) p }
def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapF }
def dated (d : DatedModel) : DatedModel := { d with base := wrap d.base, years := d.years.map wrap }
end JpGlobal.SmallCorporations
