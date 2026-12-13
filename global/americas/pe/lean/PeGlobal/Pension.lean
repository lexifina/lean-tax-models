import TaxKernel.Global2
import PeTax.Legacy
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Peru: pensions originating in personal work, 2025 and 2026

SUNAT TUO LIR (D.S. 179-2004-EF), art. 18, income exclusion (d),
incorporated by Ley 27356 art. 3 (18 October 2000):
"Las rentas vitalicias y las pensiones que tengan su origen en el trabajo
personal, tales como jubilación, montepío e invalidez."
https://www.sunat.gob.pe/legislacion/renta/ley/capiv.pdf
Fetched 26 November 2026, SHA256
a8c8b7bbd9cb664362cf1eb824d459e7fc247037fd4fcf9fa9a87f9abb339e82.
The current official text retains this exclusion without a year-end limit.

An adult's pePensionFromPersonalWork=true affirms that the entire pension
aggregate has this origin. Only that aggregate is removed from taxable
income; wages, self-employment and capital income retain their ordinary
rules. Other annuities and an unclassified pension retain the prior route.
This layer also supplies the adjusted household to families whose captured
PIT function computes additional income. The global output still uses the
original household for gross income and net income.
-/

namespace PeGlobal.Pension
open TaxKernel TaxKernel.Global Lean

def qualifies (a : Json) : Bool :=
  TaxKernel.K.«pePensionFromPersonalWork».bool a false && TaxKernel.K.«pension».int a 0 > 0

def active (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && (TaxKernel.K.«adults».arr c.raw).any qualifies

def adjust (c : HouseholdLine) : HouseholdLine :=
  if !active c then c else
  let adults := (TaxKernel.K.«adults».arr c.raw).map fun a =>
    if qualifies a then a.setObjVal! TaxKernel.K.«pension».name (toJson (0 : Int)) else a
  match parseCanon (c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr adults)) with
  | .ok h => h
  | .error _ => c

def adjustGlobal (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company || !active g.household then g else
  let h := adjust g.household
  let raw := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok (.obj _) => g.raw.setObjVal! TaxKernel.K.«household».name h.raw
    | _ => h.raw
  { g with household := h, raw := raw }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c => m.pit args (adjust c),
    families := m.families.map fun f =>
      { f with run := fun args g previous => f.run args (adjustGlobal g) previous },
    unsupported := fun args g => m.unsupported args (adjustGlobal g) ++
      (if g.entity != .company && active g.household then
        ["LIR art.18 income exclusion(d), 2025/2026: pePensionFromPersonalWork affirms the entire adult pension originates in personal work (retirement, survivor or disability pension); excluded from income tax. Other annuities and unclassified pensions need their origin established."]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

def legacyMain (args : List String) : IO UInt32 :=
  TaxKernel.worldMain { PeTax.country with
    compute := fun c => PeTax.out (adjust c),
    computeWith := fun options c => PeTax.country.computeWith options (adjust c) } args

end PeGlobal.Pension
