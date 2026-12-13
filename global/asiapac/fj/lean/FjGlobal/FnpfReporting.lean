import FjGlobal.MF
import FjGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-!
Fiji FNPF reporting, 2025 and 2026.
FNPF Act 2011 ss 37(4), 37(4A), 39(1), with Act 21 of 2026 s 2.
Original English: "rounded up to the nearest cent" (s 39(1));
"rounded off to the nearest cent" (temporary s 37(4A), from 1 August 2026).
Official URLs, dates, hashes and conditions: owners/FJ/FIXES.md FJ-2026-1
and FNPF_REPORTING_REVIEW.md. The existing monthly statutory functions are
reused without alteration. They assume covered membership, full permitted
recovery and annual wage cents distributed across twelve months.

Keep exact annual member cents in detail. The contract's whole-FJD line uses
nearest FJD per member, half-up at ties, rather than an extra upward rounding.
This output convention is not a statutory rounding rule or a payroll demand.
-/
namespace FjGlobal.FnpfReporting
open TaxKernel TaxKernel.Global Lean

def memberCents (year : Nat) (w : Int) : Int :=
  if w <= 0 then 0 else
  if year == 2026 then
    perPeriodIdx 12 (fun i m => if i < 7 then FjTax26.fnpfMonthCents m
      else FjTax26.fnpfMonthCents26 m) (w * 100)
  else perPeriod 12 FjTax.fnpfMonthCents (w * 100)

def members (year : Nat) (c : HouseholdLine) : List Int :=
  c.adults.map (fun a => memberCents year a.wages)

def displayed (cs : List Int) : Int :=
  sumInts (cs.map (fun cents => divR .halfUp cents 100))

def reportingNote : String :=
  "Annual employee recovery retained in cents; whole-FJD employeeSocial is nearest FJD per member, half-up at ties. Monthly statutory rounding and covered-member assumptions apply"

def extraDetail (cs : List Int) : List (String × Json) :=
  [Out.d "fnpfEmployeeCents" (sumInts cs),
   ("fnpfMemberRecoveryCents", toJson cs),
   Out.dStr "fnpfOutputRounding" reportingNote]

def reportOut (year : Nat) (c : HouseholdLine) (o : Out) : Out :=
  if !(c.adults.any (fun a => a.wages > 0)) then o else
  let cs := members year c
  { o with
    employeeSocial := displayed cs,
    detail := o.detail.map (fun p => if p.1 == "fnpfEmployee" then
      Out.d "fnpfEmployee" (displayed cs) else p) ++ extraDetail cs }

def reportJson (year : Nat) (c : HouseholdLine) (j : Json) : Json :=
  if !(c.adults.any (fun a => a.wages > 0)) then j else
  match j, j.getObjValD TaxKernel.K.«detail».name with
  | .obj _, .obj _ =>
    let cs := members year c
    let detail := (j.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«fnpfEmployee».name (toJson (displayed cs))
    let detail := (extraDetail cs).foldl (fun d p => d.setObjVal! p.1 p.2) detail
    (j.setObjVal! TaxKernel.K.«employeeSocial».name (toJson (displayed cs))).setObjVal! TaxKernel.K.«detail».name detail
  | _, _ => j

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      reportJson (if m.year == 2026 then 2026 else 2025) c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

/-- The canonical legacy interface now selects the existing 2026 calculation
when its input year is 2026; other legacy inputs retain the 2025 calculation. -/
def legacyOut (args : List String) (c : HouseholdLine) : Out :=
  if c.year == 2026 then reportOut 2026 c (FjTax26.country.computeWith args c)
  else reportOut 2025 c (FjTax.country.computeWith args c)

def legacyCountry : Country :=
  { FjTax.country with compute := legacyOut [], computeWith := legacyOut }

def legacyMain (args : List String) : IO UInt32 :=
  TaxKernel.worldMain legacyCountry args

end FjGlobal.FnpfReporting
