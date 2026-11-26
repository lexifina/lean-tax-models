import PkGlobal.Model
import TaxKernel.Global2.MultiYear

/-! # Statutory source-of-funds treatment

An unexplained amount is included in ordinary taxable income.  A qualifying foreign remittance is excluded only up
to the statutory annual limit.  Both facts are amounts established after the statute's evidence tests.  Absent or
zero unexplained income is neutral.
-/
namespace PkGlobal.SourceOfFundsConcepts
open TaxKernel TaxKernel.Global Lean

def unexplained (c : Canon) : Int := pos (intField c.raw "unexplainedIncome")
def remittance (c : Canon) : Int := pos (intField c.raw "qualifyingForeignRemittance")
def remittanceLimit : Int := 5000000
def taxable (c : Canon) : Int := unexplained c - min (unexplained c) (min (remittance c) remittanceLimit)
def active (c : Canon) : Bool := unexplained c > 0

def addFirst (x : Int) : List Adult → List Adult
  | [] => []
  | a :: rest => { a with selfEmployment := a.selfEmployment + x } :: rest

def adjusted (c : Canon) : Canon :=
  let x := taxable c
  let adults := arrField c.raw "adults"
  let raw := if adults.isEmpty then c.raw else
    c.raw.setObjVal! "adults" (Json.arr (adults.modify 0 fun a =>
      a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + x))))
  { c with adults := addFirst x c.adults, raw := raw }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => if active c then m.pit args (adjusted c) else m.pit args c }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end PkGlobal.SourceOfFundsConcepts
