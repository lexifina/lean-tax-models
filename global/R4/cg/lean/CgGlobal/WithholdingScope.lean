import CgGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
CG2025 fixed-income withholding instrument scope. Law23-2020 art36,
CGI185terA(2)(c): «à l'exclusion des revenus des obligations».
Original source, year and conditions: owners/CG/INTEREST_INSTRUMENT_SCOPE.md.
Explicit obligation income is uncomputed here, not a tax exemption.
CGI185terC(3), LF2023 art42 item14: actual audiovisual royalty class10%
for2025; separate2026 CGI86D20% is unchanged. SourceROYALTY_CLASS_SCOPE.md.
-/
namespace CgGlobal.WithholdingScope
open TaxKernel TaxKernel.Global Lean

def rawPayments (g : CanonGlobal) : List Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => (TaxKernel.K.«paymentsAbroad».arr j).toList
  | _ => []

def instrument (g : CanonGlobal) (i : Nat) : String :=
  strField ((rawPayments g).getD i Json.null) "cgInterestInstrument"

def excluded (g : CanonGlobal) (p : Payment) (i : Nat) : Bool :=
  p.kind == .interest &&
    !(["", "loan", "deposit", "currentAccount"].contains (instrument g i))

def royaltyClass (g : CanonGlobal) (i : Nat) : String :=
  strField ((rawPayments g).getD i Json.null) "cgRoyaltyClass"

def unknownRoyalty (g : CanonGlobal) (p : Payment) (i : Nat) : Bool :=
  p.kind == .royalty &&
    !(["", "ordinary", "televisionRadioDigitalAudiovisual"].contains (royaltyClass g i))

/-- CGI185terC(1): «taux moyen :10%» (LF65-2020 original38);
C(3) LF2023 art42 item14 lists audiovisual royalties separately. READ2025. -/
def audiovisualWht : Wht :=
  { CgGlobal.whtR with
    rules := CgGlobal.whtR.rules.map fun r =>
      if r.kind != .royalty then r else
      { r with
        rateBp := 1000
        statute := "CGI185terB,C(1),(3), LF2023 art42 item14:10%gross excludingVAT on actual television/radio/digital audiovisual royalty class; owners/CG/ROYALTY_CLASS_SCOPE.md" } }

-- provenance: property (well-formedness of the parameter record)
theorem audiovisualWht_valid : TaxKernel.Global.Wht.wf audiovisualWht = true := by decide

def charges25 (g : CanonGlobal) : List Charge :=
  CgGlobal.citSecCharges g ++ g.company.paymentsAbroad.zipIdx.filterMap fun (p,i) =>
    if excluded g p i || unknownRoyalty g p i then none else
    let w := if p.kind == .royalty && royaltyClass g i == "televisionRadioDigitalAudiovisual"
      then audiovisualWht else CgGlobal.whtR
    some (w.chargeOf p i)

def interestDiagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  g.company.paymentsAbroad.zipIdx.filterMap fun (p,i) =>
    if !excluded g p i then none else
    let why := if instrument g i == "negotiableBond" then
      "negotiable obligation excluded from CGI185terA(2)(c); separate IRVM assessment not computed"
      else "declared interest instrument class not modelled"
    some s!"CG2025 payment {i+1} (interest): {why}; owners/CG/INTEREST_INSTRUMENT_SCOPE.md"

def diagnostics (g : CanonGlobal) : List String :=
  interestDiagnostics g ++ (if g.entity != .company then [] else
    g.company.paymentsAbroad.zipIdx.filterMap fun (p,i) =>
      if !unknownRoyalty g p i then none else
      some s!"CG2025 payment {i+1} (royalty): declared royalty class not modelled; owners/CG/ROYALTY_CLASS_SCOPE.md")

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != "2025" then m else
  { m with
    families := m.families.map fun f =>
      if f.name != CgGlobal.corporate.name then f else
      { f with run := fun _ g _ => if g.entity != .company then [] else charges25 g }
    unsupported := fun a g => m.unsupported a g ++ diagnostics g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CgGlobal.WithholdingScope
