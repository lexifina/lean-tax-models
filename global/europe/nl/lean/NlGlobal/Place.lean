import TaxKernel.Global2.InputVocab
/-!
# NlGlobal.Place (L057, reviewer D11 2026-12-12)
The only rule of the model that reads a `region` is the kernel's vehicle-tax selection (`VehicleTax.region`) over the
2026 motorrijtuigenbelasting authority rows (NlGlobal/Y2026/MrbAuthority.lean: one row per province and fuel, region =
the province code). A region outside those codes selects no provincial row (no opcenten; a grade-C note), so it is
reported in `assumedInputs`. MrbAuthority.lean checks (#guard) that every row's region is one of `nlProvinces`.
-/
namespace NlGlobal

/-- L057 (reviewer D20): the province codes as a closed type; the 2026 authority rows declare their region with a
constructor (`.text`). -/
inductive NlProvince where
  | DR | FL | FR | GL | GR | LI | NB | NH | OV | UT | ZH | ZL
  deriving Repr, DecidableEq, Inhabited, BEq

def NlProvince.text : NlProvince → String
  | .DR => "DR"
  | .FL => "FL"
  | .FR => "FR"
  | .GL => "GL"
  | .GR => "GR"
  | .LI => "LI"
  | .NB => "NB"
  | .NH => "NH"
  | .OV => "OV"
  | .UT => "UT"
  | .ZH => "ZH"
  | .ZL => "ZL"

def NlProvince.all : List NlProvince := [.DR, .FL, .FR, .GL, .GR, .LI, .NB, .NH, .OV, .UT, .ZH, .ZL]

/-- The province codes the 2026 authority rows name (Provinciewet art. 222 opcenten, per province). -/
def nlProvinces : List String := NlProvince.all.map NlProvince.text

-- provenance: regression (the codes are distinct and in the order of the earlier literal list)
#guard nlProvinces == ["DR", "FL", "FR", "GL", "GR", "LI", "NB", "NH", "OV", "UT", "ZH", "ZL"]

/-- The notes: every region of the line (assets, purchases, company, company vehicles) that is not a province code. -/
def placeNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "the province codes of the 2026 MRB authority rows (DR FL FR GL GR LI NB NH OV UT ZH ZL)"
    (fun r => nlProvinces.contains r) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "Utrecht" } }).length == 1
  && (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "UT" } }).isEmpty

end NlGlobal
