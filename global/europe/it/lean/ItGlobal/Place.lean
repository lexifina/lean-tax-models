import TaxKernel.Global2.InputVocab
/-!
# ItGlobal.Place (L057, reviewer D9 2026-12-12)
The places the Italian rules name in a line's `region` text, read once by `ItPlace.ofText` (they tested the text rule by
rule): a `FOREIGN:<country>` marker (IVIE / IVAFE, case as written), Emilia-Romagna (IRAP: `emilia-romagna`,
`emilia romagna`, `it-45`, `er` in any case, untrimmed, as `isER` read it), Roma Capitale (IMU: `roma`, `rome`,
`roma capitale`, `lazio / roma capitale`, trimmed, any case, as `representedImuRegion` read it), unstated (empty or
blank, as the IMU rule read it); any other text is `other`, kept as given.
-/
namespace ItGlobal

inductive ItPlace where
  | unstated | roma | emiliaRomagna
  | foreign (rest : String)
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def ItPlace.ofText (r : String) : ItPlace :=
  if r.startsWith "FOREIGN:" then .foreign ((r.drop 8).toString) else
  if ["emilia-romagna", "emilia romagna", "it-45", "er"].contains r.toLower then .emiliaRomagna else
  let t := r.trimAscii.toString.toLower
  if t == "" then .unstated
  else if ["roma", "rome", "roma capitale", "lazio / roma capitale"].contains t then .roma
  else .other r

def ItPlace.isForeign : ItPlace → Bool
  | .foreign _ => true | _ => false

-- provenance: regression (the reader on the forms the rules accepted)
#guard ["FOREIGN:FR", "Emilia-Romagna", "ER", "IT-45", "emilia romagna", " Roma ", "ROME", "Lazio / Roma Capitale", "", "  ",
  " er", "Milano", "foreign:FR"].map ItPlace.ofText ==
  [.foreign "FR", .emiliaRomagna, .emiliaRomagna, .emiliaRomagna, .emiliaRomagna, .roma, .roma, .roma, .unstated, .unstated,
   .other " er", .other "Milano", .other "foreign:FR"]

/-- the region samples the equivalence guards below run on: every accepted form, case and blank variants, markers -/
def placeSamples : List String :=
  ["", " ", "  ", "roma", "Roma", " ROMA ", "rome", "roma capitale", "Roma Capitale", "lazio / roma capitale", "Lazio / Roma Capitale ",
   "emilia-romagna", "Emilia-Romagna", "emilia romagna", "EMILIA ROMAGNA", "it-45", "IT-45", "er", "ER", " er", "er ", "Er",
   "FOREIGN:FR", "FOREIGN:", "FOREIGN:roma", "foreign:FR", " FOREIGN:FR", "Milano", "romagna", "RM", "IT-62", "lazio"]

-- provenance: regression (the typed reads agree with the text tests they replaced, on every sample)
#guard placeSamples.all fun r =>
  (r.startsWith "FOREIGN:" == (ItPlace.ofText r).isForeign) &&
  ((let l := r.toLower; l == "emilia-romagna" || l == "emilia romagna" || l == "it-45" || l == "er") == (ItPlace.ofText r == .emiliaRomagna)) &&
  ((!(r.startsWith "FOREIGN:") && ["", "roma", "rome", "roma capitale", "lazio / roma capitale"].contains r.trimAscii.toString.toLower) ==
    (!(ItPlace.ofText r).isForeign && match ItPlace.ofText r with | .unstated | .roma => true | _ => false))

/-- L057 (reviewer D10 2026-12-12): a place the reader declares (not `other` text). -/
def ItPlace.declared : ItPlace → Bool
  | .other _ => false | _ => true

/-- L057 (reviewer D10 2026-12-12): every `region` of the line (assets, purchases, the company, its vehicles) that this
reader does not declare, named in `"assumedInputs"`: no rule of the model by place meets it (before, it was silently
none of the places). -/
def placeNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "ItPlace (Roma Capitale, Emilia-Romagna in the forms the rules accept, a FOREIGN:<country> marker)" (fun r => (ItPlace.ofText r).declared) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "Roma" } }).isEmpty

end ItGlobal
