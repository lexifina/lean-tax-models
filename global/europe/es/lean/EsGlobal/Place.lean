import TaxKernel.Global2.InputVocab
/-!
# EsGlobal.Place (L057, reviewer D9 2026-12-12)
The places the Spanish rules name in a line's `region` text, read once: the autonomous community (ITP, ISD: the forms
the rules accepted, the same lists in every rule) and the municipality by INE code (IBI / IVTM: Elx 03065, Torrevieja
03133). The rules compare constructors (they compared the text); any other text is `other`, kept as given.
-/
namespace EsGlobal

inductive EsCommunity where
  | andalucia | aragon | asturias | illesBalears | canarias
  | cantabria | castillaLaMancha | castillaYLeon | cataluna | extremadura
  | galicia | murcia | laRioja | comunitatValenciana
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def EsCommunity.ofText : String → EsCommunity
  | "Andalucía" | "Andalucia" | "AN" => .andalucia
  | "Aragón" | "Aragon" | "AR" => .aragon
  | "Asturias" | "Principado de Asturias" | "AS" => .asturias
  | "Illes Balears" | "Islas Baleares" | "Baleares" | "Balears" | "IB" => .illesBalears
  | "Canarias" | "Islas Canarias" | "CN" => .canarias
  | "Cantabria" | "CB" => .cantabria
  | "Castilla-La Mancha" | "Castilla La Mancha" | "CM" => .castillaLaMancha
  | "Castilla y León" | "Castilla y Leon" | "CL" => .castillaYLeon
  | "Cataluña" | "Cataluna" | "Catalunya" | "Catalonia" | "CT" => .cataluna
  | "Extremadura" | "EX" => .extremadura
  | "Galicia" | "GA" => .galicia
  | "Murcia" | "Región de Murcia" | "Region de Murcia" | "MC" => .murcia
  | "La Rioja" | "Rioja" | "RI" => .laRioja
  | "Comunitat Valenciana" | "Comunidad Valenciana" | "Valencia" | "València" | "VC" => .comunitatValenciana
  | t => .other t

inductive EsMunicipality where
  | elx | torrevieja
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def EsMunicipality.ofText : String → EsMunicipality
  | "03065" => .elx | "03133" => .torrevieja | t => .other t

-- provenance: regression (the readers on every accepted form and on other text)
#guard ["Andalucía", "Andalucia", "AN", "Aragón", "Aragon", "AR", "Asturias", "Principado de Asturias", "AS", "Illes Balears", "Islas Baleares", "Baleares", "Balears", "IB", "Canarias", "Islas Canarias", "CN", "Cantabria", "CB", "Castilla-La Mancha", "Castilla La Mancha", "CM", "Castilla y León", "Castilla y Leon", "CL", "Cataluña", "Cataluna", "Catalunya", "Catalonia", "CT", "Extremadura", "EX", "Galicia", "GA", "Murcia", "Región de Murcia", "Region de Murcia", "MC", "La Rioja", "Rioja", "RI", "Comunitat Valenciana", "Comunidad Valenciana", "Valencia", "València", "VC"].all (fun t => !(EsCommunity.ofText t matches .other _))
  && EsCommunity.ofText "Madrid" == .other "Madrid" && EsCommunity.ofText "andalucia" == .other "andalucia"
  && EsMunicipality.ofText "03065" == .elx && EsMunicipality.ofText "03133" == .torrevieja && EsMunicipality.ofText "3065" == .other "3065"

/-- L057 (reviewer D10 2026-12-12): every `region` of the line (assets, purchases, the company, its vehicles) that this
reader does not declare, named in `"assumedInputs"`: no rule of the model by place meets it (before, it was silently
none of the places). -/
def placeNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "EsCommunity / EsMunicipality (the autonomous communities and the INE municipality codes the Spanish rules name)" (fun r => !(EsCommunity.ofText r matches .other _) || !(EsMunicipality.ofText r matches .other _)) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "Galicia" } }).isEmpty

end EsGlobal
