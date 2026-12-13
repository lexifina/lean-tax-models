import TaxKernel.Global.Master
import AmerCommon.Basic

/-!
# BrGlobal.ChargeIds (L057, reviewer D16 2026-12-12)

The typed identities of the IRPJ and CSLL charges that later rules of the model pick (the lucro presumido filter of
`Cover.wrapFam`, the Simples Nacional replacement of `SharedWiring.wrapModel`, the first-quarter CSLL split of
`CxeConcepts`). The rules that make them set the id; the picking rules test it, never the text of `c.tax`, which stays
the printed label. IRPJ: the ordinary CIT charge of `AmerCommon.corpFamily` (`AmerCommon.corpCitId`; in this model only
the "1200 IRPJ" family is a `corpFamily`) and the lucro presumido IRPJ (`irpjPresumido`); CSLL: both CSLL makers of
`Corporate.citFamilyFor` and the lucro presumido CSLL (`csll`). Never printed.
-/

namespace BrGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "CSLL" (every maker: `Corporate.citFamilyFor` (2) and `Cover` lucro presumido) -/
def csll : ChargeId := ⟨"BrGlobal.csll"⟩

/-- the lucro presumido charge printed as "IRPJ" (`Cover`) -/
def irpjPresumido : ChargeId := ⟨"BrGlobal.irpjPresumido"⟩

/-- an IRPJ charge: the `corpFamily` CIT charge or the lucro presumido IRPJ (typed; the tax text is not read) -/
def isIrpj (ch : Charge) : Bool := ch.isId AmerCommon.corpCitId || ch.isId irpjPresumido

/-- a CSLL charge (typed; the tax text is not read) -/
def isCsll (ch : Charge) : Bool := ch.isId csll

end BrGlobal.ChargeIds
