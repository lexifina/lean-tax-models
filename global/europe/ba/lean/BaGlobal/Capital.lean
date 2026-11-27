import BaGlobal.Pit
import TaxKernel.Global2

/-!
# BA 2025 and 2026: share disposals (FBiH PIT)


Official PIT text: https://www.fmf.gov.ba/Content/Open/102395?n=Zakon_o_porezu_na_dohodak.pdf ; copy, PDF metadata date 2024-09-30, SHA-256 65a991eeb42b77c95a4dd1dfb2188451c1241b9056af066f4b95e2eadd582cfc. The official FMF opinion cites the PIT Act amendment series through Official Gazette FBiH 65/13.
Official FMF opinion on transfer of ownership interests: https://www.fmf.gov.ba/Content/Open/102552 ; copy, dated 2025-04-30 in PDF metadata, SHA-256 276e7673f4b14a8eacdb505c48663089cc1335b23d139315f1d69139153bd3c2.
The opinion treats compensated transfers of shares and company capital interests as income from property rights under Article 21. Conditions: individual transferor; consideration; listed or unlisted shares. Proceeds/market value, indexed acquisition cost, and actual deductible costs use the disposal inputs (proceeds, indexBp, cost, costs). The PIP-1034 filing obligation is not modelled; other asset disposals remain unsupported. The 2026 FBiH PIT plan records Articles 9 and 21 unchanged through 2026-11, so the rule carries over unchanged.
-/

namespace BaGlobal.Capital
open TaxKernel TaxKernel.Global

def families : List Family := []

def shareDisposal : StackRule :=
  { name := "1100 Share disposal income (property rights; FBiH PIT)",
    statute := "Zakon o porezu na dohodak FBiH, čl. 21(1): \"Prihod od imovinskih prava uključuje prihode ostvarene otuđenjem, odnosno prodajom, ustupanjem, zamjenom ili drugim prijenosom, uz naknadu, autorskih prava, patenata, licenci, franšiza i ostale imovine koja se sastoji samo od prava.\" FMF opinion (2025) applies this to share and capital-interest transfers; čl. 21(3)-(4) provides market-value proceeds, acquisition value indexed by industrial producer prices, and actual deductible sale expenses. Rate, čl. 9: \"Porez na dohodak plaća se po stopi od 10%.\" (2025; same in 2026 under the FBiH PIT year plan).",
    gainKinds := [.listedShares, .unlistedShares],
    gainRule := { indexCost := true },
    into := .selfEmployment }

def absent : List Absent := []

def notes : List String :=
  ["1100 FBiH PIT share disposals: compensated transfers only; proceeds less indexed acquisition value and actual deductible expenses; non-share disposals and PIP-1034 filing are not modelled."]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household && g.disposals.any (fun d => !d.kind.isShares) then
    ["1100 Non-share gains of individuals on property disposals: not modelled (listed and unlisted share transfers are separately modelled as property-right income under FBiH PIT Arts. 9 and 21)."]
   else [])

end BaGlobal.Capital
