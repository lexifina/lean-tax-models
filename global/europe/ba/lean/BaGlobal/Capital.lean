import BaGlobal.Pit
import TaxKernel.Global2

/-!
# BA 2025 and 2026: share disposals (FBiH PIT)


Official PIT text: https://www.fmf.gov.ba/Content/Open/102395?n=Zakon_o_porezu_na_dohodak.pdf ; held copy europe/ba/law/fmf_102395_zakon_o_porezu_na_dohodak.pdf, PDF metadata date 2024-09-30, SHA-256 65a991eeb42b77c95a4dd1dfb2188451c1241b9056af066f4b95e2eadd582cfc. The official FMF opinion cites the PIT Act amendment series through Official Gazette FBiH 65/13.
Official FMF opinion on transfer of ownership interests: https://www.fmf.gov.ba/Content/Open/102552 ; held copy europe/ba/law/fmf_102552_opce_porezno_misljenje_otudenje_udjela.pdf, dated 2025-04-30 in PDF metadata, SHA-256 276e7673f4b14a8eacdb505c48663089cc1335b23d139315f1d69139153bd3c2.
The opinion treats compensated transfers of shares and company capital interests as income from property rights under Article 21. Conditions: individual transferor; consideration; listed or unlisted shares. Proceeds/market value, indexed acquisition cost, and actual deductible costs use the disposal inputs (proceeds, indexBp, cost, costs). The PIP-1034 filing obligation is not modelled; other asset disposals remain unsupported. The 2026 FBiH PIT plan records Articles 9 and 21 unchanged through 2026-11, so the rule carries over unchanged.
-/

namespace BaGlobal.Capital
open TaxKernel TaxKernel.Global


def shareDisposal : StackRule :=
  { name := "1100 Share disposal income (property rights; FBiH PIT)",
    statute := "Zakon o porezu na dohodak FBiH, čl. 21(1): \"Prihod od imovinskih prava uključuje prihode ostvarene otuđenjem, odnosno prodajom, ustupanjem, zamjenom ili drugim prijenosom, uz naknadu, autorskih prava, patenata, licenci, franšiza i ostale imovine koja se sastoji samo od prava.\" FMF opinion (2025) applies this to share and capital-interest transfers; čl. 21(3)-(4) provides market-value proceeds, acquisition value indexed by industrial producer prices, and actual deductible sale expenses. Rate, čl. 9: \"Porez na dohodak plaća se po stopi od 10%.\" (2025; same in 2026 under the FBiH PIT year plan).",
    gainKinds := [.listedShares, .unlistedShares],
    gainRule := { indexCost := true },
    into := .selfEmployment }

/-- Zakon o porezu na dohodak FBiH čl. 32 (4): "Porez na dohodak od otuđenja nekretnina i imovinskih prava plaćaju porezni
obveznici na svaki takav pojedinačno ostvareni dohodak ... primjenom stope od 10%. Plaćeni porez smatra se konačnom
poreznom obavezom i ovaj dohodak porezni obveznik ne unosi u godišnju poreznu prijavu." The tax on a share disposal is
therefore 10 % of each gain (čl. 21 (3): proceeds less the indexed acquisition value, less actual costs), final: no
personal deduction of čl. 24 and no set-off against a business loss or other income of the annual return (before: the
gain was stacked on the annual income, so a person without pay got the deduction against it). A household
`capitalGains` total given without disposal records is such a gain of the year. -/
def shareDisposalFlat : Family :=
  { name := "1100 Share disposal income (property rights; FBiH PIT)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let st := "Zakon o porezu na dohodak FBiH čl. 21 (1), (3), čl. 32 (4): 10 % of each gain, final, not in the annual return; FMF opće porezno mišljenje 28.4.2025 (shares and capital interests are property rights)"
      let recs := (g.disposals.zipIdx.filter (fun (d, _) => d.kind.isShares)).filterMap fun (d, i) =>
        let gain := shareDisposal.gainRule.gain d.indexBp 10000 d
        if gain ≤ 0 then none else
        some (charge .pit "1100 Share disposal income (property rights; FBiH PIT)" gain id (fun x => divR .halfUp (x * 1000) BP)
          (event := s!"disposal {i + 1}") (onDisposal := true) (statute := st))
      let agg := if g.disposals.isEmpty && g.household.capitalGains > 0 then
        [charge .pit "1100 Share disposal income (property rights; FBiH PIT)" g.household.capitalGains id
          (fun x => divR .halfUp (x * 1000) BP) (event := "household capitalGains") (statute := st)] else []
      recs ++ agg }

/- Zakon o porezu na dohodak FBiH čl. 21 (3), 32 (4) « primjenom stope od 10% »: listed shares sold for 123 457, cost
   23 456, no index: gain 100 001, tax 10 000,1 -> 10 000 (half up). Household capitalGains 54 321 without records:
   5 432,1 -> 5 432. -/
-- provenance: statute (Zakon o porezu na dohodak FBiH čl. 32 (4) « primjenom stope od 10% »; law/fmf_102395_zakon_o_porezu_na_dohodak.txt)
#guard (shareDisposalFlat.run [] { id := "h", household := { id := "h" }, disposals := [{ kind := .listedShares, proceeds := 123457, cost := 23456 }] } []).map (·.due) == [10000]
#guard (shareDisposalFlat.run [] { id := "h", household := { id := "h", capitalGains := 54321 } } []).map (·.due) == [5432]

def families : List Family := [shareDisposalFlat]

def absent : List Absent := []

def notes : List String :=
  ["1100 FBiH PIT share disposals: compensated transfers only; proceeds less indexed acquisition value and actual deductible expenses; non-share disposals and PIP-1034 filing are not modelled."]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household && g.disposals.any (fun d => !d.kind.isShares) then
    ["1100 Non-share gains of individuals on property disposals: not modelled (listed and unlisted share transfers are separately modelled as property-right income under FBiH PIT Arts. 9 and 21)."]
   else [])

end BaGlobal.Capital
