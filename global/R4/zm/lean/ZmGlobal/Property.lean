import R4Common
import TaxKernel.Global2

/-! # ZM 2025: Property (P5; generator spec R4/specs/pkgs/zm.json; updated by ownzm for Act No. 27 of 2024)

Property Transfer Tax on land, buildings, and unlisted domestic shares (8 % of the realised value, charged on the transferor):
* Property Transfer Tax Act Cap. 340 (sha256 `d7c79e57b4112fe3a06812505591bdc62fa4eed806a87385c0c835063b2425e3`):
  - s. 2 (1): `"land" includes any building, structure or other improvement thereon`; `"property" means— (a) any land in the Republic; (b) any share issued by a company incorporated in the Republic`;
  - s. 4 (1): `Whenever any property is transferred, there shall be charged upon, and collected from, the person transferring such property a property transfer tax in accordance with the provisions of this Act.`
  - s. 5 (1)-(2): realised value is open market value (and for shares, the greater of open market value or nominal value).
* Property Transfer Tax (Amendment) Act No. 27 of 2024 (assent 20 Dec 2024, sha256 `e335c70a541f23329a8c9f4cd562d603c81b2ee6714bd9958e20885dd18b7711`):
  - s. 1 (2): `This Act shall come into operation on 1st January, 2025.`
  - s. 3 (replacing s. 4 (2)): `(2) The rate of tax is— (a) ten percent of the realised value in respect of a mining right for a mining licence; (b) eight percent of the realised value in respect of a mining right for an exploration licence; (c) ten percent of the realised value in respect of a mineral processing licence; (d) eight percent of the realised value in respect of land; (e) eight percent of the realised value in respect of shares; and (f) eight percent of the realised value in respect of intellectual property.`
* LuSE-listed shares exemption: confirmed by official ZRA Tax Information page (sha256 `c8fa8ff6ba422a9318ab045c9bd7a68c8ccec97d6b2b7419ef36ca9d2006422d`): `"Shares or stocks listed on a recognised stock exchange and registered under the Securities Act, such as the Lusaka Securities Exchange (LuSE)."`
* Unchanged for 2026: Property Transfer Tax (Amendment) Act No. 21 of 2025 (in operation 1 Jan 2026, sha256 `023ddcbfd15176ee9b6fab18646181022ad89831aad803b15e8ee8ad2623e691`) amends only s. 5 (2B) (3-year group reorganisation) and s. 6 (1) (h) (surrender/forfeiture of shares). -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

def ptt : Family :=
  { name := "4400 Property Transfer Tax on land and buildings (8 % of the realised value, charged on the transferor)",
    covers := [.transactions],
    run := fun _ g _ =>
      (g.disposals.zipIdx).filterMap fun (d, i) =>
        if [.home, .realEstate, .land].contains d.kind then
          some (charge .transactions "Property Transfer Tax on land and buildings (8 % of the realised value, charged on the transferor)"
            d.proceeds id (fun y => divR .down (800 * pos y) 10000)
            (event := s!"disposal {i + 1}")
            (statute := "Property Transfer Tax Act Cap. 340 s. 4 (1)-(2) (d) as amended by Property Transfer Tax (Amendment) Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025; unchanged 2026 per Act No. 21 of 2025): 8 % of realised value on land (incl. buildings/improvements), charged on the transferor"))
        else if d.kind == .unlistedShares && !d.listed then
          some (charge .transactions "Property Transfer Tax on unlisted Zambian shares (8 % of the realised value, charged on the transferor)"
            d.proceeds id (fun y => divR .down (800 * pos y) 10000)
            (event := s!"disposal {i + 1}")
            (statute := "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (e) as amended by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025; unchanged 2026 per Act No. 21 of 2025): 8 % of realised value on unlisted shares, charged on the transferor; LuSE-listed shares exempt"))
        else none }

def pttT : CanonGlobal := { id := "h", household := { id := "h" }, disposals := [{ kind := .home, proceeds := 1000000, cost := 0 }, { kind := .home, proceeds := 250000000, cost := 0 }, { kind := .unlistedShares, proceeds := 500000, cost := 100000 }, { kind := .listedShares, proceeds := 500000, cost := 100000 }], purchases := [{ kind := .home, price := 1000000 }] }
#guard ((ptt.run [] pttT []).map (·.due)) == [80000, 20000000, 40000]

/-- Property Transfer Tax (8 %) on transfers of unlisted shares issued by a company incorporated in Zambia
(`securitiesTrades` optional record: `kind = "share"`, `domestic = true`, `listed = false`, `side = "sell"`).
LuSE-listed shares (`listed = true`), foreign shares (`domestic = false`), and buyer side (`side = "buy"`) bear 0.
Absent by default (`securitiesTrades` absent => no charges). -/
def pttShareLevies : List RecordLevy := [
  { list := .securitiesTrades
    oecd := .transactions
    tax := "Property Transfer Tax on unlisted Zambian shares (8 %, transferor)"
    kinds := ["share"]
    conds := [.flag "domestic" true, .flag "listed" false, .textOr "side" ["sell"] "buy"]
    base := .field "value"
    rate := { bands := [{ rateNum := 800 }], rateDen := 10000 }
    statute := "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (e) (as amended by Act No. 27 of 2024 s. 3, in operation 1 Jan 2025; unchanged 2026 per Act No. 21 of 2025): 8 % on transfer of unlisted domestic shares, paid by transferor; shares listed on a recognised exchange (LuSE) exempt" }
]

def pttShares : Family :=
  recordLevyFamily "4400 Property Transfer Tax on unlisted Zambian shares (8 % of realised value, transferor)" pttShareLevies

def pttShareT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

#guard ((pttShares.run [] (pttShareT "{\"id\":\"s1\",\"household\":{\"id\":\"s1\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":true,\"listed\":false,\"side\":\"sell\"}]}") []).map (·.due)) == [80000]
#guard ((pttShares.run [] (pttShareT "{\"id\":\"s2\",\"household\":{\"id\":\"s2\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":true,\"listed\":true,\"side\":\"sell\"}]}") []).map (·.due)) == []
#guard ((pttShares.run [] (pttShareT "{\"id\":\"s3\",\"household\":{\"id\":\"s3\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":false,\"listed\":false,\"side\":\"sell\"}]}") []).map (·.due)) == []
#guard ((pttShares.run [] (pttShareT "{\"id\":\"s4\",\"household\":{\"id\":\"s4\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":true,\"listed\":false,\"side\":\"buy\"}]}") []).map (·.due)) == []
#guard ((pttShares.run [] pttT []).map (·.due)) == []

def propertyNotes (g : CanonGlobal) : List String :=
  recordLevyNotes pttShareLevies g

end ZmGlobal
