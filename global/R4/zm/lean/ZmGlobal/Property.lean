import R4Common
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # ZM 2025: Property (P5; generator spec R4/specs/pkgs/zm.json; updated by ownzm for Act No. 27 of 2024)

Property Transfer Tax on land, buildings, and unlisted domestic shares (8 % of the realised value, charged on the transferor):
* Property Transfer Tax Act Cap. 340 (held `owners/ZM/law/zm_ptt_cap340.pdf`, sha256 `d7c79e57b4112fe3a06812505591bdc62fa4eed806a87385c0c835063b2425e3`):
  - s. 2 (1): `"land" includes any building, structure or other improvement thereon`; `"property" means— (a) any land in the Republic; (b) any share issued by a company incorporated in the Republic`;
  - s. 4 (1): `Whenever any property is transferred, there shall be charged upon, and collected from, the person transferring such property a property transfer tax in accordance with the provisions of this Act.`
  - s. 5 (1)-(2): realised value is open market value (and for shares, the greater of open market value or nominal value).
* Property Transfer Tax (Amendment) Act No. 27 of 2024 (assent 20 Dec 2024, held `owners/ZM/law/zm_ptt_amend_27_2024.pdf`, sha256 `e335c70a541f23329a8c9f4cd562d603c81b2ee6714bd9958e20885dd18b7711`):
  - s. 1 (2): `This Act shall come into operation on 1st January, 2025.`
  - s. 3 (replacing s. 4 (2)): `(2) The rate of tax is— (a) ten percent of the realised value in respect of a mining right for a mining licence; (b) eight percent of the realised value in respect of a mining right for an exploration licence; (c) ten percent of the realised value in respect of a mineral processing licence; (d) eight percent of the realised value in respect of land; (e) eight percent of the realised value in respect of shares; and (f) eight percent of the realised value in respect of intellectual property.`
* LuSE-listed shares exemption: confirmed by official ZRA Tax Information page (held `owners/ZM/law/zm_zra_tax_info_20261023.html`, sha256 `c8fa8ff6ba422a9318ab045c9bd7a68c8ccec97d6b2b7419ef36ca9d2006422d`): `"Shares or stocks listed on a recognised stock exchange and registered under the Securities Act, such as the Lusaka Securities Exchange (LuSE)."`
* Unchanged for 2026: Property Transfer Tax (Amendment) Act No. 21 of 2025 (in operation 1 Jan 2026, held `R4/zm/law/zm_ptt21_2025.pdf`, sha256 `023ddcbfd15176ee9b6fab18646181022ad89831aad803b15e8ee8ad2623e691`) amends only s. 5 (2B) (3-year group reorganisation) and s. 6 (1) (h) (surrender/forfeiture of shares). -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

/-- Realised value for Property Transfer Tax (Cap. 340 s. 5 (1)-(2), held `owners/ZM/law/zm_ptt_cap340.pdf`, sha256 `d7c79e57...`):
s. 5 (1) `"Where the property to be valued is land, the realised value shall be the price at which it could, at the time of its
transfer, reasonably have been sold on the open market as determined by the Commissioner-General."`;
s. 5 (2) `"Where the property to be valued is a share, the realised value shall be the price at which it could, at the time of its
transfer, reasonably have been sold on the open market as determined by the Commissioner-General or its nominal value, whichever is
the greater."` Uses `max (pos d.proceeds) marketValueAtDisposal` when `marketValueAtDisposal` is present on `disposals[i]` (and
`pos d.proceeds` when absent). Unchanged for 2026 per Act No. 21 of 2025 (`R4/zm/law/zm_ptt21_2025.pdf`, sha256 `023ddcbf...`). -/
def pttIsForeclosureLender (g : CanonGlobal) : Bool :=
  -- Cap. 340 s. 5 (5A) (Act No. 27 of 2024 s. 4, in operation 1 Jan 2025; unchanged 2026): financial service provider, building society or money-lender
  let secs := (jsonStrings (g.raw.getObjValD TaxKernel.K.«company».name) "sector").getD []
  let tags := ["bank", "financialServiceProvider", "buildingSociety", "moneyLender"]
  secs.any (fun s => tags.contains s) || g.company.flags.any (fun s => tags.contains s)

def pttDisposalActualPriceOnly (g : CanonGlobal) (rawD : Lean.Json) : Bool :=
  -- Cap. 340 s. 5 (4): immediate family transfer (spouse or child) -> actual price, if any, received
  let rel := TaxKernel.K.«relation».str rawD ""
  let immFam := TaxKernel.K.«immediateFamily».bool rawD false || rel == "spouse" || rel == "child"
  -- Cap. 340 s. 5 (5A) (Act No. 27 of 2024 s. 4): foreclosed property transferred by financial service provider, building society or money-lender -> actual price, if any, received
  let foreclosed := TaxKernel.K.«foreclosed».bool rawD false && pttIsForeclosureLender g
  immFam || foreclosed

/-- Property Transfer Tax disposal-level nil-value / exemption rules (Cap. 340 ss. 5 (2B), 5 (5), 6 (1) (g)-(h);
2026 amendments by Property Transfer Tax (Amendment) Act No. 21 of 2025 ss. 2-3, in operation 1 Jan 2026,
held `R4/zm/law/zm_ptt21_2025.pdf`, sha256 `023ddcbfd15176ee9b6fab18646181022ad89831aad803b15e8ee8ad2623e691`):
* s. 6 (1) (g) (Cap. 340, 2025 & 2026): `"any transfer of property by a shareholder of a company incorporated under
  the Companies Act, if such transfer is his contribution towards the equity of that company"` (`equityContribution = true`).
* s. 6 (1) (h): surrender or forfeiture of shares for no consideration (`surrenderOrForfeiture = true` & `proceeds = 0`);
  in 2026 (Act No. 21 of 2025 s. 3), exempt only where not intended to avoid PTT (`!taxAvoidancePurpose`).
* s. 5 (5) (land, 2025 & 2026): internal group reorganisation transfer of land to a Zambian-resident group company -> nil realised value.
* s. 5 (2B) (shares, 2026 per Act No. 21 of 2025 s. 2): `"this subsection shall only apply where the company transferring
  the shares and the company receiving the shares has been part of the group of companies, which is subject of the group
  reorganisation, for three years or more preceding the transfer"` -> requires `groupYears >= 3` in 2026. -/
def pttDisposalExemptOrNil (is2026 : Bool) (g : CanonGlobal) (d : Disposal) (rawD : Lean.Json) : Bool :=
  let eqContrib := TaxKernel.K.«equityContribution».bool rawD false
  let surrForf := TaxKernel.K.«surrenderOrForfeiture».bool rawD false && d.kind == .unlistedShares && !d.listed && pos d.proceeds == 0 &&
    (!is2026 || !TaxKernel.K.«taxAvoidancePurpose».bool rawD false)
  let isReorg := TaxKernel.K.«groupReorganisation».bool rawD false || TaxKernel.K.«groupReorganization».bool rawD false
  let transfereeRes := match rawD.getObjVal? TaxKernel.K.«transfereeResident».name with | .ok (.bool b) => b | _ => true
  let reorgNil :=
    if !isReorg || g.entity != .company || !transfereeRes then false
    else if [.home, .realEstate, .land].contains d.kind then true
    else if d.kind == .unlistedShares && !d.listed then
      if is2026 then TaxKernel.K.«groupYears».int rawD 0 >= 3 else true
    else false
  eqContrib || surrForf || reorgNil

def pttRealisedValue (g : CanonGlobal) (i : Nat) (d : Disposal) : Int :=
  let rawDs := TaxKernel.K.«disposals».arr g.raw
  let rawD := if h : i < rawDs.size then rawDs[i] else Lean.Json.null
  let p := pos d.proceeds
  if pttDisposalActualPriceOnly g rawD then p
  else
    let mv := pos (TaxKernel.K.«marketValueAtDisposal».int rawD 0)
    if mv > 0 then max p mv else p

/-- Property Transfer Tax Act Cap. 340 s. 6 (1) (a)-(f) (held `owners/ZM/law/zm_ptt_cap340.pdf`, sha256 `d7c79e57...`;
unchanged in 2025 by Act No. 27 of 2024 and in 2026 by Act No. 21 of 2025; confirmed verbatim on live ZRA Tax Information
`owners/ZM/law/zm_zra_tax_info_20261023.html`):
* `"6. (1) The following shall be exempt from the provisions of this Act:"`
  - `(a) the Government;` (`"government"`, `"public"`, `"publicService"`)
  - `(b) any foreign government;` (`"foreignGovernment"`)
  - `(c) such international organisation, foundation or agency as the Minister may approve for the purpose;` (`"internationalOrganisation"`, `"internationalOrganization"`)
  - `(d) any charitable organisation or trust registered as such under the Income Tax Act;` / approved PBO (`"charity"`, `"pbo"`, `"publicBenefitOrganisation"`)
  - `(e) any co-operative society registered under the Co-operative Societies Act;` (`"cooperative"`, `"co-operative"`, `"cooperativeSociety"`)
  - `(f) the various organisations listed in paragraph 5 (1), 5 (2), 5 (2) (a) and 5 (2) (b) of the Second Schedule to the Income Tax Act;`
    (ITA Cap. 323 Second Schedule Part III para 5 (1), held `owners/ZM/law/zm_ita_cap323.pdf`: `(a) local authority`, `(c) registered trade unions`, `(f) approved fund or medical aid society` -> `"localAuthority"`, `"tradeUnion"`, `"pension"`, `"pensionFund"`).
Ordinary commercial transferors and individuals (when no exempt tag is set) remain subject to 8 % PTT. -/
def pttExemptTags : List String :=
  ["government", "public", "publicService", "foreignGovernment",
   "internationalOrganisation", "internationalOrganization",
   "charity", "pbo", "publicBenefitOrganisation",
   "cooperative", "co-operative", "cooperativeSociety",
   "localAuthority", "tradeUnion", "pension", "pensionFund"]

def pttHasExemptTag (tags : List String) : Bool :=
  tags.any (fun s => pttExemptTags.contains s)

def pttExemptTransferor (g : CanonGlobal) : Bool :=
  -- Property Transfer Tax Act Cap. 340 s. 6 (1) (a)-(f) (unchanged 2025 & 2026)
  let secs := (jsonStrings (g.raw.getObjValD TaxKernel.K.«company».name) "sector").getD []
  let ek := TaxKernel.K.«entityKind».str g.raw ""
  pttHasExemptTag secs || pttHasExemptTag g.company.flags || pttExemptTags.contains ek

/-- Property Transfer Tax rate in basis points: Cap. 340 s. 5 as amended by Act No. 27 of 2024 ("eight percent of the realised value"). -/
def pttRateBp : Int := 800

def pttFor (is2026 : Bool := false) : Family :=
  { name := "4400 Property Transfer Tax on land and buildings (8 % of the realised value, charged on the transferor)",
    covers := [.transactions],
    run := fun _ g _ =>
      if pttExemptTransferor g then [] else
      let rawDs := TaxKernel.K.«disposals».arr g.raw
      (g.disposals.zipIdx).filterMap fun (d, i) =>
        let rawD := if h : i < rawDs.size then rawDs[i] else Lean.Json.null
        if pttDisposalExemptOrNil is2026 g d rawD then none else
        let rv := pttRealisedValue g i d
        if [.home, .realEstate, .land].contains d.kind then
          some (charge .transactions "Property Transfer Tax on land and buildings (8 % of the realised value, charged on the transferor)"
            rv id (fun y => divR .down (pttRateBp * pos y) 10000)
            (event := s!"disposal {i + 1}") (onDisposal := true)
            (statute := "Property Transfer Tax Act Cap. 340 ss. 4 (1)-(2) (d), 5 (1), (4), (5), (5A) as amended by Property Transfer Tax (Amendment) Act No. 27 of 2024 ss. 3-4 (in operation 1 Jan 2025; 2026 Act No. 21 of 2025): 8 % of realised value on land (incl. buildings/improvements), charged on the transferor"))
        else if d.kind == .unlistedShares && !d.listed then
          some (charge .transactions "Property Transfer Tax on unlisted Zambian shares (8 % of the realised value, charged on the transferor)"
            rv id (fun y => divR .down (pttRateBp * pos y) 10000)
            (event := s!"disposal {i + 1}") (onDisposal := true)
            (statute := "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (e), 5 (2), (2B), (4), 6 (1) (g)-(h) as amended by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025) & Act No. 21 of 2025 ss. 2-3 (in operation 1 Jan 2026): 8 % of realised value on unlisted shares, charged on the transferor; LuSE-listed shares exempt"))
        else none }

def ptt : Family := pttFor false
def ptt26 : Family := pttFor true

def pttT : CanonGlobal := { id := "h", household := { id := "h" }, disposals := [{ kind := .home, proceeds := 1000000, cost := 0 }, { kind := .home, proceeds := 250000000, cost := 0 }, { kind := .unlistedShares, proceeds := 500000, cost := 100000 }, { kind := .listedShares, proceeds := 500000, cost := 100000 }], purchases := [{ kind := .home, price := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ptt.run [] pttT []).map (·.due)) == [80000, 20000000, 40000]
def pttOmvT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ptt.run [] (pttOmvT "{\"id\":\"m1\",\"household\":{\"id\":\"m1\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":200000,\"marketValueAtDisposal\":1000000}]}") []).map (·.due)) == [80000]
#guard ((ptt.run [] (pttOmvT "{\"id\":\"m2\",\"household\":{\"id\":\"m2\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":100000,\"marketValueAtDisposal\":500000}]}") []).map (·.due)) == [40000]
#guard ((ptt.run [] (pttOmvT "{\"id\":\"m3\",\"household\":{\"id\":\"m3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":1200000,\"marketValueAtDisposal\":1000000}]}") []).map (·.due)) == [96000]
#guard ((ptt.run [] (pttOmvT "{\"id\":\"m4\",\"household\":{\"id\":\"m4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":100000,\"marketValueAtDisposal\":500000}]}") []).map (·.due)) == []

/-- Property Transfer Tax (8 %) on transfers of unlisted shares issued by a company incorporated in Zambia
(`securitiesTrades` optional record: `kind = "share"`, `domestic = true`, `listed = false`, `side = "sell"`).
LuSE-listed shares (`listed = true`), foreign shares (`domestic = false`), and buyer side (`side = "buy"`) bear 0.
Absent by default (`securitiesTrades` absent => no charges). -/
def pttShareLevies : List RecordLevy := [
  { list := .securitiesTrades
    oecd := .transactions
    tax := "Property Transfer Tax on unlisted Zambian shares (8 %, transferor)"
    kinds := ["share"]
    conds := [.flag TaxKernel.K.«domestic» true, .flag TaxKernel.K.«listed» false, .textOr TaxKernel.K.«side» ["sell"] "buy"]
    base := .field "value"
    rate := { bands := [{ rateNum := pttRateBp }], rateDen := 10000 }
    statute := "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (e) (as amended by Act No. 27 of 2024 s. 3, in operation 1 Jan 2025; unchanged 2026 per Act No. 21 of 2025): 8 % on transfer of unlisted domestic shares, paid by transferor; shares listed on a recognised exchange (LuSE) exempt" }
]

def pttShares : Family :=
  let base := recordLevyFamily "4400 Property Transfer Tax on unlisted Zambian shares (8 % of realised value, transferor)" pttShareLevies
  { base with run := fun args g ctx => if pttExemptTransferor g then [] else base.run args g ctx }

def pttShareT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pttShares.run [] (pttShareT "{\"id\":\"s1\",\"household\":{\"id\":\"s1\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":true,\"listed\":false,\"side\":\"sell\"}]}") []).map (·.due)) == [80000]
#guard ((pttShares.run [] (pttShareT "{\"id\":\"s2\",\"household\":{\"id\":\"s2\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":true,\"listed\":true,\"side\":\"sell\"}]}") []).map (·.due)) == []
#guard ((pttShares.run [] (pttShareT "{\"id\":\"s3\",\"household\":{\"id\":\"s3\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":false,\"listed\":false,\"side\":\"sell\"}]}") []).map (·.due)) == []
#guard ((pttShares.run [] (pttShareT "{\"id\":\"s4\",\"household\":{\"id\":\"s4\",\"adults\":[{\"age\":40}]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":true,\"listed\":false,\"side\":\"buy\"}]}") []).map (·.due)) == []
#guard ((pttShares.run [] pttT []).map (·.due)) == []

/-- Property Transfer Tax (8 %) on transfers of land and buildings via kernel 2.15.0 `property.transfers`
(`role = "seller"`, OECD 4400 `transactions`):
* Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (d), 5 (1) as amended by Act No. 27 of 2024 s. 3 (in operation
  1 Jan 2025; unchanged 2026 per Act No. 21 of 2025): 8 % of realised value on land (incl. buildings/improvements),
  charged on the transferor (seller). Buyer side (`role = "buyer"` or omitted) bears 0.
* Absent by default (`property` absent => no charges; `propertyLevyFamily_noProperty`). -/
def pttPropertyTransfers : List TransferLevy := [
  { oecd := .transactions
    tax := "Property Transfer Tax on land and buildings (8 %, seller)"
    base := .price
    side := .seller
    rate := { bands := [{ rateNum := pttRateBp }], rateDen := 10000 }
    bearer := .entity
    statute := "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (d), 5 (1) as amended by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025; unchanged 2026 per Act No. 21 of 2025): 8 % of realised value on land (incl. buildings/improvements), charged on the transferor (seller)" }
]

def pttPropTransfer : Family :=
  let base := propertyLevyFamily "4400 Property Transfer Tax on property transfers (8 %, seller)" [] pttPropertyTransfers
  { base with run := fun args g ctx => if pttExemptTransferor g then [] else base.run args g ctx }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pttPropTransfer.run [] (pttShareT "{\"id\":\"pt1\",\"household\":{\"id\":\"pt1\",\"adults\":[{\"age\":40}]},\"property\":{\"transfers\":[{\"price\":1000000,\"role\":\"seller\"}]}}") []).map (·.due)) == [80000]
#guard ((pttPropTransfer.run [] (pttShareT "{\"id\":\"pt2\",\"household\":{\"id\":\"pt2\",\"adults\":[{\"age\":40}]},\"property\":{\"transfers\":[{\"price\":1000000,\"role\":\"buyer\"}]}}") []).map (·.due)) == []
#guard ((pttPropTransfer.run [] (pttShareT "{\"id\":\"pt3\",\"household\":{\"id\":\"pt3\",\"adults\":[{\"age\":40}]},\"property\":{\"transfers\":[{\"price\":1000000}]}}") []).map (·.due)) == []
#guard ((pttPropTransfer.run [] pttT []).map (·.due)) == []

/-- Property Transfer Tax (8 %, OECD 4400 `transactions`) on gratuitous transfers (gifts and inheritances in `g.transfers`
with `TransferX` `assetKind` / `realPropertyValue`) of Zambian land/buildings or unlisted domestic shares outside immediate family:
* Cap. 340 s. 2 (1) (held `owners/ZM/law/zm_ptt_cap340.pdf`, sha256 `d7c79e57...`): `"immediate family" means a spouse, child,
  duly adopted child or step-child;` (confirmed unchanged in ZRA PTT Guide 2022 p. 2).
* Cap. 340 s. 5 (4): `"Where a person transfers his property to a member of his immediate family, the realised value of such
  property shall be the actual price, if any, received therefor by such person."` => gift (`actual price = 0`) to `.spouse` or
  `.child` has realised value 0 (0 PTT).
* Cap. 340 s. 6 (4): `"Where property devolves upon death, the resulting transfer of such property shall not be liable to tax
  if the transferee is a member of the immediate family of the deceased"` => inheritance to `.spouse` or `.child` exempt (0 PTT).
* Transfers of land (`.home`, `.realEstate`, `.land`, or explicit `realPropertyValue`) or unlisted domestic shares
  (`.unlistedShares`) to non-immediate-family transferees (`.parent`, `.sibling`, `.grandchild`, `.nieceNephew`, `.otherRelative`,
  `.unrelated`, `.charity`) bear 8 % PTT under Cap. 340 ss. 4 (1)-(2) (d)-(e) & 5 (1)-(2) (Act No. 27 of 2024 s. 3; unchanged 2026
  per Act No. 21 of 2025). Movables and LuSE-listed shares (`.listedShares`) bear 0. Transfers without `assetKind` or
  `realPropertyValue` are not assumed to be taxable property: 0 charged and noted in `unsupported`. -/
def pttIsImmediateFamily (r : Relation) : Bool :=
  r == .spouse || r == .child

def pttTransferPart (t : Transfer) (x : TransferX) : Option Int :=
  if let some v := x.realPropertyValue then some (min v (pos t.statutoryValue))
  else match x.assetKind with
    | some k => some (if k.isRealEstate || k == .unlistedShares then pos t.statutoryValue else 0)
    | none => none

def pttGratuitousCharges (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if pttIsImmediateFamily t.relation then none
    else match pttTransferPart t x with
      | some v =>
        if v ≤ 0 then none else
        let due := divR .down (pttRateBp * v) 10000
        if due ≤ 0 then none else
        let kindLabel := if t.kind == .gift then "gift" else "inheritance"
        some (flatCharge .transactions "Property Transfer Tax on gratuitous transfer of land or unlisted shares (8 %, outside immediate family)" due
          (base := v) (event := s!"{kindLabel} {i + 1}") (bearer := .entity)
          (statute := "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (d)-(e), 5 (1)-(2), 5 (4), 6 (4) as amended by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025; unchanged 2026 per Act No. 21 of 2025): 8 % on land or unlisted domestic shares transferred outside immediate family (spouse/child exempt under ss. 5 (4), 6 (4))"))
      | none => none

def pttGratuitousUnknown (g : CanonGlobal) : List String :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if !pttIsImmediateFamily t.relation && (pttTransferPart t x).isNone then
      some s!"4400 Property Transfer Tax (Cap. 340 ss. 4, 5 (4), 6 (4)): transfer {i + 1} does not state whether it consists of Zambian land or unlisted shares (give \"assetKind\" or \"realPropertyValue\"): not charged"
    else none

def pttGratuitous : Family :=
  { name := "4400 Property Transfer Tax on gratuitous transfers of land and unlisted shares (8 %, outside immediate family)",
    covers := [.transactions],
    run := fun _ g _ => if pttExemptTransferor g then [] else pttGratuitousCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"gt1\",\"household\":{\"id\":\"gt1\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"sibling\",\"assetKind\":\"realEstate\"}]}") []).map (·.due)) == [80000]
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"gt2\",\"household\":{\"id\":\"gt2\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\",\"assetKind\":\"realEstate\"}]}") []).map (·.due)) == []
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"gt3\",\"household\":{\"id\":\"gt3\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\",\"assetKind\":\"home\"}]}") []).map (·.due)) == []
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"gt4\",\"household\":{\"id\":\"gt4\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\",\"assetKind\":\"unlistedShares\"}]}") []).map (·.due)) == [80000]
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"gt5\",\"household\":{\"id\":\"gt5\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\",\"assetKind\":\"listedShares\"}]}") []).map (·.due)) == []
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"gt6\",\"household\":{\"id\":\"gt6\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\",\"realPropertyValue\":400000}]}") []).map (·.due)) == [32000]
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"gt7\",\"household\":{\"id\":\"gt7\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}") []).map (·.due)) == []
#guard (pttGratuitousUnknown (pttShareT "{\"id\":\"gt7\",\"household\":{\"id\":\"gt7\",\"adults\":[{\"age\":40}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}")).length == 1
#guard ((pttGratuitous.run [] pttT []).map (·.due)) == []

-- Cap. 340 s. 6 (1) (a)-(f) transferor entity exemptions across all four PTT families; ordinary companies remain taxed at 8 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ptt.run [] (pttOmvT "{\"id\":\"ex1\",\"entity\":\"company\",\"entityKind\":\"pbo\",\"company\":{},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000}]}") []).map (·.due)) == []
#guard ((ptt.run [] (pttOmvT "{\"id\":\"ex2\",\"entity\":\"company\",\"company\":{\"sector\":\"government\"},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":500000}]}") []).map (·.due)) == []
#guard ((pttShares.run [] (pttShareT "{\"id\":\"ex3\",\"entity\":\"company\",\"company\":{\"flags\":[\"cooperative\"]},\"securitiesTrades\":[{\"kind\":\"share\",\"value\":1000000,\"domestic\":true,\"listed\":false,\"side\":\"sell\"}]}") []).map (·.due)) == []
#guard ((pttPropTransfer.run [] (pttShareT "{\"id\":\"ex4\",\"entity\":\"company\",\"company\":{\"sector\":\"localAuthority\"},\"property\":{\"transfers\":[{\"price\":1000000,\"role\":\"seller\"}]}}") []).map (·.due)) == []
#guard ((pttPropTransfer.run [] (pttShareT "{\"id\":\"ex5\",\"entity\":\"company\",\"company\":{\"sector\":\"pensionFund\"},\"property\":{\"transfers\":[{\"price\":1000000,\"role\":\"seller\"}]}}") []).map (·.due)) == []
#guard ((pttGratuitous.run [] (pttShareT "{\"id\":\"ex6\",\"entity\":\"company\",\"entityKind\":\"charity\",\"company\":{},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\",\"assetKind\":\"realEstate\"}]}") []).map (·.due)) == []
#guard ((ptt.run [] (pttOmvT "{\"id\":\"tx1\",\"entity\":\"company\",\"company\":{\"sector\":\"retail\"},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000}]}") []).map (·.due)) == [80000]
#guard ((pttPropTransfer.run [] (pttShareT "{\"id\":\"tx2\",\"entity\":\"company\",\"company\":{\"sector\":\"mining\"},\"property\":{\"transfers\":[{\"price\":1000000,\"role\":\"seller\"}]}}") []).map (·.due)) == [80000]

def propertyNotes (g : CanonGlobal) : List String :=
  if pttExemptTransferor g then [] else
  recordLevyNotes pttShareLevies g ++ propertyLevyNotes [] pttPropertyTransfers g ++ pttGratuitousUnknown g

-- Cap. 340 s. 5 (4) immediate family disposal: actual price received (NOT OMV)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ptt.run [] (pttOmvT "{\"id\":\"fam1\",\"household\":{\"id\":\"fam1\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":200000,\"marketValueAtDisposal\":1000000,\"relation\":\"child\"}]}") []).map (·.due)) == [16000]
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"fam2\",\"household\":{\"id\":\"fam2\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":0,\"marketValueAtDisposal\":1000000,\"relation\":\"spouse\"}]}") []).map (·.due)) == [0]
-- Cap. 340 s. 5 (5A) (Act 27/2024 s. 4): bank/buildingSociety/moneyLender foreclosed property -> actual price received; non-lender still OMV
#guard ((ptt.run [] (pttOmvT "{\"id\":\"fc1\",\"entity\":\"company\",\"company\":{\"sector\":\"bank\"},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":300000,\"marketValueAtDisposal\":1000000,\"foreclosed\":true}]}") []).map (·.due)) == [24000]
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"fc2\",\"entity\":\"company\",\"company\":{\"sector\":\"retail\"},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":300000,\"marketValueAtDisposal\":1000000,\"foreclosed\":true}]}") []).map (·.due)) == [80000]
-- Cap. 340 s. 5 (2B) (Act 21/2025 s. 2, 2026): share group reorganisation requires >= 3 years in group; < 3 years taxed at 8 % in 2026; land s. 5 (5) nil in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ptt.run [] (pttOmvT "{\"id\":\"rg25\",\"entity\":\"company\",\"company\":{},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":1000000,\"groupReorganisation\":true,\"groupYears\":2}]}") []).map (·.due)) == []
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"rg26_lt3\",\"entity\":\"company\",\"company\":{},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":1000000,\"groupReorganisation\":true,\"groupYears\":2}]}") []).map (·.due)) == [80000]
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"rg26_ge3\",\"entity\":\"company\",\"company\":{},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":1000000,\"groupReorganisation\":true,\"groupYears\":3}]}") []).map (·.due)) == []
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"rg26_land\",\"entity\":\"company\",\"company\":{},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000,\"groupReorganisation\":true}]}") []).map (·.due)) == []
-- Cap. 340 s. 6 (1) (g) shareholder equity contribution & s. 6 (1) (h) (Act 21/2025 s. 3) share surrender/forfeiture
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"eqc\",\"household\":{\"id\":\"eqc\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000,\"equityContribution\":true}]}") []).map (·.due)) == []
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"sf_ok\",\"household\":{\"id\":\"sf_ok\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":0,\"marketValueAtDisposal\":500000,\"surrenderOrForfeiture\":true}]}") []).map (·.due)) == []
#guard ((ptt26.run [] (pttOmvT "{\"id\":\"sf_av\",\"household\":{\"id\":\"sf_av\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":0,\"marketValueAtDisposal\":500000,\"surrenderOrForfeiture\":true,\"taxAvoidancePurpose\":true}]}") []).map (·.due)) == [40000]

end ZmGlobal
