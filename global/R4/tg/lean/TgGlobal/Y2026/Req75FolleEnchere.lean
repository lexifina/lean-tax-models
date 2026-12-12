import TgGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Togo 2026: Registration Duty on Immovable Re-Auction After Default (Folle Enchère)
## CGI Togo arts. 443, 444 and 390(11) (tax year 2026)

### Official Sources (2026)
1. **CGI Togo (OTR consolidated edition 2025)** — held copy:
   `exchange/law/TG/tg_cgi_2025_otr_for_exchange.pdf`
   (sha256 `7d0df3af53833e47266f4b77cf134ac3acb14bb3e8049d1bf92ac2438be4f4c3`).
2. **Loi n° 2025-002 portant Loi de finances, exercice 2026** (effective 1 January 2026 per art. 2) —
   URL `https://finances.gouv.tg/wp-content/uploads/2026/01/Loi-de-finances-de-lannee-exercice-2026.pdf`,
   held copy `exchange/law/TG/tg_lfi_2026_for_exchange.pdf`
   (sha256 `31b22b11258e5d7a56d939f700cf1e907e5e92aaf7810264dd778406fea7e35c`).
   - Art. 21 amends CGI art. 443 (repealing the 2nd and 3rd dashes and relocating the 0.6%
     immatriculation duty to art. 641) while leaving CGI art. 444 and CGI art. 390(11) unamended.

### Verbatim Operative Provisions (in force 2026)
- **CGI art. 443 (as amended by LF 2026 art. 21)**:
  « droit d'enregistrement : 0,6% ; ... Une taxe additionnelle de 0,3% est perçue au profit des
  collectivités locales pour les immeubles situés sur leur territoire. ... En ce qui concerne les
  mutations totales des immeubles immatriculés, les droits de mutations et les droits de publicité
  foncière sont fusionnés et donnent lieu à la perception d'un droit fixe de 35 000 FCFA. »
- **CGI art. 444 (unamended for 2026)**:
  « Les adjudications à la folle enchère de biens de même nature sont assujetties au même droit de
  2% et aux taxes additionnelles, mais seulement en ce qui excède le prix de la précédente
  adjudication, si le droit en a été acquitté. »
  (Note: art. 444 still prints 2% from before LF 2021, whereas art. 443 sets 0.6%.)
- **CGI art. 390(11) (unamended for 2026)**:
  « Sont enregistrés au droit fixe de cinq mille (5 000) francs CFA : ... 11. les adjudications à la
  folle enchère, lorsque le prix n'est pas supérieur à celui de la précédente adjudication si elle a
  été enregistrée ; »

### Input Keys (per immovable purchase in `purchases`, `household.purchases`, or `company.purchases`)
- `folleEnchere` (Bool, default `false`): marks a re-auction after default on `.home`, `.realEstate`, or `.land`.
- `previousPrice` (Int, default `0`): price of the prior adjudication (FCFA).
- `previousDutyPaid` (Bool, default `true`): whether duty on the prior adjudication was paid/registered.
- `tgTitleStatus` (String, default `""`): `"unregistered"` or `"registered"`.
- `rateBasis` (String, default `"art444"`): `"art444"` (literal 2% = 200 bps in CGI art. 444) or
  `"art443"` (0.6% = 60 bps registration rate of CGI art. 443 as amended by LF 2026 art. 21).
- `localAdditionalTax` / `inMunicipality` (Bool, default `false`): when `true` and taxable base > 0,
  also applies the 0.3% (30 bps) local additional tax (CGI arts. 443 al. 2, 444).

When `folleEnchere` is absent or `false`, every input line is unchanged.
-/

namespace TgGlobal.Y2026.Req75FolleEnchere
open TaxKernel TaxKernel.Global

def kinds : List AssetKind := [.home, .realEstate, .land]

def rawPurchases (g : CanonGlobal) : List Lean.Json :=
  let top := (TaxKernel.K.«purchases».arr g.raw).toList
  if !top.isEmpty then top
  else
    let hh := (TaxKernel.K.«purchases».arr g.household.raw).toList
    if !hh.isEmpty then hh
    else (TaxKernel.K.«purchases».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList

def isFolle (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  kinds.contains p.kind && boolField ((rawPurchases g).getD i Lean.Json.null) "folleEnchere"

def titleStatus (j : Lean.Json) : String :=
  TaxKernel.K.«tgTitleStatus».str j ""

def statuteArt444 : String :=
  "CGI art. 444 (2026, unamended by LF 2026 art. 21): adjudication à la folle enchère \"au même droit de 2%\" on excess over prior adjudication price when prior duty was paid (or full price if unpaid); art. 443 itself sets 0,6% registration duty"

def statuteArt443Rate : String :=
  "CGI arts. 443 (LF 2026 art. 21: 0,6%) and 444: adjudication à la folle enchère computed at the 0,6% art. 443 registration rate on excess over prior adjudication price (or full price if unpaid)"

def statuteFixed390 : String :=
  "CGI art. 390(11) (2026, unamended): adjudication à la folle enchère when price does not exceed the prior registered adjudication is subject to a 5 000 FCFA fixed registration duty"

def statuteLocal : String :=
  "CGI arts. 443 al. 2 (LF 2026 art. 21) and 444: taxe additionnelle de 0,3% au profit des collectivités locales sur la base imposable de la folle enchère"

private def purchaseCharges (p : Purchase) (j : Lean.Json) (i : Nat) : List Charge :=
  let status := titleStatus j
  let isUnreg := status == "unregistered"
  let isReg := status == "registered"
  let price := max (pos p.price) (pos p.assessed)
  let prevPrice := pos (TaxKernel.K.«previousPrice».int j)
  let prevPaid := TaxKernel.K.«previousDutyPaid».bool j true
  if prevPaid && price ≤ prevPrice then
    if isUnreg || isReg then
      [flatCharge .transactions "Droit fixe d'enregistrement, adjudication à la folle enchère (CGI art. 390(11))" 5000
        (event := s!"purchase {i + 1}") (base := 0) (statute := statuteFixed390)]
    else []
  else if isUnreg then
    let base := if prevPaid then pos (price - prevPrice) else price
    if base ≤ 0 then []
    else
      let useArt443 := TaxKernel.K.«rateBasis».str j "art444" == "art443"
      let rateBps : Int := if useArt443 then 60 else 200
      let taxName := if useArt443 then
        "Droit d'enregistrement, adjudication à la folle enchère (CGI art. 443, 0,6 %)"
      else
        "Droit d'enregistrement, adjudication à la folle enchère (CGI art. 444)"
      let stat := if useArt443 then statuteArt443Rate else statuteArt444
      let mainCharge :=
        charge .transactions taxName base id (fun y => divR .down (rateBps * pos y) BP)
          (event := s!"purchase {i + 1}") (statute := stat)
      let wantLocal := TaxKernel.K.«localAdditionalTax».bool j false || TaxKernel.K.«inMunicipality».bool j false
      if wantLocal then
        [mainCharge,
         charge .transactions "Taxe additionnelle au profit des collectivités locales, folle enchère (CGI arts. 443, 444)"
           base id (fun y => divR .down (30 * pos y) BP)
           (event := s!"purchase {i + 1}") (level := .local) (statute := statuteLocal)]
      else [mainCharge]
  else []

def family : Family :=
  { name := "4400 Droit d'enregistrement, adjudication à la folle enchère (CGI arts. 444, 390(11))",
    covers := [.transactions],
    run := fun _ g _ =>
      let raws := rawPurchases g
      g.purchases.zipIdx.flatMap fun (p, i) =>
        if !isFolle g p i then []
        else purchaseCharges p (raws.getD i Lean.Json.null) i }

def unsupported (g : CanonGlobal) : List String :=
  let raws := rawPurchases g
  g.purchases.zipIdx.filterMap fun (p, i) =>
    if !isFolle g p i then none
    else
      let j := raws.getD i Lean.Json.null
      let status := titleStatus j
      let price := max (pos p.price) (pos p.assessed)
      let prevPrice := pos (TaxKernel.K.«previousPrice».int j)
      let prevPaid := TaxKernel.K.«previousDutyPaid».bool j true
      if prevPaid && price ≤ prevPrice then
        if status == "unregistered" || status == "registered" then none
        else some s!"CGI arts. 390(11), 444, purchase {i + 1}: folle enchère duty not estimated; give tgTitleStatus (unregistered or registered)"
      else if status == "unregistered" then none
      else if status == "registered" then
        some s!"CGI arts. 443, 444, purchase {i + 1}: folle enchère on registered title with positive excess or unpaid prior duty not estimated (art. 443 last para. sets a 35 000 FCFA fused fixed duty on total transfers of registered titles)"
      else
        some s!"CGI art. 444, purchase {i + 1}: folle enchère duty not estimated; give tgTitleStatus (unregistered or registered) (a registered title's total transfer takes the art. 443 35 000 FCFA fixed duty)"

-- Unit guards for statutory cases
private def mkFolleTest (price prevPrice : Int) (prevPaid : Bool) (status : String)
    (rateBasis : String := "art444") (localTax : Bool := false) : CanonGlobal :=
  let pj := Lean.Json.mkObj [
    ("kind", .str "home"),
    ("price", .num price),
    ("folleEnchere", .bool true),
    ("previousPrice", .num prevPrice),
    ("previousDutyPaid", .bool prevPaid),
    ("tgTitleStatus", .str status),
    ("rateBasis", .str rateBasis),
    ("localAdditionalTax", .bool localTax)
  ]
  { id := "t", household := { id := "t" },
    purchases := [{ kind := .home, price := price }],
    raw := Lean.Json.mkObj [("purchases", .arr #[pj])] }

-- 1. Art. 444 literal 2% on 5 000 000 excess = 100 000 FCFA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (mkFolleTest 30000000 25000000 true "unregistered") []).map (·.due)) == [100000]
-- 2. Art. 443 0.6% rate on 5 000 000 excess = 30 000 FCFA (70 000 FCFA conflict)
#guard ((family.run [] (mkFolleTest 30000000 25000000 true "unregistered" "art443") []).map (·.due)) == [30000]
-- 3. Unpaid prior duty -> 2% on full 30 000 000 = 600 000 FCFA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (mkFolleTest 30000000 25000000 false "unregistered") []).map (·.due)) == [600000]
-- 4. Price <= previousPrice (prior paid) -> CGI art. 390(11) fixed 5 000 FCFA
#guard ((family.run [] (mkFolleTest 20000000 25000000 true "unregistered") []).map (·.due)) == [5000]
#guard ((family.run [] (mkFolleTest 25000000 25000000 true "registered") []).map (·.due)) == [5000]
-- 5. Local additional tax 0.3% on 5 000 000 excess -> [100 000, 15 000]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] (mkFolleTest 30000000 25000000 true "unregistered" "art444" true) []).map (·.due)) == [100000, 15000]
-- 6. Missing title status -> empty charges + 1 unsupported note
#guard ((family.run [] (mkFolleTest 30000000 25000000 true "") []).map (·.due)) == []
#guard (unsupported (mkFolleTest 30000000 25000000 true "")).length == 1

end TgGlobal.Y2026.Req75FolleEnchere
