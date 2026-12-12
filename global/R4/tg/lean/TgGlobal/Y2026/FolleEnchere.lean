import TgGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Togo 2026: re-auction after default (folle enchère), CGI art. 444

Source: CGI Togo, OTR edition 2025 (held exchange/law/TG/tg_cgi_2025_otr_for_exchange.pdf; LF 2026 does not amend
arts. 443-444, OTR "Principales dispositions de la loi de finances 2026"): art. 443 sales of immovables "droit
d'enregistrement : 0,6 %; droit d'immatriculation de la propriété foncière : 0,6 %" (the model's 1,2 %); art. 444 "Les
adjudications à la folle enchère de biens de même nature sont assujetties au même droit de 2% et aux taxes additionnelles,
mais seulement en ce qui excède le prix de la précédente adjudication, si le droit en a été acquitté." As written art. 444
names 2 %, not the 0,6 % + 0,6 % of art. 443 since 2021; the model charges the 2 % of the text on the excess (on the whole
price when the earlier duty was not paid). Additional taxes are left out as for art. 443.

Input (each purchase of an immovable): `folleEnchere` (true), `previousPrice` (the earlier adjudication),
`previousDutyPaid` (default true), `tgTitleStatus` (unregistered). Absent: every line unchanged.
-/

namespace TgGlobal.Y2026.FolleEnchere
open TaxKernel TaxKernel.Global

def kinds : List AssetKind := [.home, .realEstate, .land]

def rawPurchases (g : CanonGlobal) : List Lean.Json :=
  let top := (TaxKernel.K.«purchases».arr g.raw).toList
  if top.isEmpty then (TaxKernel.K.«purchases».arr g.household.raw).toList else top

def isFolle (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  kinds.contains p.kind && boolField ((rawPurchases g).getD i Lean.Json.null) "folleEnchere"

def anyFolle (g : CanonGlobal) : Bool := g.purchases.zipIdx.any fun (p, i) => isFolle g p i

def statute : String :=
  "CGI art. 444: adjudication à la folle enchère \"au même droit de 2%\" on what exceeds the earlier adjudication price when its duty was paid (art. 443 itself is 0,6 % + 0,6 % since 2021: the reference is stale)"

def unregistered (j : Lean.Json) : Bool := TaxKernel.K.«tgTitleStatus».str j "" == "unregistered"

/-- Its own family: the 2026 model withholds the art. 443 estimate until the title status is known (TgGlobal/Main.lean,
arts. 443 last para., 641-642), so art. 444 is charged only on a purchase stated as not registered (`tgTitleStatus`). -/
def family : Family :=
  { name := "4400 Droit d'enregistrement, adjudication à la folle enchère (CGI art. 444)", covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p, i) => isFolle g p i && unregistered ((rawPurchases g).getD i Lean.Json.null)).map fun (p, i) =>
        let j := (rawPurchases g).getD i Lean.Json.null
        let price := max p.price p.assessed
        let b := if TaxKernel.K.«previousDutyPaid».bool j true then pos (price - pos (TaxKernel.K.«previousPrice».int j)) else price
        charge .transactions "Droit d'enregistrement, adjudication à la folle enchère (CGI art. 444)" b id
          (fun y => divR .down (200 * pos y) BP) (event := s!"purchase {i + 1}") (statute := statute) }

def unsupported (g : CanonGlobal) : List String :=
  (g.purchases.zipIdx.filter fun (p, i) => isFolle g p i && !unregistered ((rawPurchases g).getD i Lean.Json.null)).map fun (_, i) =>
    s!"CGI art. 444, purchase {i + 1}: folle enchère duty not estimated; give tgTitleStatus (unregistered) (a registered title's total transfer takes the art. 443 fixed duty)"

end TgGlobal.Y2026.FolleEnchere
