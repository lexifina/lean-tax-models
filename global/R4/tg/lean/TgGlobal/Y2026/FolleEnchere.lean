import TgGlobal.Model

/-!
# Togo 2026: re-auction after default (folle enchère), CGI art. 444

Source: CGI Togo, OTR edition 2025 (LF 2026 does not amend
arts. 443-444, OTR "Principales dispositions de la loi de finances 2026"): art. 443 sales of immovables "droit
d'enregistrement : 0,6 %; droit d'immatriculation de la propriété foncière : 0,6 %" (the model's 1,2 %); art. 444 "Les
adjudications à la folle enchère de biens de même nature sont assujetties au même droit de 2% et aux taxes additionnelles,
mais seulement en ce qui excède le prix de la précédente adjudication, si le droit en a été acquitté." As written art. 444
names 2 %, not the 0,6 % + 0,6 % of art. 443 since 2021; the model charges the 2 % of the text on the excess (on the whole
price when the earlier duty was not paid). Additional taxes are left out as for art. 443.

Input (each purchase of an immovable): `folleEnchere` (true), `previousPrice` (the earlier adjudication),
`previousDutyPaid` (default true). Absent: every line unchanged.
-/

namespace TgGlobal.Y2026.FolleEnchere
open TaxKernel TaxKernel.Global

def kinds : List AssetKind := [.home, .realEstate, .land]

def rawPurchases (g : CanonGlobal) : List Lean.Json :=
  let top := (arrField g.raw "purchases").toList
  if top.isEmpty then (arrField g.household.raw "purchases").toList else top

def isFolle (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  kinds.contains p.kind && boolField ((rawPurchases g).getD i Lean.Json.null) "folleEnchere"

def anyFolle (g : CanonGlobal) : Bool := g.purchases.zipIdx.any fun (p, i) => isFolle g p i

def statute : String :=
  "CGI art. 444: adjudication à la folle enchère \"au même droit de 2%\" on what exceeds the earlier adjudication price when its duty was paid (art. 443 itself is 0,6 % + 0,6 % since 2021: the reference is stale)"

def family : Family :=
  { name := TgGlobal.regImm.name, covers := TgGlobal.regImm.covers,
    run := fun a g prev => if !anyFolle g then TgGlobal.regImm.run a g prev else
      let others := (g.purchases.zipIdx.filter fun (p, i) => !isFolle g p i).map (·.1)
      TgGlobal.regImm.run a { g with purchases := others } prev
      ++ (g.purchases.zipIdx.filter fun (p, i) => isFolle g p i).map fun (p, i) =>
        let j := (rawPurchases g).getD i Lean.Json.null
        let price := max p.price p.assessed
        let b := if boolField j "previousDutyPaid" true then pos (price - pos (intField j "previousPrice")) else price
        charge .transactions "Droit d'enregistrement, adjudication à la folle enchère (CGI art. 444)" b id
          (fun y => divR .down (200 * pos y) BP) (event := s!"purchase {i + 1}") (statute := statute) }

end TgGlobal.Y2026.FolleEnchere
