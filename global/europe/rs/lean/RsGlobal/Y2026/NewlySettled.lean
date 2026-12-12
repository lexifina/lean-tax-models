import RsGlobal.Social
import RsGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Serbia 2026: employer contributions of a newly settled taxpayer (Закон о доприносима чл. 15а)

Закон о доприносима за обавезно социјално осигурање чл. 15а ст. 1 (Сл. гласник РС 86/2019, in force 1.1.2020; global-law
serbia zakon/2004/84-37 clan-015-01): "Основицa доприноса за запослене и за послодавце, за новонастањеног обвезника по
основу чије зараде се остварује право на умањење основице пореза на зараде сагласно закону којим се уређује порез на
доходак грађана, је зарада умањена за 70%." The employer family of 2026 (`RsGlobal.Social.family26`) runs on the
household with each such adult's wage at 30 % (ЗПДГ чл. 15в test and inputs: `RsTax26.newlySettledJ`); every other
line is the 2026 family unchanged.
-/

namespace RsGlobal.Y2026.NewlySettled
open TaxKernel TaxKernel.Global

def adultsRaw (g : CanonGlobal) : List Lean.Json := (TaxKernel.K.«adults».arr g.household.raw).toList

def any (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.household.adults.zipIdx.any fun (a, i) =>
    RsTax26.newlySettledJ ((adultsRaw g).getD i Lean.Json.null) a.wages)

/-- The household with each newly settled adult's wage at 30 % (чл. 15а). -/
def reduced (g : CanonGlobal) : CanonGlobal :=
  let h := g.household
  let adults := h.adults.zipIdx.map fun (a, i) =>
    if RsTax26.newlySettledJ ((adultsRaw g).getD i Lean.Json.null) a.wages then { a with wages := RsTax26.thirty a.wages }
    else a
  { g with household := { h with adults := adults } }

def note : String :=
  "; Закон о доприносима чл. 15а: новонастањени обвезник (ЗПДГ чл. 15в), основица доприноса = зарада умањена за 70 %"

def employer26 : Family :=
  { name := RsGlobal.Social.family26.name, covers := RsGlobal.Social.family26.covers,
    run := fun args g prev =>
      if !any g then RsGlobal.Social.family26.run args g prev
      else (RsGlobal.Social.family26.run args (reduced g) prev).map fun ch => { ch with statute := ch.statute ++ note } }

end RsGlobal.Y2026.NewlySettled
