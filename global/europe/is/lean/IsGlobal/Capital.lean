import IsGlobal.Pit

/-!
# IS 2025 and 2026: Fjármagnstekjuskattur af söluhagnaði einstaklinga (1100) (grade A)

Sources: Lög um tekjuskatt nr. 90/2003, Lagasafn 156b (2025-09-01, `is/law/tsl_wb.html`) and 158a (2026-10-01, `baltic/is/refs/law/158a-2003090.txt`):
* 15. gr. 1.-2. mgr.: "Hagnaður af sölu fasteigna, sem ekki er heimilt að fyrna skv. 33. gr., þar með talin ófyrnanleg mannvirki, lönd, lóðir ... telst að fullu til skattskyldra tekna á söluári og skiptir ekki máli hve lengi skattaðili hefur átt hina seldu eign." (3. mgr. option to count 50 % of sale price instead of gain for individuals outside business, and 4. mgr. farm rollover: not modelled).
* 16. gr. 2. mgr.: "Hagnaður manns af sölu lausafjár, sem ekki er notað í atvinnurekstri eða sjálfstæðri starfsemi, telst þó ekki til tekna".
* 17. gr. 1. mgr.: "Hagnaður af sölu íbúðarhúsnæðis telst að fullu til skattskyldra tekna á söluári hafi maður átt hið selda húsnæði skemur en tvö ár, en hafi hann átt hið selda í tvö ár eða lengur telst söluhagnaðurinn ekki til skattskyldra tekna. Ákvæði þessarar greinar gilda aðeins um sölu íbúðarhúsnæðis sem er í eigu manna ... [þó ekki þegar um er að ræða íbúðarhúsnæði til eigin nota]." (rollover deferral under 2. mgr. and 600/1200 m3 limit on non-own-use housing not modelled).
* 18. gr. 1. mgr.: "Hagnaður af sölu hlutabréfa ... telst að fullu til skattskyldra tekna á söluári og skiptir ekki máli hve lengi skattaðili hefur átt hin seldu hlutabréf."
* 66. gr. 3. mgr. (in force 2025 and 2026): "Tekjuskattur af fjármagnstekjum einstaklinga utan rekstrar skal vera [22%] af þeim tekjum." (300.000 kr. combined annual exemption for interest, listed dividends and listed share gains is applied on the household PIT line `IsTax`, not repeated on extra `disposals`).
-/

namespace IsGlobal.Capital
open TaxKernel TaxKernel.Global

def p6cgSecSel (d : Disposal) : Bool := (d.kind.isShares || d.kind == .bonds)
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
def p6cgSecTax (b : Int) : Int := (Schedule.flat 2200).tax {} b

/-- Lög nr. 90/2003, 17. gr. 1. mgr.: gain on residential property (`home`) owned by an individual for two years or
more (`24 ≤ d.heldMonths`) is exempt; other real estate and land (`15. gr.`) are taxed regardless of holding period. -/
def p6cgReSel (d : Disposal) : Bool := d.kind.isRealEstate && !(d.kind == .home && 24 ≤ d.heldMonths)
def p6cgReBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgReSel).map (·.gain)))) BP
def p6cgReTax (b : Int) : Int := (Schedule.flat 2200).tax {} b

def secStatute : String :=
  "Lög um tekjuskatt nr. 90/2003, 18. gr. og 66. gr. 3. mgr. (fjármagnstekjuskattur einstaklinga 22 %)"

def reStatute : String :=
  "Lög um tekjuskatt nr. 90/2003, 15. gr., 17. gr. 1. mgr. og 66. gr. 3. mgr. (22 %; íbúðarhúsnæði í eigu manns í 2 ár eða lengur skattfrjálst)"

def p6cgCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  [charge .pit "Fjármagnstekjuskattur af söluhagnaði (securities)"
    (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals)
    (fun _ => p6cgSecTax (p6cgSecBase g.disposals)) (event := "disposals 2025") (onDisposal := true) (statute := secStatute),
   charge .pit "Fjármagnstekjuskattur af söluhagnaði (real estate)"
    (isum ((g.disposals.filter p6cgReSel).map (·.gain))) (fun _ => p6cgReBase g.disposals)
    (fun _ => p6cgReTax (p6cgReBase g.disposals)) (event := "disposals 2025") (onDisposal := true) (statute := reStatute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Fjármagnstekjuskattur af söluhagnaði", covers := [],
     run := fun args g prev => p6cgCharges g }]

def absent : List Absent := []

def notes : List String :=
  ["IS 1100 Fjármagnstekjuskattur af söluhagnaði: Lög nr. 90/2003 15.-18. gr., 66. gr. 3. mgr. (Lagasafn 156b/158a) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then
    ["1100 gains on other assets (business, vehicles, other) not modelled"]
   else [])
  ++ (if g.entity != .company && g.disposals.any (fun d => d.kind == .realEstate || d.kind == .land) then
    ["1100 15. gr. 3. mgr. optional 50 %-of-proceeds cap on non-residential real estate/land gains not modelled"]
   else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 200000, cost := 100000 }]) == 22000
#guard p6cgReTax (p6cgReBase [{ kind := .home, proceeds := 50000000, cost := 30000000, heldMonths := 36 }]) == 0
#guard p6cgReTax (p6cgReBase [{ kind := .home, proceeds := 50000000, cost := 30000000, heldMonths := 12 }]) == 4400000

end IsGlobal.Capital
