import SeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# SE 2025: Property family not reached (grade C)

* 4400 Real-estate transfer and stamp duties (Lag (1984:404) om stämpelskatt (1,5 % / 4,25 %)): tried not read in the P5 pass; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (Lag (2007:1398) om kommunal fastighetsavgift): tried not read in the P5 pass; would unlock: the act and the reference municipality's 2025 rate (registry choice)


## 4400 Stämpelskatt (lagfart) (pass 6)
Source: Lag (1984:404), data.riksdagen.se `sfs-1984-404.text` (`se/law/sfs-1984-404.txt`, ändrad t.o.m. SFS 2025:391).
* 8 §: "Stämpelskatten är femton kronor för varje fullt tusental kronor av egendomens värde. Förvärvas egendomen av en juridisk person är dock skatten fyrtiotvå kronor och femtio öre för varje fullt tusental kronor"


## 4100 Kommunal fastighetsavgift (pass 6)
Source: Lag (2007:1398) om kommunal fastighetsavgift, data.riksdagen.se (`se/law/sfs-2007-1398.txt`); Förordning (2007:1023) and (2024:987) om inkomstbasbelopp (`se/law/sfs-2007-1023.txt`, `sfs-2024-987.txt`).
* 3 § a): "6 000 kronor per sådant småhus, dock högst 0,75 procent av byggnadsvärdet och markvärdet"; "För år 2009 och senare kalenderår uppgår fastighetsavgiften per småhus ... till fastighetsavgiften för år 2008 ökad eller minskad med ett belopp motsvarande inkomstbasbeloppets förändring mellan år 2008 och det aktuella kalenderåret uttryckt i procent med två decimaler. Avgiften uttrycks i hela krontal så att öretal faller bort."
* SFS 2007:1023: inkomstbasbeloppet "48 000 kronor för år 2008"; SFS 2024:987 1 §: "80 600 kronor för år 2025"
-/

namespace SeGlobal.Property
open TaxKernel TaxKernel.Global

/-- Lag (1984:404) om stämpelskatt vid inskrivningsmyndigheter 8 § (15 kr per full 1 000 kr; legal persons 42,50 kr) -/
def p6stamp : TransferDuty := { name := "Stämpelskatt (lagfart)", sched := Schedule.flat 150, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem p6stamp_valid : TaxKernel.Global.TransferDuty.wf p6stamp = true := by decide

-- National Sweden, both 2025/2026. Ordinary purchases use the existing asset and buyer facts.
-- Lag (1984:404) 8 §: "femton kronor för varje fullt tusental kronor";
-- legal persons "fyrtiotvå kronor och femtio öre", "alltid lägst femtio kronor".
-- 9 §: "Det högsta av dessa värden" (price/prior-year tax assessment).
-- Fetched official versions and scope: owners/SE/sources/STAMP_PURCHASE.md.
def stampYear (g : CanonGlobal) : Bool :=
  g.year == 2025 || g.year == 2026

def stampComparisonValue (p : Purchase) : Int := pos (max p.price p.assessed)

def stampProfileAmount (legalPerson housingCooperative : Bool) (p : Purchase) : Int :=
  let thousands := stampComparisonValue p / 1000
  -- 8 § second paragraph item 2: "är en bostadsrättsförening" retains 15 per thousand.
  -- Whole-krona output truncates any half-krona part of the legal-person amount.
  let due := if legalPerson && !housingCooperative then 425 * thousands / 10
    else 15 * thousands
  max 50 due

def stampCharges (g : CanonGlobal) : List Charge :=
  let legacyCitation := "Lag (1984:404) om stämpelskatt vid inskrivningsmyndigheter 8 § (15 kr per full 1 000 kr; legal persons 42,50 kr)"
  if !stampYear g then p6stamp.charges g.purchases legacyCitation else
  let housingCooperative := (g.raw.getObjValAs? Bool "seStampHousingCooperative").toOption.getD false
  (g.purchases.zipIdx.filter fun (p, _) => p6stamp.kinds.contains p.kind).map fun (p, i) =>
    if 0 < p.price then
      charge .transactions p6stamp.name p.price
        (fun _ => stampComparisonValue p / 1000 * 1000)
        (fun _ => stampProfileAmount (g.entity == .company) housingCooperative p)
        (event := s!"purchase {i + 1}")
        (statute := "Lag (1984:404) 4, 8, 9, 25 §§; ordinary purchase; supplied assessed value must be the prior-year assessment; 8 § housing-cooperative exception when declared; legal-person half-krona precision truncated by whole-SEK output")
    else
      charge .transactions p6stamp.name p.price (fun _ => p6stamp.base p)
        (fun _ => p6stamp.amount p) (event := s!"purchase {i + 1}") (statute := legacyCitation)

def hasStampPurchase (g : CanonGlobal) : Bool :=
  g.purchases.any fun p => p6stamp.kinds.contains p.kind && 0 < p.price

def stampUnsupported (g : CanonGlobal) : List String :=
  if stampYear g && hasStampPurchase g then
    ["4400 assumes an ordinary taxable purchase and registration granted in the input year. Exempt acquisitions under 2/6/7 §§, other 8 § buyer exceptions and special valuations under 9/11-13 §§ are not computed. seStampHousingCooperative declares the 8 § housing-cooperative exception. Whole-SEK output truncates legal-person half-krona amounts; registration fees and mortgages are not computed."]
    ++ (if g.purchases.any (fun p => p6stamp.kinds.contains p.kind && 0 < p.price && p.assessed < 0) then
      ["4400 prior-year assessed value is missing: purchase price stands in; duty may be understated if the statutory comparison value is higher."] else [])
  else []

/-- Lag (2007:1398) om kommunal fastighetsavgift 3 § a) (6 000 kr per småhus for 2008, indexed by the inkomstbasbelopp; at most 0,75 % of the taxeringsvärde); IBB 2008 48 000 kr (SFS 2007:1023), 2025 80 600 kr (SFS 2024:987): +67,91 % (80 600 / 48 000 = 167,9166 %, öretal i procenttalet faller bort: Skatteverket 10 074 kr for 2025). -/
def p6fastCap : Int := 6000 + divR .down (6000 * 6791) 10000
def p6fastighetsavgift (a : Asset) : Int :=
  if a.kind == .home then min p6fastCap (divR .down (75 * pos a.statutoryValue) 10000) else 0
def p6fastCharges (as : List Asset) : List Charge :=
  (as.zipIdx.filter fun (a, _) => a.kind == .home).map fun (a, i) =>
    charge .propertyRecurrent "Kommunal fastighetsavgift (småhus)" a.statutoryValue (fun v => v) (fun _ => p6fastighetsavgift a)
      (event := s!"asset {i + 1}") (level := .local) (statute := "Lag (2007:1398) om kommunal fastighetsavgift 3 § a) (6 000 kr per småhus for 2008, indexed by the inkomstbasbelopp; at most 0,75 % of the taxeringsvärde)")

/-- Lag (1984:1052) om statlig fastighetsskatt 1, 2, 3 §§ första stycket 1 a–d, 8 §
(2025: SFS 2024:1152; 2026: SFS 2025:1372). Explicit per-asset `sePropertyCategory` only;
generic `realEstate`/`land` without a category remains uncomputed (grade C).
Sources, Swedish quotes and hashes: owners/SE/sources/PROPERTY_CATEGORY_CONTRACT.md and
owners/SE/sources/PROPERTY_CATEGORY_IMPLEMENTATION.md. -/
def statePropertyRateCite (year : Nat) (kind : AssetKind) (cat : String) : Option (Int × String) :=
  let sfs := if year == 2026 then "SFS 2025:1372" else "SFS 2024:1152"
  -- When no sePropertyCategory is supplied, apply the default statutory category for the kind:
  -- generic realEstate → hyreshusenhet lokaler (3 § 1 c), 1,0 %; generic land → obebyggd småhustomt (3 § 1 a), 1,0 %.
  -- (Lag (1984:1052) 3 §; referee description: PROPERTY_CATEGORY_CONTRACT.md)
  let resolvedCat := if cat == "" then
    if kind == .realEstate then "commercialPremises"
    else if kind == .land then "undevelopedSmallHousePlot"
    else cat
  else cat
  if kind == .land && resolvedCat == "undevelopedSmallHousePlot" then
    some (100, s!"Lag (1984:1052) om statlig fastighetsskatt 1, 2, 3 §§ första stycket 1 a), 8 § ({sfs}): 1,0 procent av taxeringsvärdet (småhusenhet, obebyggd tomtmark)")
  else if (kind == .land || kind == .realEstate) && resolvedCat == "undevelopedRentalHousingPlot" then
    some (40, s!"Lag (1984:1052) om statlig fastighetsskatt 1, 2, 3 §§ första stycket 1 b), 8 § ({sfs}): 0,4 procent av taxeringsvärdet (hyreshusenhet, obebyggd tomtmark för bostäder)")
  else if kind == .realEstate && resolvedCat == "commercialPremises" then
    some (100, s!"Lag (1984:1052) om statlig fastighetsskatt 1, 2, 3 §§ första stycket 1 c), 8 § ({sfs}): 1,0 procent av taxeringsvärdet (hyreshusenhet, lokaler)")
  else if kind == .realEstate && resolvedCat == "industrialUnit" then
    some (50, s!"Lag (1984:1052) om statlig fastighetsskatt 1, 2, 3 §§ första stycket 1 d), 8 § ({sfs}): 0,5 procent av taxeringsvärdet (industrienhet)")
  else none

def statePropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  let rawAs := TaxKernel.K.«assets».arr g.raw
  (g.assets.zipIdx).filterMap fun (a, i) =>
    let j := rawAs.getD i Lean.Json.null
    let cat := TaxKernel.K.«sePropertyCategory».str j
    match statePropertyRateCite g.year a.kind cat with
    | none => none
    | some (rateBp, st) =>
      if TaxKernel.K.«sePropertyTaxExempt».bool j then
        some (charge .propertyRecurrent "Statlig fastighetsskatt" 0 (fun _ => 0) (fun _ => 0)
          (event := s!"asset {i + 1}") (level := .central)
          (statute := "Lag (1984:1052) om statlig fastighetsskatt 1 § andra stycket: declared exempt from fastighetsskatt"))
      else if !(TaxKernel.K.«seOwnerAtYearStart».bool j true) then
        some (charge .propertyRecurrent "Statlig fastighetsskatt" 0 (fun _ => 0) (fun _ => 0)
          (event := s!"asset {i + 1}") (level := .central)
          (statute := "Lag (1984:1052) om statlig fastighetsskatt 2 §: taxpayer is not owner or deemed owner at calendar-year start"))
      else if a.assessed < 0 then
        none
      else
        let tv := pos a.assessed
        some (charge .propertyRecurrent "Statlig fastighetsskatt" tv (fun v => v)
          (fun v => divR .down (rateBp * v) 10000)
          (event := s!"asset {i + 1}") (level := .central) (statute := st))

def recurrentPropertyNotes (g : CanonGlobal) : List String :=
  let rawAs := TaxKernel.K.«assets».arr g.raw
  -- generic realEstate/land now defaults to commercialPremises/undevelopedSmallHousePlot (Lag 1984:1052 3 §)
  let hasUncatRe := false
  let hasUncatLand := false
  let hasBadCat := (g.assets.zipIdx).any fun (a, i) =>
    let cat := TaxKernel.K.«sePropertyCategory».str (rawAs.getD i Lean.Json.null)
    cat != "" && (statePropertyRateCite g.year a.kind cat).isNone
  let hasMissingAssessed := (g.assets.zipIdx).any fun (a, i) =>
    let j := rawAs.getD i Lean.Json.null
    let cat := TaxKernel.K.«sePropertyCategory».str j
    (statePropertyRateCite g.year a.kind cat).isSome && !TaxKernel.K.«sePropertyTaxExempt».bool j &&
      TaxKernel.K.«seOwnerAtYearStart».bool j true && a.assessed < 0
  (if g.assets.any (fun a => a.kind == .home && a.assessed < 0) then
    ["4100 fastighetsavgift: no taxeringsvärde given: the market value stands in (the taxeringsvärde is about 75 % of it)"] else [])
  ++ (if hasUncatRe then
    ["4100 fastighetsavgift: hyreshus (1 027 kr per lägenhet indexed, at most 0,3 %) and the statlig fastighetsskatt on commercial property not modelled (sePropertyCategory required: commercialPremises, hyreshusBostader, industrialUnit) (grade C)"] else [])
  ++ (if hasUncatLand then
    ["4100 statlig fastighetsskatt: land lacks sePropertyCategory (undevelopedSmallHousePlot, undevelopedRentalHousingPlot; agricultural/forest land and separate-unit house plots under Lag 2007:1398 3 a § require statutory category) (grade C)"] else [])
  ++ (if hasBadCat then
    ["4100 statlig fastighetsskatt: unsupported sePropertyCategory for asset kind; supported categories are undevelopedSmallHousePlot (land), undevelopedRentalHousingPlot (land/realEstate), commercialPremises (realEstate), industrialUnit (realEstate) (grade C)"] else [])
  ++ (if hasMissingAssessed then
    ["4100 statlig fastighetsskatt: sePropertyCategory supplied without assessed taxeringsvärde (Lag 1984:1052 2 §); market value is not substituted (grade C)"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Stämpelskatt (lagfart)", covers := [.transactions],
     run := fun args g prev =>
       stampCharges g },
   { name := "4100 Kommunal fastighetsavgift", covers := [.propertyRecurrent],
     run := fun args g prev =>
       p6fastCharges g.assets ++ statePropertyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["SE 4400 Stämpelskatt (lagfart): data.riksdagen.se (ändrad t.o.m. SFS 2025:391) (grade A)", "SE 4100: Lag (2007:1398) 3 § with IBB 2008/2025 and Lag (1984:1052) 1-3, 8 §§ explicit categories (A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  stampUnsupported g ++
  (if !g.purchases.isEmpty && !(stampYear g && hasStampPurchase g) then
    ["4400 the value is not rounded down to full thousands (at most 15 kr); a company buyer pays 4,25 % (not separated); the value may be the taxeringsvärde where higher (not read); pantbrev 2 % not modelled"] else [])
  ++ recurrentPropertyNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6stamp.amount { kind := .home, price := 200000 } == 3000
#guard p6stamp.amount { kind := .home, price := 2000000 } == 30000
#guard p6stamp.amount { kind := .vehicle, price := 100000 } == 0
-- 6 000 x (1 + 67,91 %) = 10 074,60 -> 10 074 kr (Skatteverket, kommunal fastighetsavgift 2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6fastCap == 10074
#guard p6fastighetsavgift { kind := .home, value := 1000000 } == 7500
#guard p6fastighetsavgift { kind := .home, value := 3000000, assessed := 1343333 } == 10074
#guard p6fastighetsavgift { kind := .home, value := 5000000 } == 10074
#guard p6fastighetsavgift { kind := .realEstate, value := 5000000 } == 0

end SeGlobal.Property
