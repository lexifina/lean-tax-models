import NpGlobal.Capital
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Nepal: selected dated individual gains under read Finance Act2083.
Actualgazette pp208-210: art58(20) adds ITA92(1) final treatment where the
residentnatural person does not wish to file; art58(21) amends ITA95ka(2),(5).
Listedshares:7.5% over365days,10% otherwise; nonbusiness taxable land/buildings:
7.5% at leastfiveyears,10% otherwise; compulsory acquisition2.5%, governmentgift0.
Art1(2) makes58 immediate, GazetteAsar30/2083=14July2026 (officialIRDcalendar).
Residence, election, original taxable-asset definitions and other reliefs need facts.
Declared heldDays or acquired/date gives precise days; heldMonths fallback is qualified.
No base2025family is changed. -/

namespace NpGlobal.Y2026.CapitalRead
open TaxKernel TaxKernel.Global

def ordinalDay? (s : String) : Option Nat := do
  let key <- dateKey? s
  let y := key / 10000
  let day <- dayOfYear? y s
  let prev := y - 1
  pure (365 * prev + prev / 4 - prev / 100 + prev / 400 + day)

def saleDate (g : CanonGlobal) (j : Lean.Json) : String :=
  TaxKernel.K.«date».str j ((g.str? "date").getD "")

def heldDays? (g : CanonGlobal) (j : Lean.Json) : Option Nat :=
  if TaxKernel.K.«heldDays».int j (-1) >= 0 then some (TaxKernel.K.«heldDays».nat j) else do
    let a <- ordinalDay? (TaxKernel.K.«acquired».str j)
    let b <- ordinalDay? (saleDate g j)
    if b < a then none else some (b - a)

def later (g : CanonGlobal) (j : Lean.Json) : Bool :=
  saleDate g j >= "2026-07-14" && saleDate g j <= "2026-12-31"

def longShares (g : CanonGlobal) (d : Disposal) (j : Lean.Json) : Bool :=
  match heldDays? g j with
  | some n => decide (n > 365)
  | none => decide (d.heldMonths >= 12)

def fiveYears (g : CanonGlobal) (d : Disposal) (j : Lean.Json) : Bool :=
  match dateKey? (TaxKernel.K.«acquired».str j), dateKey? (saleDate g j) with
  | some a, some b => decide (b >= a + 50000)
  | _, _ => decide (d.heldMonths >= 60)

def statute : String :=
  "FinanceAct2083 art1(2)/58(20)-(21), actualgazettepp208-210 read: ITA95ka listedgains7.5% over365days/10% otherwise, qualifiednonbusinessproperty7.5% at least5years/10% otherwise, compulsoryacquisition2.5%, governmentgift0; immediate14July2026 using actualgazetteAsar30+officialIRDcalendar. Residentnaturalperson and final-election/qualifiedasset facts required; nominalgain/allocation assumptions qualified."

def family : Family :=
  { name := "1100 capital gains", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      NpGlobal.Capital.aggregateGains g ++
      g.disposals.zipIdx.filterMap fun (d, i) =>
        let j := (TaxKernel.K.«disposals».arr g.raw).toList.getD i Lean.Json.null
        let resident := TaxKernel.K.«npResidentNatural».bool g.raw true
        let post := later g j && resident
        let long := longShares g d j
        if d.kind == .listedShares then
          let bp := if post then (if long then 750 else 1000) else (if long then 500 else 750)
          some (charge .pit "Advance tax on listed-share gains" d.gain pos (fun b => divR .down (bp * b) BP)
            (event := s!"disposal {i + 1}") (onDisposal := true) (statute := if post then statute else
              "ITA95ka prior5%/7.5% listedshares rule retained before14July2026 or when residentnatural scope not established; carried forward, 2026 unverified. Undatedtiming and heldMonths/dayclassification qualified."))
        else if d.kind == .unlistedShares && resident then
          -- ITA 2058 s. 95क (2) (ख) (IRD consolidation to the Finance Act 2082, `ita2058.txt`): gain on the
          -- disposal of an interest in an entity not listed with the Securities Board, resident natural
          -- person: ten per cent of the gain, collected by the entity. The Finance Act 2083 changes read
          -- above (art. 58 (21)) are to the listed-share and property rates; this clause is as in the 2025 model.
          some (charge .pit "Advance tax on unlisted-share gains (10 %)" d.gain pos (fun b => divR .down (1000 * b) BP)
            (event := s!"disposal {i + 1}") (onDisposal := true) (level := .central) (statute := "ITA 2058 s. 95A(2)(kha): interest in an entity not listed, resident natural person, 10 % of the gain"))
        else if post && d.kind.isRealEstate && TaxKernel.K.«npNonBusinessTaxable».bool j false then
          let bp := if TaxKernel.K.«npGovernmentGift».bool j false then 0 else
            if TaxKernel.K.«npCompulsoryAcquisition».bool j false then 250 else if fiveYears g d j then 750 else 1000
          some (charge .pit "Advance tax on declared nonbusiness taxable property gains" d.gain pos
            (fun b => divR .down (bp * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := statute))
        else none }

def notes (g : CanonGlobal) : List String :=
  if g.disposals.isEmpty then [] else
  ["NP individualgains: residentnaturalperson assumed unless npResidentNatural is given. ITA92 final treatment needs no-return election; annualreturn/advance-credit settlement notcomputed. Originalasset/gainbase/exemptions and nonresident/company regimes not established by this selectedfamily",
   "NP listedgains: declaredheldDays or acquired/saledates implement read365day test; heldMonths>=12 fallback is carried forward, 2026 unverified. Undatedsales retain priorrate with timingunverified. Property5year exactdates else heldMonths>=60 approximation qualified",
   "NP realproperty gains need declared npNonBusinessTaxable=true; originalnonbusiness-taxable-asset definition/home exceptions unread. Missingflag leaves those gains uncomputed; compulsoryacquisition/governmentgift need explicitdisposalfacts"]

end NpGlobal.Y2026.CapitalRead
