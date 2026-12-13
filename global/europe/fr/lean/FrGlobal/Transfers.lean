import FrGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import FrGlobal.FamilyIds

/-!
# France 2025: droits de mutation à titre gratuit (4300)

Sources: the CGI article copies of the 1.x French model (`fr/law/y2025/`; Légifrance blocked): art. 777 (version
2014-12-30), 779 (2013-01-01), 784 (2017-01-01), 796-0 bis (2007-08-22), all in force in 2025.
* **art. 777** Tableau I, ligne directe: "N'excédant pas 8 072 € 5"; "entre 8 072 € et 12 109 € 10"; "entre 12 109 € et
  15 932 € 15"; "entre 15 932 € et 552 324 € 20"; "entre 552 324 € et 902 838 € 30"; "entre 902 838 € et 1 805 677 €
  40"; "Au-delà de 1 805 677 € 45". Tableau III: "Entre frères et sœurs ...: N'excédant pas 24 430 € 35; Supérieure à
  24 430 € 45"; "Entre parents jusqu'au 4e degré inclusivement 55"; "Entre parents au-delà du 4e degré et entre
  personnes non-parentes 60".
* **art. 779**: abattements "100 000 € sur la part de chacun des ascendants et sur la part de chacun des enfants";
  "15 932 € sur la part de chacun des frères ou sœurs"; "7 967 € sur la part de chacun des neveux et nièces".
* **art. 784**: earlier gifts added "à l'exception de celles passées depuis plus de quinze ans".
* **art. 796-0 bis**: "Sont exonérés de droits de mutation par décès le conjoint survivant et le partenaire lié au
  défunt par un pacte civil de solidarité."


FT review (2026-11-21), same CGI copies (`fr/law/y2025/`):
* **art. 777 Tableau II** "Tarif des droits applicables entre époux et entre partenaires liés par un pacte civil de
  solidarité": 5 % to 8 072 €; 10 % to 15 932 €; 15 % to 31 865 €; 20 % to 552 324 €; 30 % to 902 838 €; 40 % to
  1 805 677 €; 45 % above. **art. 790 E** (2013-01-01): "Pour la perception des droits de mutation à titre gratuit entre
  vifs, il est effectué un abattement de 80 724 € sur la part du conjoint du donateur." (Gifts between spouses were left
  untaxed before; art. 796-0 bis exempts the surviving spouse only.)
* **art. 790 B**: "un abattement de 31 865 € sur la part de chacun des petits-enfants" (gifts).
* **art. 788 IV** (2020-08-01): "A défaut d'autre abattement, ... un abattement de 1 594 € est opéré sur chaque part
  successorale" (inheritances by grandchildren, other relatives and non-relatives).
-/

namespace FrGlobal.Transfers
open TaxKernel TaxKernel.Global

def ligneDirecte : Schedule :=
  Schedule.ofList [(0, 500), (8072, 1000), (12109, 1500), (15932, 2000), (552324, 3000), (902838, 4000), (1805677, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem ligneDirecte_valid : TaxKernel.Schedule.wf ligneDirecte = true := by decide
def freresSoeurs : Schedule := Schedule.ofList [(0, 3500), (24430, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem freresSoeurs_valid : TaxKernel.Schedule.wf freresSoeurs = true := by decide

/-- art. 777, 779: 0 child or parent (ligne directe, 100 000 €), 1 grandchild (ligne directe; its abatement is not in
art. 779: 0 here), 2 sibling (15 932 €), 3 niece/nephew (7 967 €, 55 %), 4 other relative (explicit collateral band before charging), 5 unrelated (60 %). -/
def classIdx (r : Relation) : Nat :=
  match r with
  | .child | .parent => 0 | .grandchild => 1 | .sibling => 2 | .nieceNephew => 3 | .otherRelative => 4 | _ => 5

/-- art. 777 Tableau II: between spouses and PACS partners. -/
def entreEpoux : Schedule :=
  Schedule.ofList [(0, 500), (8072, 1000), (15932, 1500), (31865, 2000), (552324, 3000), (902838, 4000), (1805677, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem entreEpoux_valid : TaxKernel.Schedule.wf entreEpoux = true := by decide

/-- Gifts: class 6 for a spouse (art. 790 E, Tableau II). -/
def classIdxGift (r : Relation) : Nat := if r == .spouse then 6 else classIdx r

/-- art. 788 IV: 1 594 € on a share of an inheritance that has no other abatement (death only). -/
def otherAbatement (death : Bool) : Int := if death then 1594 else 0

def dmtg (death : Bool) : InheritanceTax :=
  { name := if death then "Droits de succession" else "Droits de donation",
    classOf := if death then classIdx else classIdxGift, lookbackYears := 15,
    exemptRelations := if death then [.spouse] else [],
    classes := [{ allowance := 100000, sched := ligneDirecte },
                { allowance := if death then 1594 else 31865, sched := ligneDirecte },
                { allowance := 15932, sched := freresSoeurs }, { allowance := 7967, sched := Schedule.flat 5500 },
                { allowance := otherAbatement death, sched := Schedule.flat 6000 }, -- art. 777 Tableau III: parents au-delà du 4e degré 60 %
                { allowance := otherAbatement death, sched := Schedule.flat 6000 },
                { allowance := 80724, sched := entreEpoux }] }

/- CGI 790 G I-IV: fully owned family cash gifts, EUR 31 865 per donor and
recipient every fifteen years, donor under eighty, recipient adult or emancipated,
declaration/registration within one month; cumulative with the ordinary allowance.
The exempt sums are outside CGI 784 ordinary-gift aggregation. This branch needs
the cash qualification and separate exemption-history facts, and covers a sole
lineal gift to a child or grandchild without other exemptions or ordinary prior acquisitions.
CGI790G I: "enfant, ... petit-enfant"; the legacy SingleParentDonor key supplies
the sole-donor fact, while transfers[].relation supplies the generation.
2025 and2026 ordinary family cash-gift allowance: BOI-ENR-DMTG-20-20-20,
I-A/I-B paragraphs90-280, published04Sep2025, explicitly current to today on26Nov2026.
"31 865 €" applies from01Jan2012; "tous les quinze ans";
"le donateur doit être âgé de moins de quatre-vingts ans"; recipient adult or
emancipated and declaration/registration within one month.
Source SHA256 fbddc40fd6c5ccf31366fb1f0d4cc02563002ff503725c8063ed21848185d4de.
The distinct temporary CGI790A bis housing provision is not this branch.
Held statutory article read 2026-11-26, corroborated by the current official bulletin:
https://bofip.impots.gouv.fr/bofip/3362-PGP.html/identifiant=BOI-ENR-DMTG-20-20-20-20250904
https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000048838931/2023-12-31 -/
/-- CGI790G IV dates the one-month declaration condition; CGI790A bis I/III
and BOI-ENR-DMTG-20-20-20 (04Sep2025), paragraphs760/790/800, date the
cash transfer and the sixth-following-month acquisition limit in2025/2026.
A malformed calendar date is not evidence of a qualifying dated gift. -/
def giftCalendarYmd? (s : String) : Option Int :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    if ys.length != 4 || ms.length != 2 || ds.length != 2 then none else
    (isoYmd? s).map fun (y, m, d) => Int.ofNat (y * 10000 + m * 100 + d)
  | _ => none

def giftDateForYear (g : CanonGlobal) (j : Lean.Json) : Bool :=
  match giftCalendarYmd? (TaxKernel.K.«date».str j) with
  | some d => d / 10000 == g.year
  | none => false

def giftCalendarInt (date : Int) : Bool :=
  0 < date && (isoYmd? s!"{date / 10000}-{date / 100 % 100}-{date % 100}").isSome

def childCashFacts25 (g : CanonGlobal) (t : Transfer) : Bool :=
  let j := ((TaxKernel.K.«transfers».arr g.raw).toList).getD 0 Lean.Json.null
  (g.year == 2025 || g.year == 2026) && g.transfers.length == 1 && t.kind == .gift && (t.relation == .child || t.relation == .grandchild)
    && t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0
    && TaxKernel.K.«frCashGiftFactsComplete».bool g.raw
    && TaxKernel.K.«frGiftSingleParentDonorConfirmed».bool g.raw
    && TaxKernel.K.«frGiftNoOtherExemptionsOrCreditsConfirmed».bool g.raw
    && TaxKernel.K.«frGiftNoPriorOrdinaryAcquisitions15YearsConfirmed».bool g.raw
    && TaxKernel.K.«frGiftTaxableDomesticCashConfirmed».bool g.raw
    && TaxKernel.K.«frCashFamilyExemption790GClaimed».bool g.raw
    && TaxKernel.K.«frRecipientAgeAtGiftConfirmed».bool g.raw
    && TaxKernel.K.«fullOwnership».bool j && TaxKernel.K.«declaredValueIsNet».bool j
    && TaxKernel.K.«assetCountry».str j == "FR" && TaxKernel.K.«assetKind».str j == "deposits"
    && giftDateForYear g j
    && decide (TaxKernel.K.«frDonorAgeAtGift».int g.raw (-1) >= 0)
    && decide (TaxKernel.K.«frPrior790GExemptCashSameDonor15Years».int g.raw (-1) >= 0)

def childCashExemption25 (g : CanonGlobal) (t : Transfer) : Int :=
  if childCashFacts25 g t && decide (TaxKernel.K.«frDonorAgeAtGift».int g.raw (-1) < 80)
      && (decide (t.recipientAge >= 18) || TaxKernel.K.«frGiftRecipientEmancipated».bool g.raw)
      && TaxKernel.K.«frGiftDeclarationWithinMonth».bool g.raw then
    min (pos t.statutoryValue) (pos (31865 - TaxKernel.K.«frPrior790GExemptCashSameDonor15Years».int g.raw))
  else 0

/- CGI790A bis I-III (2025 and2026): full-owned family cash, EUR100000 per same
donor/recipient and EUR300000 per recipient across the temporary period. Actual
cash applied to a new/VEFA housing acquisition is capped; deed after gift and no
later than the last day of the sixth following month. The recipient supplies
direct/full acquisition, deed/payment proof, primary residence or residential
rental without a same-tax-household tenant, and the five-year use undertaking.
This initial principal assessment is conditional on future continued compliance;
recapture and interest require a later dated event. No energy works, usufruct,
indivision, ordinary prior gifts, other exemptions or multiple current donors.
The exempt part is outside ordinary gift aggregation and cumulates with the
normal child or grandchild allowance (CGI790B; BOI980).
CGI790A bis I: "un enfant, un petit-enfant"; the legacy SingleParentDonor key
supplies the sole-donor fact, with the generation read from transfers[].relation. Donor and recipient age restrictions of790G
are not conditions of790A bis. Source read2026-11-26:
https://bofip.impots.gouv.fr/bofip/3362-PGP.html/identifiant=BOI-ENR-DMTG-20-20-20-20250904
Held exact CGI790-A-bis article, I-III; BOI730-1000.
2026 window read26Nov2026 from current04Sep2025BOFIP: "entre le15février2025
et le31décembre2026"; §970 "100000 € par un même donateur à un même donataire;
300000 € par donataire". §790: "dernier jour du sixième mois suivant le versement".
The five-year use conditions remain input undertakings; recapture is not this initial charge.
Source SHA256 fbddc40fd6c5ccf31366fb1f0d4cc02563002ff503725c8063ed21848185d4de. -/
def housingCashFacts25 (g : CanonGlobal) (t : Transfer) : Bool :=
  let j := (TaxKernel.K.«transfers».arr g.raw).getD 0 Lean.Json.null
  (g.year == 2025 || g.year == 2026) && g.transfers.length == 1 && t.kind == .gift && (t.relation == .child || t.relation == .grandchild)
    && t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0
    && TaxKernel.K.«frHousingCashFactsComplete».bool g.raw
    && TaxKernel.K.«frHousingSingleParentDonorConfirmed».bool g.raw
    && TaxKernel.K.«frHousingNoOtherExemptionsOrCreditsConfirmed».bool g.raw
    && TaxKernel.K.«frHousingNoPriorOrdinaryAcquisitions15YearsConfirmed».bool g.raw
    && TaxKernel.K.«frHousingTaxableDomesticCashConfirmed».bool g.raw
    && TaxKernel.K.«frHousing790AbisClaimed».bool g.raw
    && TaxKernel.K.«frHousingNo790GCashExemptionClaimed».bool g.raw
    && TaxKernel.K.«frHousingDatesAndPaymentsProven».bool g.raw
    && TaxKernel.K.«frHousingDirectFullPropertyAcquisitionConfirmed».bool g.raw
    && TaxKernel.K.«frHousingNoExcludedExpenseReliefConfirmed».bool g.raw
    && TaxKernel.K.«fullOwnership».bool j && TaxKernel.K.«declaredValueIsNet».bool j
    && TaxKernel.K.«assetCountry».str j == "FR" && TaxKernel.K.«assetKind».str j == "deposits"
    && giftDateForYear g j
    && giftCalendarYmd? (TaxKernel.K.«date».str j) == some (TaxKernel.K.«frHousingGiftDateYmd».int g.raw (-1))
    && decide (TaxKernel.K.«frHousingGiftDateYmd».int g.raw (-1) >= 20250215)
    && decide (TaxKernel.K.«frHousingGiftDateYmd».int g.raw (-1) <= 20261231)
    && decide (TaxKernel.K.«frHousingGiftDateYmd».int g.raw (-1) / 10000 == g.year)
    && decide (TaxKernel.K.«frHousingQualifyingAcquisitionCashApplied».int g.raw (-1) >= 0)
    && decide (TaxKernel.K.«frHousingPriorExemptSameDonorPeriod».int g.raw (-1) >= 0)
    && decide (TaxKernel.K.«frHousingPriorExemptAllDonorsPeriod».int g.raw (-1) >= TaxKernel.K.«frHousingPriorExemptSameDonorPeriod».int g.raw)

def housingMonthDays (year month : Int) : Int :=
  if month == 2 then
    if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28
  else if month == 4 || month == 6 || month == 9 || month == 11 then 30 else 31

def housingSixMonthEnd (date : Int) : Int :=
  let year := date / 10000
  let month := date / 100 % 100
  let endYear := year + (month + 5) / 12
  let endMonth := (month + 5) % 12 + 1
  endYear * 10000 + endMonth * 100 + housingMonthDays endYear endMonth

def housingCashExemption25 (g : CanonGlobal) (t : Transfer) : Int :=
  let giftDate := TaxKernel.K.«frHousingGiftDateYmd».int g.raw
  let deedDate := TaxKernel.K.«frHousingAcquisitionDeedDateYmd».int g.raw (-1)
  let use := TaxKernel.K.«frHousingUseKind».str g.raw
  let qualifiedUse := use == "primary" || (use == "rental" && !TaxKernel.K.«frHousingTenantSameTaxHousehold».bool g.raw)
  if housingCashFacts25 g t && TaxKernel.K.«frHousingNewOrVefaAcquisitionConfirmed».bool g.raw
      && giftCalendarInt deedDate
      && decide (deedDate > giftDate) && decide (deedDate <= housingSixMonthEnd giftDate)
      && qualifiedUse && TaxKernel.K.«frHousingFiveYearUseUndertaking».bool g.raw
      && !TaxKernel.K.«frHousingRetentionBreach».bool g.raw then
    min (pos t.statutoryValue) (min (pos (TaxKernel.K.«frHousingQualifyingAcquisitionCashApplied».int g.raw))
      (min (pos (100000 - TaxKernel.K.«frHousingPriorExemptSameDonorPeriod».int g.raw))
        (pos (300000 - TaxKernel.K.«frHousingPriorExemptAllDonorsPeriod».int g.raw))))
  else 0

/-- CGI1724, version2002-03-31 onward (official DILA LEGIARTI000006312863):
"arrondie à l'euro le plus proche", "0,50 ... comptée pour1", "au niveau du
 décompte de chaque impôt ou taxe". CGI784 allocates current acquisitions to
"les tranches les plus élevées" after prior gifts. Keep exact tariff fractions
through that allocation; round the current principal duty once. Applies to2025/2026.
Instrument-specific minimum registration charges require separate facts. -/
def dmtgAmount (it : InheritanceTax) (t : Transfer) : Int :=
  if it.exemptRelations.contains t.relation then 0 else
  let prior := it.priorWithin t
  let c := it.classFor t
  divR .halfUp (pos (c.ticks (it.taxableOf t (prior + t.statutoryValue))
    - c.ticks (it.taxableOf t prior))) BP

/-- CGI779II, national rule in2025/2026, version2013-01-01:
"un abattement de 159 325 € ... incapable de travailler dans des conditions
normales de rentabilité, en raison d'une infirmité physique ou mentale".
Exact full operative text: held779.md; SHA256
c1e5035aa3e15410c52f738d7f1dc1f2759d97bf84c11ea7f0198a25d00fa884.
https://www.legifrance.gouv.fr/codes/id/LEGISCTA000006199106/
Current DILA F14203 verified13May2026 confirms159325EUR and cumulation.
The per-transfer flag confirms the full statutory incapacity condition at
transmission, rather than age or a generic disability label. This initial
scope covers one acquisition with no earlier gifts, so no prior allowance
utilisation or change of incapacity status is inferred. CGI788IV, version
2020-08-01: "A défaut d'autre abattement"; its1594EUR default is replaced
when779II applies, rather than cumulated. -/
def disabilityAllowance (g : CanonGlobal) (t : Transfer) : Int :=
  let j := ((TaxKernel.K.«transfers».arr g.raw).toList).getD 0 Lean.Json.null
  if (g.year == 2025 || g.year == 2026) && g.transfers.length == 1
      && t.prior.isEmpty
      && TaxKernel.K.«frRecipient779IIInfirmityPreventsNormalProfitWorkConfirmed».bool j then
    159325 - (if t.kind == .inheritance &&
      [Relation.grandchild, .otherRelative, .unrelated].contains t.relation then 1594 else 0)
  else 0

/-- CGI777 TableauIII, official DILA LEGIARTI000030061736, version2014-12-30 onward,
read in the8November2026publication for both2025/2026:
"Entre parents jusqu'au 4e degré inclusivement"55%; "Entre parents au-delà du 4e degré
et entre personnes non-parentes"60%. The item input asserts the residual collateral
statutory band, excluding direct-line, spouse/PACS and named sibling branches.
An absent/invalid band is not evidence for either rate. No family-tree inference. -/
def collateralRate? (g : CanonGlobal) (rawIndex : Nat) : Option Int :=
  if g.year != 2025 && g.year != 2026 then some 6000 else
  let items := (TaxKernel.K.«transfers».arr g.raw).toList
  if items.length != g.transfers.length then none else
  match TaxKernel.K.«frCollateralKinshipBand».str (items.getD rawIndex Lean.Json.null) with
  | "throughFourthDegree" => some 5500
  | "beyondFourthDegree" => some 6000
  | _ => none

def charges (g : CanonGlobal) : List Charge :=
  (g.transfers.zipIdx.filter (fun pair => pair.1.relation != .charity)).zipIdx.filterMap fun (pair, i) =>
    let (t, rawIndex) := pair
    let rate := if t.relation == .otherRelative then collateralRate? g rawIndex else some 0
    rate.map fun selectedRate =>
      -- CGI779II: confirmed statutory incapacity; CGI788IV default is noncumulative.
      let inherited := { dmtg (t.kind == .inheritance) with
        extraAllowance := fun _ => disabilityAllowance g t }
      let ordinary := if t.relation == .otherRelative then
        { inherited with classes := inherited.classes.zipIdx.map fun (c, n) =>
            if n == 4 then { c with sched := Schedule.flat selectedRate } else c }
        else inherited
      let it := if housingCashFacts25 g t then
        { ordinary with exemptValue := fun _ => housingCashExemption25 g t }
        else if childCashFacts25 g t then
        { ordinary with exemptValue := fun _ => childCashExemption25 g t } else ordinary
      charge .estate it.name t.statutoryValue (fun v => if it.exemptRelations.contains t.relation then 0 else it.taxableOf t (it.priorWithin t + v))
        (fun _ => if g.year == 2025 || g.year == 2026 then dmtgAmount it t else it.tax t) (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}")
        (statute := (if housingCashFacts25 g t && t.relation == .grandchild then
            "CGI art.777 TableauI,790B,790A bis I-III (2025/2026 qualified grandchild new-housing cashgift; conditional5yearuse)"
          else if childCashFacts25 g t && t.relation == .grandchild then
            "CGI art.777 TableauI,790B,790G I-IV (2025/2026 qualified grandchild cashgift)"
          else if housingCashFacts25 g t then "CGI art.777 TableauI,779I,790A bis I-III (2025/2026 qualified new-housing cashgift; conditional5yearuse)"
          else if childCashFacts25 g t then "CGI art. 777 Tableau I, 779 I, 790 G I-IV (2025/2026 qualified child cashgift)"
          else "CGI art. 777 (Tableaux I-III), 779, 784, 788 IV, 790 B, 790 E, 796-0 bis")
          ++ (if disabilityAllowance g t > 0 then "; CGI779II (2025/2026 confirmed statutory incapacity; CGI788IV not cumulated)" else "")
          ++ (if g.year == 2025 || g.year == 2026 then "; CGI1724 (2002-03-31 onward): current principal duty rounded once to nearest EUR, 0.50 up, after CGI784 progression" else ""))

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 droits de mutation à titre gratuit", id := some FrGlobal.FamilyIds.fam4300DroitsDeMutationATitreGratuit, covers := [.estate],
     run := fun args g prev =>
       charges g }]

def absent : List Absent :=
  []

def notes : List String := ["FR 4300: CGI art. 777, 779, 784, 796-0 bis (local copies); qualified familycashgift CGI790G applies2025/2026 (current BOI20-20-20). CGI1724 rounds the principal duty once to nearest EUR for2025/2026 after CGI784 prior-gift progression; instrument-specific minimum registration charges are not represented."]

def cashDateNotes (g : CanonGlobal) : List String :=
  if g.year != 2025 && g.year != 2026 then [] else
  if !(TaxKernel.K.«frCashFamilyExemption790GClaimed».bool g.raw || TaxKernel.K.«frHousing790AbisClaimed».bool g.raw) then [] else
  (TaxKernel.K.«transfers».arr g.raw).toList.filterMap fun j =>
    if TaxKernel.K.«kind».str j != "gift" || !["child", "grandchild"].contains (TaxKernel.K.«relation».str j) then none else
    if !giftDateForYear g j then
      some "4300 cash gift dates: a calendar transfer date in the rule year is required to assess the dated cash-gift exemption"
    else if TaxKernel.K.«frHousing790AbisClaimed».bool g.raw &&
        (giftCalendarYmd? (TaxKernel.K.«date».str j) != some (TaxKernel.K.«frHousingGiftDateYmd».int g.raw (-1)) ||
         !giftCalendarInt (TaxKernel.K.«frHousingAcquisitionDeedDateYmd».int g.raw (-1))) then
      some "4300 cash gift dates: CGI790A bis requires consistent gift dates and a calendar acquisition date; the housing exemption is unassessed"
    else none

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.transfers.any (·.relation == .charity) then ["gifts and legacies to charities (art. 794-795) not charged"] else [])
  ++ (if g.transfers.any (fun t => t.homeValue ≠ 0 || t.businessValue ≠ 0) then ["Dutreil (art. 787 B) and main-home (art. 764 bis) reliefs not modelled"] else [])
  ++ (if g.transfers.any (fun t => t.kind == .inheritance && t.relation == .grandchild) then ["grandchildren inheriting by representation (art. 779 I) not modelled: 1 594 € (art. 788 IV) applied"] else [])
  ++ cashDateNotes g
  ++ (if (g.year == 2025 || g.year == 2026) &&
      (g.transfers.zipIdx.any fun pair => pair.1.relation == .otherRelative && (collateralRate? g pair.2).isNone)
    then ["Other-relative transfer duty is not computed: CGI777 TableauIII requires frCollateralKinshipBand throughFourthDegree or beyondFourthDegree for the actual residual collateral relationship; a generic otherRelative label does not establish the tariff."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dmtgAmount (dmtg true) { kind := .inheritance, value := 300000, relation := .child } == 38194
#guard dmtgAmount (dmtg true) { kind := .inheritance, value := 300000, relation := .spouse } == 0
#guard dmtgAmount (dmtg true) { kind := .inheritance, value := 100000, relation := .unrelated } == 59044
#guard dmtgAmount (dmtg true) { kind := .inheritance, value := 40000, relation := .sibling } == 8424
-- art. 784: a gift of 200 000 to a child 10 years after one of 200 000 bears the tax on the second slice
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dmtgAmount (dmtg false) { kind := .gift, value := 200000, relation := .child, prior := [(200000, 10)] } == 40000
#guard dmtgAmount (dmtg false) { kind := .gift, value := 200000, relation := .child, prior := [(200000, 16)] } == 18194
-- art. 790 E, Tableau II: a 200 000 € gift to a spouse: 119 276 taxable: 403.6 + 786 + 2 389.95 + 17 482.2
#guard dmtgAmount (dmtg false) { kind := .gift, value := 200000, relation := .spouse } == 21062
#guard dmtgAmount (dmtg true) { kind := .inheritance, value := 900000, relation := .spouse } == 0
-- art. 790 B: 31 865 € on a grandchild's gift; art. 788 IV: 1 594 € on other shares of an inheritance
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dmtgAmount (dmtg false) { kind := .gift, value := 31865, relation := .grandchild } == 0
#guard dmtgAmount (dmtg true) { kind := .inheritance, value := 11594, relation := .unrelated } == 6000
#guard dmtgAmount (dmtg false) { kind := .gift, value := 10000, relation := .unrelated } == 6000

end FrGlobal.Transfers
