import SiGlobal.Model
/-!
# Slovenia: ordinary employer contributions, 2022-2024
national rule.
Official ZPSV NPB14, operative8/11/12/13/14, amendments through26/14,
https://pisrs.si/pregledPredpisa?id=ZAKO984
https://pisrs.si/api/rezultat/neuradno-precisceno-besedilo/10621331
SHA256903be1d48daf7ffb87b64776e32374875d12038597f0858cfeb3c9dfe01f040a.
These fixed rates are in force2022/2023/2024, and unchanged2025/2026 in this
same current operative law; no yearly indexed amount is typed or carried.
8: "delodajalci po stopnji 8,85%";
11(1): "delodajalci za zavarovance iz 1., 2., in 3. točke ... 6,56%";
12(1): "delodajalci za zavarovance iz 1., 2., 3. točke ... 0,53%";
13: "delodajalci po stopnji 0,10%";
14: "delodajalci po stopnji 0,06%".
Original Slovene with diacritics and complete operative conditions/quotes in
nc1/SI_EMPLOYER_HISTORY/law_manifest.json, beside each rate.

ZPIZ-2 14/144/152/153, NPB18-26 ordinary domestic employment/base/payers
read in each published version; ZZVZZ15/48-50 NPB34-41 and ZUTD54/134-137
NPB12-16 read separately. Each original URL/version/HTML-equivalent JSON hash
and quotes retained in the manifest, not inferred from referee figures.
ZSDP-1 9/10/12 NPB6 + heldNPB7 ties parental base/payer to pension base.
ZUTD-A39: "pogodbo o zaposlitvi za nedoločen čas ... oproščen ... za dve leti";
"za določen čas ... v višini petkratnika" (official original
https://pisrs.si/api/rezultat/neuradno-precisceno-besedilo/468442305,
SHA2560887f4d031d4c02e1a392d50939042c70d8d234bf277e0171d425b9235ef66c9).
ZDOsk-1 137: "Prispevki ... se začnejo zbirati za obdobje od vključno
1. julija 2025 dalje"; therefore no DO component in2022-2024 (officialNPB2
https://pisrs.si/api/rezultat/neuradno-precisceno-besedilo/296817353,
SHA2563b3a6ac939099cef00d039f4bc940c59907157c1aa9e4391e02f26ef495757e6).

siEmployerOrdinaryAnnualBase=true declares each adult's wages the final
ordinary common taxable employer base from a domestic employer, with no
monthly shortfall, exempt remuneration, employer relief/refund/exempt entity,
foreign coverage/employer, and indefinite employment beyond its firsttwo years.
The flag supplies conditions, not a rate or a referee expected value.
Known contrary flags and wage-earners aged60+ remain gradeC (ZPIZ-2 156 older
relief; within-year birthday treatment not modelled). Contract/relief/minimum
computations and company distributions remain not modelled. Indexed minima
are not calculated; no annual figure is copied. Other historical families/PIT
stay unread. Existing2025/2026 implementation is not changed by this family;
exact same boundary inputs in bothkeys are compared with the old executable.
Annual whole-unit rounding follows the existing kernel convention, not a new
statutory rounding assertion.
-/
namespace SiGlobal.HistoricalEmployer
open TaxKernel TaxKernel.Global

def contribs : List (Contribution × String) :=
  [({ name := "Pokojninsko in invalidsko zavarovanje", sched := Schedule.flat 885, ceiling := -1 },
      "ZPSV8: delodajalci po stopnji 8,85%; ordinary employer2022-2024"),
   ({ name := "Zdravstveno zavarovanje", sched := Schedule.flat 656, ceiling := -1 },
      "ZPSV11(1): delodajalci ... po stopnji 6,56%; ordinary employer2022-2024"),
   ({ name := "Poškodbe pri delu in poklicne bolezni", sched := Schedule.flat 53, ceiling := -1 },
      "ZPSV12(1): delodajalci ... po stopnji 0,53%; ordinary employer2022-2024"),
   ({ name := "Starševsko varstvo", sched := Schedule.flat 10, ceiling := -1 },
      "ZPSV13: delodajalci po stopnji 0,10%; ordinary employer2022-2024"),
   ({ name := "Zavarovanje za primer brezposelnosti", sched := Schedule.flat 6, ceiling := -1 },
      "ZPSV14: delodajalci po stopnji 0,06%; ZUTD-A39 scope excluded; ordinary employer2022-2024")]

def outsideProfile (g : CanonGlobal) : Bool :=
  !(g.household.bool? "siEmployerOrdinaryAnnualBase").getD false ||
  g.entity == .company ||
  (g.household.bool? "siEmployerMinimumShortfall").getD false ||
  (g.household.bool? "siEmployerForeignInsurance").getD false ||
  (g.household.bool? "siEmployerRelief").getD false ||
  (g.household.bool? "siEmployerFixedTerm").getD false ||
  (g.household.bool? "siEmployerIndefiniteFirstTwoYears").getD false ||
  (g.household.bool? "siEmployerDisabledEntity").getD false ||
  g.household.adults.any (fun a => 0 < a.wages && 60 ≤ a.age)

def charges (y : Nat) (g : CanonGlobal) : List Charge :=
  if outsideProfile g then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, st) =>
      charge .sscEmployer c.name a.wages id c.amount
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute := st ++ s!"; {y}: final ordinary common statutory employee employer-base profile declared")

def family (y : Nat) : Family :=
  { name := "2200 ordinary employer contributions", covers := [.sscEmployer],
    run := fun _ g _ => charges y g }

def profileNotes (g : CanonGlobal) : List String :=
  if outsideProfile g then
    ["2200 employer contributions: historical final ordinary base profile absent or minimum shortfall/foreign insurance/relief/contract/entity/older-worker condition outside scope (incomplete)"]
  else ["Historical employer contributions: final common ordinary statutory base declared; indexed minimum, specific reliefs/refunds and other payroll quantities not modelled"]

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => profileNotes g,
    notes := [s!"{y}: ordinary employer contribution family only; official primary provisions read, other global families/PIT unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ ([2022, 2023, 2024].map fun y => SiGlobal.model.forYear (plan y)) }
end SiGlobal.HistoricalEmployer
