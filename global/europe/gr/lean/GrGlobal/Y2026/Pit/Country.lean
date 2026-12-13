import GrGlobal.Y2026.Pit.Calc

-- Copied from the vendored 1.x `GRTax/Country.lean` by y2026/tools/pit_copy.py (namespace GRTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-! # The contract: canonical household in, one output line out (amounts in cents; `Main` writes euros) -/

namespace GRTax26
open TaxKernel Lean

/-- Dependent children (art. 11 par. 1(β)): under 18, or 18-24 in education when `gr_childrenInEducation`. -/
def dependants (c : HouseholdLine) : Nat :=
  let edu := (c.bool? "gr_childrenInEducation").getD false
  (c.children.filter fun k => k.age < dependantAgeLimit || (edu && k.age < studentAgeLimit)).length

/-- ΚΦΕ art. 28Α(2)(α): the annual minimum wage grows by 10 % for each three-year period after the second,
compounding. Art. 28Γ(1), from tax year 2023: “δεν εφαρμόζονται για τα τρία (3) πρώτα έτη” from first start;
“Για το τέταρτο έτος ... μειώνεται κατά δύο τρίτα (2/3)” and “Για το πέμπτο έτος ... μειώνεται κατά ένα τρίτο (1/3)”.
The per-adult gr_art28CCountedBusinessYear1/2 input is the 1-based business year since first start, excluding
interruption periods under art. 28Δ. gr_yearsInBusiness is the legacy household default in the same counted-year units; nonpositive values are unspecified. -/
def presumedMinimum (c : HouseholdLine) (i : Nat) : Int :=
  let suffix := if i = 0 then "1" else "2"
  let validYear := fun (value : Option Int) =>
    match value with
    | some y => if 0 < y then some y else none
    | none => none
  let counted := validYear (c.int? ("gr_art28CCountedBusinessYear" ++ suffix))
  let years := match counted with
    | some y => some y
    | none => validYear (c.int? "gr_yearsInBusiness")
  -- The annual statutory wage is a rule value for published years; historical inputs remain explicit.
  let monthly := match publishedMinWageMonthly c.year with
    | some mw => some mw
    | none => c.int? "gr_minWageMonthly"
  match monthly, years with
  | some mw, some yrs =>
    let base := eur (14 * mw)
    let steps : Nat := if yrs ≥ 13 then 3 else if yrs ≥ 10 then 2 else if yrs ≥ 7 then 1 else 0
    let grown := (List.range steps).foldl (fun a _ => divR .halfUp (a * 11) 10) base
    -- ΚΦΕ art.28Γ(1): «δεν εφαρμόζονται για τα τρία (3) πρώτα έτη»; fourth/fifth-year reductions apply to either input spelling.
    if yrs ≤ 3 then 0
    else if yrs = 4 then divR .down grown 3
    else if yrs = 5 then divR .down (2 * grown) 3
    else grown
  | _, _ => 0

/-- ΚΦΕ art. 28Α(6)(ζ), inserted by ν. 5246/2025 art. 5(2), from tax year 2025 (art. 47(2)):
“σε μητέρες κατά το έτος του τοκετού ή της υιοθεσίας ή αναδοχής τέκνου και τα δύο (2) επόμενα έτη.”
The per-adult gr_art28AMotherEventYear1/2 input asserts the adult is the mother and gives that event year. -/
def art28AMotherException (c : HouseholdLine) (i : Nat) : Bool :=
  let suffix := if i = 0 then "1" else "2"
  let taxYear := Int.ofNat c.year
  match c.int? ("gr_art28AMotherEventYear" ++ suffix) with
  | some eventYear => c.year ≥ 2025 && eventYear ≤ taxYear && taxYear ≤ eventYear + 2
  | none => false

/-- Which adult (0 or 1) declares the dependent children when the two adults are not married
(ΚΦΕ ν. 4172/2013 art. 11 par. 1(β) & art. 67 par. 1 separate returns; ν. 4512/2018 art. 214 A21):
explicit `gr_childrenWith` (`1` or `2`) if given, otherwise the higher-income adult. -/
def childrenWith (c : HouseholdLine) : Nat :=
  match c.int? "gr_childrenWith" with
  | some n => if n = 2 then 1 else 0
  | none =>
    match c.adults with
    | a0 :: a1 :: _ =>
      if a1.wages + a1.pension + a1.selfEmployment > a0.wages + a0.pension + a0.selfEmployment then 1 else 0
    | _ => 0

def toPersons (c : HouseholdLine) : List Person :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 2 then (if i = 0 then half1 x else half2 x) else x
  let kids := dependants c
  -- ΚΦΕ arts.39(1),67(4)(α): recorded rents belong to the named recipient, for both rule years.
  let recordRents := (c.raw.getObjValAs? (Array Int) "_gr_recordRentByPerson").toOption.getD #[]
  let assignedRent := recordRents.foldl (· + ·) 0
  c.adults.zipIdx.map fun (a, i) =>
    let sfx := if i = 0 then "1" else "2"
    let pm := presumedMinimum c i
    -- ΚΦΕ art.28Α(1): «το ετήσιο ελάχιστο εισόδημα ... τεκμαίρεται ότι δεν υπολείπεται»; a current per-adult counted business year also states activity with zero profit.
    let currentBusinessYear := (c.int? ("gr_art28CCountedBusinessYear" ++ sfx)).getD 0
    -- Internal cents-valued result of the art.13 concept, kept separate from insured cash wages.
    let rawAdults := (c.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
    let rawAdult := (rawAdults[i]?).getD Json.null
    let benefit := (rawAdult.getObjValAs? Int "_gr_wageBenefitCents").toOption.getD 0
    { wages := eur a.wages, wageBenefit := pos benefit,
      -- ν.4387/2016 art.38(1), replaced by ν.4670/2020 art.34: documented insurable in-kind remuneration (cents); 0 for PD62/2025 art.152(1) voluntary operational supply.
      insurableInKind := pos ((c.int? ("gr_insurableBenefitInKindCents" ++ sfx)).getD 0),
      pension := eur a.pension, selfEmp := eur a.selfEmployment, age := a.age,
      -- ΚΦΕ art.14(1)(δ): actual compulsory wage-related employee deductions; no pension-health/resource amounts here.
      employeeContributionsPaid := (c.int? ("gr_paidEmployeeContributionsCents" ++ sfx)).map pos,
      kids := if n = 2 && !c.married && i ≠ childrenWith c then 0 else kids,
      interest := share (eur c.interest) i, dividends := share (eur c.dividends) i,
      rent := share (eur (c.rentalIncome - assignedRent)) i + eur ((recordRents[i]?).getD 0),
      gains := share (eur c.capitalGains) i,
      substantial := (c.bool? "gr_substantialHolding").getD false,
      art5G := (c.bool? ("gr_art5G" ++ sfx)).getD false,
      cardSpent := (c.int? ("gr_cardSpending" ++ sfx)).map eur,
      presumedMin := if (a.selfEmployment ≠ 0 || 0 < currentBusinessYear) && !art28AMotherException c i then pm else 0,
      -- ν.4387/2016 art.20(1),(2),(5)-(6): own-right e-EFKA pensions; explicitly stated exceptions.
      pensionResourceExempt := (c.bool? ("gr_pensionResourceExempt" ++ sfx)).getD false ||
        (c.bool? ("gr_pensionNotOwnRightEfka" ++ sfx)).getD false ||
        ((c.bool? ("gr_publicSector" ++ sfx)).getD false && a.age < 62) ||
        (c.children.length ≥ 4 && kids > 0),
      pensionNoSupplementary := (c.bool? ("gr_pensionNoSupplementary" ++ sfx)).getD false,
      publicSector := (c.bool? ("gr_publicSector" ++ sfx)).getD false,
      -- art. 14(1)(ε) and art. 19(1): the household's `pensionContributions` and `charitable` are the first adult's
      voluntaryPension := if i = 0 then eur c.pensionContributions else 0,
      donations := if i = 0 then eur c.charitable else 0 }

def sumBy (l : List Int) : Int := l.foldl (· + ·) 0

/-- ν.4387/2016 art.38(1), replaced by ν.4670/2020 art.34: «επί των πάσης φύσεως αποδοχών των εργαζομένων» (in force 2025 and 2026).
    PD 62/2025 art.152(1): «Παροχές σε είδος προς εργαζομένους, οι οποίες χορηγούνται αυτούσιες εξ ελευθεριότητας του εργοδότη και όχι ως αντάλλαγμα της παρεχόμενης εργασίας ... εφόσον εξυπηρετούν λειτουργικές ανάγκες της επιχείρησης» (in force 2025 and 2026).
    ΚΦΕ ν.4172/2013 art.13(2), replaced by ν.4646/2019 art.4: income-tax list-price scale does not establish the e-EFKA insurable benefit value.
    Official sources: https://api.et.gr/apilaw/1/2020/4670/pdf (SHA256 618d8f0fa0d4f9c734d36cb090d59497528747ec09f5279589a46cf5fb6e1181),
    https://api.et.gr/apilaw/2/2025/62/pdf (SHA256 c1468c507d5bb7720782984af44597e4db7fed9a50f55b978739b7ea1a4ac9dd),
    held copy GR_Law4646_2019.pdf (SHA256 0f719d12406969b9632f9e19a4a60cf9d3ff78ad8b68b6859a8421b87e5b3b13a). -/
def carInsuranceUnsupported (c : HouseholdLine) (ps : List Person) : List String :=
  let rawAdults := (c.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
  let unassessed := ps.zipIdx.any fun (p, i) =>
    let rawAdult := (rawAdults[i]?).getD Json.null
    let carList := (rawAdult.getObjValAs? Int "companyCarListPrice").toOption.getD 0
    let sfx := if i = 0 then "1" else "2"
    (carList > 0 || p.wageBenefit > 0) && (c.int? ("gr_insurableBenefitInKindCents" ++ sfx)).isNone
  if unassessed then
    ["2100/2200 GR company-car contributions unassessed: for a covered employee, contractual private-use remuneration is within ν.4387/2016 art.38(1), including remuneration without cash wages. companyCarListPrice supports the ΚΦΕ art.13(2) income-tax calculation; it supplies neither employment classification nor an independent insurable benefit value. Supply gr_insurableBenefitInKindCents1/2 (cents) for documented insurable remuneration (or 0 for a PD62/2025 art.152(1) voluntary operational supply)."]
  else []

def out (args : List String) (c : HouseholdLine) : Out :=
  let year := if c.year < 2022 then 2025 else c.year
  let ps := toPersons c
  let ks := ps.map (personCalc year · (args.contains "--oecd") (args.contains "--eurostat") (args.contains "--euromod"))
  let pk := ps.zip ks
  let s (f : Calc → Int) := sumBy (ks.map f)
  let kids := dependants c
  -- child benefit family: spouses together; an unmarried couple's children belong to the declaring parent alone
  -- Convention (--euromod): EUROMOD assigns the child to the lower-income parent of an unmarried couple for the A21
  -- equivalence scale (ν. 4512/2018 art. 214 par. 3; EUROMOD Greece country report convention section).
  let benefitParentIdx : Nat :=
    if args.contains "--euromod" then
      match c.adults with
      | a0 :: a1 :: _ =>
        if a0.wages + a0.pension + a0.selfEmployment ≤ a1.wages + a1.pension + a1.selfEmployment then 0 else 1
      | _ => childrenWith c
    else childrenWith c
  let (parents, fam) : Nat × Int :=
    if c.isCouple && c.married then (2, sumBy (pk.map fun (p, k) => benefitIncome p k))
    else if c.isCouple then
      (1, match pk[benefitParentIdx]? with | some (p, k) => benefitIncome p k | none => 0)
    else (1, sumBy (pk.map fun (p, k) => benefitIncome p k))
  let regularBen := childBenefit parents kids fam
  -- ν. 4917/2022 art. 54(5): “το μηνιαίως χορηγούμενο ποσό του επιδόματος προσαυξημένο κατά το ήμισυ”.
  -- ν. 4997/2022 art. 4(5): “πρόσθετη έκτακτη δόση για το έτος 2022 ... μηνιαίως χορηγούμενο ποσό του επιδόματος προσαυξημένο κατά το ήμισυ”.
  -- ν. 5072/2023 art. 118(8): “μηνιαίως χορηγούμενο ποσό του επιδόματος προσαυξημένο κατά το ήμισυ”.
  -- ν. 5162/2024 art. 18(7): “ισούται με το μηνιαίως χορηγούμενο ποσό του επιδόματος”.
  -- The canonical household represents a full-year A21 beneficiary; these instalments apply only in their stated year.
  -- Convention (`--oecd`, not statute): OECD Taxing Wages / TaxBEN models ongoing regular A21 schedule only (ν. 4512/2018 art. 214), excluding ad-hoc one-off instalments.
  let ben := if args.contains "--oecd" then regularBen  -- ν. 4512/2018 art. 214: regular A21 schedule selected by the OECD convention flag
    else if year = 2022 then regularBen + 2 * (divR .down regularBen 8)  -- ν. 4917/2022 art. 54(5), ν. 4997/2022 art. 4(5)
    else if year = 2023 then regularBen + divR .down regularBen 8  -- ν. 5072/2023 art. 118(8)
    else if year = 2024 then regularBen + divR .down regularBen 12  -- ν. 5162/2024 art. 18(7): «ισούται με το μηνιαίως χορηγούμενο ποσό του επιδόματος» (one monthly amount)
    else if year = 2025 then regularBen + divR .down regularBen 8  -- ν. 5219/2025 (2025)
    else regularBen
  let detail : List (String × Json) :=
    [Out.d "taxableIncome_cents" (s (·.scaleBase)), Out.d "taxBeforeCredits_cents" (s (·.taxScale)),
     Out.d "art16Reduction_cents" (s (·.creditUsed)), Out.d "art16Full_cents" (s (·.creditFull)),
     Out.d "employeeContributionsDeducted_cents" (s (·.employeeContributionsDeducted)), Out.d "pensionResource_cents" (s (·.pensionResource)), Out.d "efka_cents" (s (·.efka)), Out.d "rentTax_cents" (s (·.rentTax)), Out.d "dividendTax_cents" (s (·.divTax)),
     Out.d "interestTax_cents" (s (·.intTax)), Out.d "gainTax_cents" (s (·.gainTax)),
     Out.d "art5GExempt_cents" (s (·.exempt5G)), Out.d "dependants" kids, Out.d "year" year,
     Out.d "benefitIncome_cents" fam, Out.d "benefitParents" parents]
    ++ (ks.zipIdx.map fun (k, i) => Out.d s!"mainTax{i+1}_cents" k.mainTax)
  -- Convention (--euromod): EUROMOD applies art. 16 credit jointly for spouses (ΚΦΕ art. 67 par. 4(α); EUROMOD GR convention: credits of both spouses offset the joint wageShareTax before flooring at zero)
  let em := args.contains "--euromod"
  -- When pooled credits >= total tax, the remaining unused credit from the lower-income spouse reduces the other's tax further; adj only applies in that case (ΚΦΕ art. 67 par. 4(α))
  let jointCreditAdj := if em && c.married && c.isCouple && s (·.creditFull) ≥ s (·.taxScale) then
    pos (s (·.taxScale) - s (·.creditUsed))  -- ΚΦΕ art. 67 par. 4(α); EUROMOD convention: pool credits against total joint tax
  else 0
  Out.make c "GR" "EUR" (s Calc.incomeTax - jointCreditAdj) (surtaxes := [("cardSpendingPenalty", s (·.cardPenalty)), ("solidarity43A", s (·.solidarity))])
    (employeeSocial := s (·.efka)) (benefits := ben) (detail := detail)
    (unsupported := ["self-employed EFKA contributions (fixed monthly categories, ν. 4387/2016 art. 39)",
      "presumptive living-expense income (τεκμήρια, arts. 31-34)", "art. 28Α minimum requires counted business-year facts; years outside 2025/2026 also require gr_minWageMonthly; agricultural-income offset not modelled",
      "deductions and credits needing receipts (art. 18 medical, art. 19 donations)", "ΕΝΦΙΑ and other property taxes",
      "working-pensioner resource: ordinary full-year own-right e-EFKA pension assumed; gr_pensionNotOwnRightEfka1/2 excludes other pensions, gr_pensionResourceExempt1/2 states art.20(5)-(6) exceptions, gr_pensionNoSupplementary1/2 removes the supplementary share; partial-year overlap, parallel insured activities and income-tax treatment of this non-contributory resource are not modelled",
      "pensioner solidarity deductions and supplementary-pension contribution base", "art. 5Α / 5Β foreign-income regimes (no foreign income in the contract)",
      "employee contribution split by branch (only the 13.37 % total is modelled)"] ++
      -- ν. 4387/2016 art. 97: 2022 EFKA statutory split Jan-May 14.12% / Jun-Dec 13.87%; EUROMOD 30-June convention uses Jun rate (13.87%) on full year
      (if year = 2022 then ["2022: EFKA statutory split Jan-May (14.12%, ν. 4387/2016 art. 97) / Jun-Dec (13.87%); EUROMOD convention uses 30-June rate (13.87%) on full year; art. 43Α on pensions and on wages flagged gr_publicSector1/2 only (art. 72 par. 74); 2022 ceiling 6,500 € a month (ν. 4387/2016 art. 38 par. 2)"] else []) ++
      carInsuranceUnsupported c ps)

def country : Country :=
  { code := "GR", name := "Greece", currency := "EUR", year := "2026", compute := out [], computeWith := out }

end GRTax26

-- B6 statute tests: begin (euro cents, tax year 2026; expected values by arithmetic from the anchored values (GrGlobal/Anchors.lean) and the quoted ΚΦΕ articles; not the model's output)
/- ΚΦΕ art. 15 par. 1 (α) as replaced by ν. 5246/2025 art. 3 (from 2026): 9 % to 10 000, 20 % to 20 000, 26 % to 30 000,
   34 % to 40 000, 39 % to 60 000, 44 % above. Age 40, no children.
   50 000: 900 + 2 000 + 2 600 + 3 400 + 3 900 = 12 800 EUR; 70 000: 12 800 + 3 900 + 4 400 = 21 100 EUR.
   The anchored base list, read as a schedule, gives the same figures as the schedule the model uses. -/
-- provenance: statute (ΚΦΕ art. 15 par. 1 (α) (ν. 5246/2025 art. 3), via anchor anchor_GRTax26_scale2026base)
#guard (GRTax26.scale2026 0 40).ticks 5000000 == 1280000 * 10000
#guard (GRTax26.scale2026 0 40).ticks 7000000 == 2110000 * 10000
#guard (TaxKernel.Schedule.ofList GRTax26.scale2026base).ticks 5000000 == 1280000 * 10000
#guard (TaxKernel.Schedule.ofList GRTax26.scale2026base).ticks 7000000 == 2110000 * 10000
/- ΚΦΕ art. 28Α (2) (α): presumed minimum income = the annual minimum wage, 14 x 920 = 12 880 EUR (2026), +10 % for each
   three-year period after the second; art. 28Γ (1): none in the first three years, two thirds off in the fourth, one
   third off in the fifth. Business year 3: 0; 4: 12 880 / 3 = 4 293,33 -> 429 333; 5: 2 x 12 880 / 3 = 8 586,66 ->
   858 666; 6: 1 288 000; 7: 12 880 x 1,1 = 14 168 EUR. -/
-- provenance: statute (ΚΦΕ art. 28Α (2) (α), 28Γ (1); 2026 minimum wage 920 EUR, via anchor anchor_GRTax26_publishedMinWageMonthly_2026)
#guard GRTax26.presumedMinimum { id := "g", year := 2026, raw := Lean.Json.mkObj [("gr_art28CCountedBusinessYear1", 3)] } 0 == 0
#guard GRTax26.presumedMinimum { id := "g", year := 2026, raw := Lean.Json.mkObj [("gr_art28CCountedBusinessYear1", 4)] } 0 == 429333
#guard GRTax26.presumedMinimum { id := "g", year := 2026, raw := Lean.Json.mkObj [("gr_art28CCountedBusinessYear1", 5)] } 0 == 858666
#guard GRTax26.presumedMinimum { id := "g", year := 2026, raw := Lean.Json.mkObj [("gr_art28CCountedBusinessYear1", 6)] } 0 == 1288000
#guard GRTax26.presumedMinimum { id := "g", year := 2026, raw := Lean.Json.mkObj [("gr_art28CCountedBusinessYear1", 7)] } 0 == 1416800
-- B6 statute tests: end
