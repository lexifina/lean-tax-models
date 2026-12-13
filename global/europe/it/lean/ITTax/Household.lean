import ITTax.Local
import ITTax.LocalScope
import ITTax.IseeParents
import ITTax.EmployeeScheme
import ITTax.PensionCoord
import ITTax.Auu
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# The contract household (`cmp/shared/CONTRACT.md`) under Italian law, 2025, resident in Roma Capitale

* Each adult is a taxpayer (individual taxation). Household investment income, rent, pension-fund contributions and
  gifts are split equally between two adults (`half1`/`half2`, contract convention).
* Wages are gross pay of an ordinary private-sector employee; INPS employee contributions are deducted from them to
  give the reddito di lavoro dipendente (TUIR art. 51 c. 2 a)). Self-employment income is taken as net income under
  the ordinary regime, with no INPS contributions (not modelled). Pensions: art. 13 c. 3.
* Interest, dividends and capital gains: 26 % imposta sostitutiva (DL 66/2014 art. 3), outside IRPEF and the
  addizionali (reported as a surtax). Government-bond interest (12,5 %) is not distinguished.
* Rent: the landlord chooses cedolare secca (21 % of the canone, D.Lgs. 23/2011 art. 3) or IRPEF on 95 % of it;
  `--rent=cedolare|irpef` forces a choice; the default takes whichever leaves the household more.
* Spouse: "a carico" when married and the other's reddito complessivo (with cedolare income) is at most 2.840,51;
  children aged 21-29 are taken as dependants with no income; their art. 12 c) detrazione is split 50/50 between
  married parents, or 100 % to the parent whose spouse is dependent.
* AUU: children under 21; ISEE from current incomes, no assets (see `ITTax.Auu`).
-/

namespace ITTax
open TaxKernel Lean

inductive RentMode | cedolare | irpef
  deriving Repr, DecidableEq, Inhabited

structure Result where
  people : List (Person × Irpef × Int × Int × Int)  -- person, irpef, regionale, comunale, inps
  cedolareTax : Int
  capitalTax : Int
  auu : Int
  isee : Int
  rent : RentMode
  deriving Inhabited

def Result.incomeTax (r : Result) : Int :=
  r.people.foldl (fun a (_, t, _, _, _) => a + t.netta - t.ti - t.cuneo) 0
def Result.local (r : Result) : Int := r.people.foldl (fun a (_, _, g, c, _) => a + g + c) 0
def Result.social (r : Result) : Int := r.people.foldl (fun a (_, _, _, _, s) => a + s) 0
def Result.net (r : Result) (gross : Int) : Int :=
  gross - r.incomeTax - r.cedolareTax - r.capitalTax - r.local - r.social + r.auu

/-- Split a household total over `n` adults (1 or 2), cents. -/
def share (n : Nat) (i : Nat) (x : Int) : Int := if n < 2 then x else if i = 0 then half1 x else half2 x

def compute (c : HouseholdLine) (mode : RentMode) (oecd : Bool := false) (em : Bool := false)
    (employmentExemptions : List (Nat × Int) := []) : Result :=
  let n := c.adults.length
  let y := c.year
  let rentC := eur (max 0 c.rentalIncome) -- D.Lgs. 23/2011 art. 3(2),(6); TUIR art. 37: contractual rent, not a rental loss.
  -- TUIR art. 12(1)(c), 21+ in 2022–24, 21–29 from 2025 or «con disabilità accertata».
  -- The disability input includes art. 12(2) dependency and full-year entitlement.
  -- JRC IT_2025 tinna_it includes «dag<=30»; TUIR art. 12(1)(c) says «inferiore a 30 anni».
  let creditChildren := c.children.zipIdx.filter fun (child, idx) => 21 ≤ child.age ∧
    (child.age < 30 ∨ y < 2025 ∨ (em && y == 2025 && child.age == 30) ∨ ((y == 2025 || y == 2026) &&
      boolField ((TaxKernel.K.«children».arr c.raw).toList.getD idx Json.null) "itDependentDisabilityArticle3"))
  let base (i : Nat) (a : Adult) : Person :=
    let w := eur a.wages
    let contributionPay := if em then comparisonEmployeePay y w else w
    let rentI := share n i rentC
    let insurance := ITTax.EmployeeScheme.adjustCigs y c.raw contributionPay (inpsMaxY y) (inpsY y oecd contributionPay em) (oecd || em)
    let remuneration := w + ITTax.PensionCoord.includedEmployerExcess y c.raw i
    let exempt := min (pos (remuneration - insurance)) (pos (((employmentExemptions.find? (fun entry => entry.1 == i)).map Prod.snd).getD 0))
    { wages := remuneration - exempt, inps := insurance, inboundExemptEmployment := exempt, pension := eur a.pension, selfEmp := eur a.selfEmployment,
      rentIrpef := if mode = .irpef then divR .halfUp (rentI * rentIrpefShare) BP else 0,
      rentCed := if mode = .cedolare then rentI else 0,
      pensionContrib := ITTax.PensionCoord.employeeCapacity y c.raw i
        (share n i (eur c.pensionContributions)) pensionCap, charity := share n i (eur c.charitable),
      principalHomeInterest := ITTax.HomeLoan.eligibleInterest c.raw i,
      kidsDependent := c.children.length,
      disabledDependentChild := (y == 2025 || y == 2026) &&
        (TaxKernel.K.«children».arr c.raw).any (fun k => TaxKernel.K.«itDependentDisabilityArticle3».bool k),
      kids2129 := creditChildren.length,
      year := y, postMarchChildSchedule := oecd || em, kidsOld := if y = 2022 then c.children.map (·.age) else [] }
  let ps0 := c.adults.zipIdx.map fun (a, i) => base i a
  -- JRC §2.7.1: «her income cannot exceed 2.840,51 euro (ils_origrepy)»; Table A3.1 includes employment income.
  -- In a wage-only tax unit this is original pay, not TUIR art. 12(2) reddito complessivo.
  let nonnegativeSources := c.interest ≥ 0 && c.dividends ≥ 0 && c.capitalGains ≥ 0 && c.rentalIncome ≥ 0 &&
    c.adults.all (fun adult => adult.selfEmployment ≥ 0 && adult.pension ≥ 0 && adult.wages ≥ 0)
  let wageProfile := em && 2022 ≤ y && y ≤ 2025 && c.interest == 0 && c.dividends == 0 &&
    c.capitalGains == 0 && c.rentalIncome == 0 && c.adults.all fun adult =>
      adult.wages ≥ 0 && adult.pension == 0 && adult.selfEmployment == 0
  let dependencyIncome (p : Person) : Int :=
    let income := (p.irpef).redditoRif
    if em && 2022 ≤ y && y ≤ 2025 && nonnegativeSources then max p.wages income else income
  let ps : List Person := match ps0 with
    | [p] =>
      let oldestEligible : Option Bool := if em && !c.married && 2022 ≤ y && y ≤ 2025 then
        (c.children.map Child.age).max?.map fun age => creditChildren.any fun (child, _) => child.age == age
        else none
      [{ p with kids2129Share := 100, comparisonOldestEligible := oldestEligible }]
    | [p, q] =>
      let pDep := c.married ∧ dependencyIncome p ≤ caricoLimit
      let qDep := c.married ∧ dependencyIncome q ≤ caricoLimit
      -- if both qualify (both near zero), the first claims the second
      let pClaims := qDep
      let qClaims := pDep ∧ !qDep
      let pShare : Int := if !c.married then 100 else if pClaims then 100 else if qClaims then 0 else 50
      -- JRC TU_IT_it uses «HeadDefInc: il_tu», «PartnerCond: (Default) & (IsMarried)»;
      -- tinna_it grants tintclp_s to «(IsHead#1) & (IsLoneParentOfDepChild#1)». Not TUIR art. 12(1)(c).
      let unpartneredMinors := wageProfile && !c.married && !c.children.isEmpty &&
        c.children.all (fun child => child.age < 18)
      let firstChoice := if unpartneredMinors && p.wages ≥ q.wages then some false else none
      let secondChoice := if unpartneredMinors && q.wages > p.wages then some false else none
      let qShare := if c.married then 100 - pShare else 0
      [{ p with spouseDependent := pClaims, kids2129Share := pShare, comparisonOldestEligible := firstChoice },
       { q with spouseDependent := qClaims, kids2129Share := qShare, comparisonOldestEligible := secondChoice }]
    | l => l
  let localScope := ITTax.LocalScope.select y c.raw
  let people := ps.map fun p =>
    let t := p.irpef
    (p, t, (if localScope.regional then t.regionale y oecd else 0),
      (if localScope.municipal then t.comunale y else 0), p.inps)
  let ced := divR .halfUp (rentC * cedolare) BP
  let cap := divR .halfUp (eur (c.interest + c.dividends + max 0 c.capitalGains) * sostitutiva) BP
  -- AUU
  let ages := c.children.map (·.age)
  let allWork := c.adults.all fun a => a.wages + a.selfEmployment > 0
  let magB := ITTax.IseeParents.scaleIncrease c em
  let iseeAdults := people.map fun (p, t, _, _, _) => (t.redditoRif, t.rld, p.pension)
  -- JRC J2.0+ IT_2022–IT_2025 isee_it: «dlg_s+ (0.2*sin05_s) + (0.5*sin08_s) + (0.2*sin07_s)».
  -- DPCM 159/2013 allegato 1(a)–(c) remains the statutory scale. In the JRC unit a working
  -- unpartnered parent meets both IsParentOfDepChild and IsLoneParentOfDepChild; sin07_s tests «sin06_s=2».
  let comparisonIncrease : Option Int :=
    if em && 2022 ≤ y && y ≤ 2025 && (n == 1 || n == 2) &&
        !ages.isEmpty && ages.all (· < 18) &&
        !(TaxKernel.K.«children».arr c.raw).any (fun child => TaxKernel.K.«itDependentDisabilityArticle3».bool child) then
      let unpartnered := n == 1 || !c.married
      let earners := (c.adults.filter fun adult => adult.wages + adult.selfEmployment > 0).length
      let workIndicators := earners * (if unpartnered then 2 else 1)
      some ((if unpartnered then 20 else 0) + (if workIndicators == 2 then 20 else 0))
    else none
  let netPay := ps.map fun person => person.wages - person.inps
  let isr := if wageProfile then some (comparisonWageIsr netPay) else none
  let i := isee iseeAdults c.children.length magB y comparisonIncrease isr
  let bothWork := n = 2 ∧ allWork
  -- EUROMOD Italy 2022-2025, section 2.5.18.2 (February 2026):
  -- "assuming 12 months per year rather than 10" for AUU in 2022.
  -- Statutory mode retains March commencement (D.Lgs. 230/2021, art. 1).
  let theoretical := auuYear ages i bothWork y oecd em
  let rdcShare := if wageProfile && y ≤ 2023 && comparisonIncrease.isSome then
    comparisonMinorRdcShare n ages.length i (netPay.foldl (· + ·) 0) else 0
  let a := pos (theoretical - rdcShare)
  { people, cedolareTax := if mode = .cedolare then ced else 0, capitalTax := cap, auu := a, isee := i,
    rent := mode }

/-- The rent choice: forced by `--rent=...`, else the one that leaves the household more. -/
def computeBest (args : List String) (c : HouseholdLine) (employmentExemptions : List (Nat × Int) := []) : Result :=
  let o := args.contains "--oecd"
  let e := args.contains "--euromod"
  if args.contains "--rent=cedolare" then compute c .cedolare o e employmentExemptions
  else if args.contains "--rent=irpef" then compute c .irpef o e employmentExemptions
  else if c.rentalIncome = 0 then compute c .cedolare o e employmentExemptions
  else
    let a := compute c .cedolare o e employmentExemptions
    let b := compute c .irpef o e employmentExemptions
    let g := eur c.gross
    if b.net g > a.net g then b else a

/-- JRC IT_2022–25 tinna_it: «(tinna_s > 0) & (tinna_s <= amount#1)», «12#y», per individual.
L. 266/2005 art. 1(137) instead refers to «l'importo risultante della dichiarazione ... 12 euro». -/
def comparisonNationalDue (year : Nat) (amount : Int) : Int :=
  if 2022 ≤ year && year ≤ 2025 && 0 < amount && amount ≤ eur 12 then 0 else amount

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard comparisonNationalDue 2025 1200 == 0
#guard comparisonNationalDue 2025 1201 == 1201
#guard comparisonNationalDue 2026 1200 == 1200

/-- Output in cents (`toJsonCents` prints euros with two decimals). -/
def out (args : List String) (c : HouseholdLine) : Out :=
  let r := computeBest args c
  let nationalDue (tax : Irpef) := if args.contains "--euromod" then comparisonNationalDue c.year tax.netta else tax.netta
  let sumOf (f : Irpef → Int) : Int := r.people.foldl (fun a (_, t, _, _, _) => a + f t) 0
  let per := r.people.zipIdx.map fun ((_, t, g, cm, s), i) =>
    (s!"adult{i+1}", Json.mkObj [("redditoComplessivo", Json.num ⟨t.redditoComplessivo, 2⟩),
      ("imponibile", Json.num ⟨t.imponibile, 2⟩), ("impostaLorda", Json.num ⟨t.lorda, 2⟩),
      ("detrazioniArt13", Json.num ⟨t.d13, 2⟩), ("detrazioniArt12", Json.num ⟨t.d12, 2⟩),
      ("ulterioreDetrazione", Json.num ⟨t.ulteriore, 2⟩), ("detrazioneErogazioni", Json.num ⟨t.dCharity, 2⟩),
      ("impostaNetta", Json.num ⟨nationalDue t, 2⟩), ("trattamentoIntegrativo", Json.num ⟨t.ti, 2⟩),
      ("sommaCuneo", Json.num ⟨t.cuneo, 2⟩), ("addizionaleRegionale", Json.num ⟨g, 2⟩),
      ("addizionaleComunale", Json.num ⟨cm, 2⟩), ("inps", Json.num ⟨s, 2⟩)])
  Out.make c "IT" "EUR" r.incomeTax
    (surtaxes := [("cedolareSecca", r.cedolareTax), ("impostaSostitutiva", r.capitalTax)])
    (localIncomeTax := r.local) (employeeSocial := r.social) (benefits := r.auu)
    (detail := [("taxableIncome", Json.num ⟨sumOf (·.imponibile), 2⟩),
      ("impostaLorda", Json.num ⟨sumOf (·.lorda), 2⟩),
      ("trattamentoIntegrativo", Json.num ⟨sumOf (·.ti), 2⟩), ("sommaCuneo", Json.num ⟨sumOf (·.cuneo), 2⟩),
      ("isee", Json.num ⟨r.isee, 2⟩),
      ("rent", Json.str (if r.rent = .cedolare then "cedolare secca" else "IRPEF")),
      ("region", Json.str (ITTax.LocalScope.label c.year c.raw)), ("units", Json.str "money lines in euros with cents")] ++
      (if args.contains "--euromod" then [("impostaNetta", Json.num ⟨sumOf nationalDue, 2⟩)] else []) ++ per)
    (unsupported := ITTax.IseeParents.notes c ++
      (if (c.year == 2025 || c.year == 2026) &&
          (TaxKernel.K.«children».arr c.raw).any (fun k => TaxKernel.K.«itDependentDisabilityArticle3».bool k) then
        ["TUIR12(1)(c),12(2)-(3),16-ter(3)(d): itDependentDisabilityArticle3 states an Article3 L104 legally established disability, Article12(2) dependent-income eligibility and entitlement throughout the represented year. The child belongs to the domestic household profile. The ordinary parent allocation is retained; changing monthly status, separate custody and foreign-family citizenship conditions are not inferred. This fact extends the child credit beyond age29 and sets the expense-ceiling coefficient to1. Disability-related AUU amounts remain uncomputed by this correction."]
       else []) ++ ITTax.LocalScope.notes c.year c.raw ++ ITTax.PensionCoord.notes c.year c.raw ++ ITTax.EmployeeScheme.notes c.year c.raw (args.contains "--oecd" || args.contains "--euromod") ++ ["INPS contributions on self-employment (gestione separata/artigiani) not modelled",
      "regime forfettario not applied by default (see ITTax.Forfettario)",
      "ISEE without assets and on current-year income (OECD convention)",
      "government-bond interest at 12.5% not distinguished",
      "detrazioni for expenses other than gifts (medical, mortgage interest, renovation) not modelled"] ++
      (if c.year < 2025 then [s!"tax year {c.year}: INPS band and massimale derived from the 2025 values by the ISTAT index of DL 384/1992 art. 3-ter (INPS circulars not retrieved); exemption points from L. 234/2021 art. 1 c. 121, L. 197/2022 art. 1 c. 281 (normattiva Akoma Ntoso texts), DL 115/2022 art. 20 and DL 48/2023 art. 39; pay taken as 13 equal instalments",
        "assegno unico transitional maggiorazione (D.Lgs. 230/2021 art. 5, ISEE <= 25.000 with ANF received in 2021) not modelled"] ++
        (if c.year = 2022 then ["2022: ANF and assegno art. 65 L. 448/1998 for January-February 2022 not modelled (tables not retrieved)",
          "2022 Lazio: the 50.000 thresholds for three or more children, disabled children and disabled over-70s (L.R. 7/2022) not modelled"] else [])
       else []) ++
      (if args.contains "--oecd" then ["--oecd: OECD Taxing Wages conventions (2022: 0,8 points all year, assegno unico 12 months, no January-February child detrazioni; 2024-2025: no Lazio reliefs)"] else []) ++
      (if args.contains "--euromod" then ["--euromod (EUROMOD CR Italy 2022-2025): positive ordinary employee pay uses the annualized contribution base (Table 2.17, s. 4.2.2); IVS relief uses yearly averages. The 2022 snapshot uses twelve months of AUU (Table 2.12) and the post-March child credit (s. 2.7). Household detail.impostaNetta is national IRPEF after nonrefundable credits, before separate payroll transfers (s. 2.8.1, 2.8.5); incomeTax retains the contract treatment of transfers."] else []) ++
      (if args.contains "--euromod" && 2022 ≤ c.year && c.year ≤ 2025 then
        ["JRC tinna_it: individual positive pre-transfer national tax up to and including EUR 12 is zero on detail.impostaNetta. This does not change cash incomeTax or calculate a filed return's balance after withholding."] else []) ++
      (if args.contains "--euromod" && 2022 ≤ c.year && c.year ≤ 2023 && !c.children.isEmpty then
        ["JRC bsamm_it/bau_it: the wage-only minor-dependent comparison assumes eligible residence, no disability, zero assets and no rental or mortgage costs. It deducts the simulated child share of RdC from AUU, not from wages. Actual statutory receipt is not inferred."] else []) ++
      (if args.contains "--euromod" && 2022 ≤ c.year && c.year ≤ 2025 && !c.children.isEmpty then
        ["JRC J2.0+ isee_it comparison: the zero-asset minor-dependent profile uses the simulated lone-parent and working-parent scale terms. In the hypothetical Italian input, the represented adults are the children's parents, with partner links only for married couples. Disability classes and other household structures are not reconstructed; this scale is not statutory ISEE."] else []) ++
      (if args.contains "--euromod" && 2022 ≤ c.year && c.year ≤ 2025 && !c.married && !c.children.isEmpty then
        ["JRC CR Italy s. 2.7.6: lone-parent tax unit receives any excess of the potential spouse credit over the oldest child's credit. This comparison classification is not a finding about legal parentage under TUIR art. 12."] else []) ++
      (if args.contains "--euromod" && 2022 ≤ c.year && c.year ≤ 2025 && c.married then
        ["JRC CR Italy s. 2.7.1: the dependent-spouse test uses original pay for a wage-only household. Where all income sources are nonnegative, wages alone place a lower bound on original income. The other elements of a mixed-income total are not reconstructed; the ordinary income test is retained if there are losses."] else []) ++
      (if args.contains "--eurostat" then ["--eurostat (Eurostat earn_net ESMS 3.4, sha256 89ab2734...): no IRPEF, addizionale or INPS parameter changes within 2025, and the assegno unico is the same for every age 6-11, so the flag changes nothing in 2025" ++ (if c.year < 2025 then "; for tax years before 2025 the within-year changes (DL 115/2022 art. 20, DL 48/2023 art. 39, the March 2022 art. 12 change) are not re-timed to 1 January" else "")] else []))

/-- An `Out` whose money fields are cents, as a JSON line in euros with two decimals. -/
def toJsonCents (o : Out) : Json :=
  let j (x : Int) : Json := Json.num ⟨x, 2⟩
  Json.mkObj [("id", Json.str o.id), ("country", Json.str o.country), ("currency", Json.str o.currency),
    ("incomeTax", j o.incomeTax), ("surtaxes", Json.mkObj (o.surtaxes.map fun (k, v) => (k, j v))),
    ("localIncomeTax", j o.localIncomeTax), ("employeeSocial", j o.employeeSocial), ("benefits", j o.benefits),
    ("detail", Json.mkObj o.detail), ("unsupported", Json.arr (o.unsupported.map Json.str).toArray)]

/-- The kernel's `Country` (whole euros, half up), for `tax20`. -/
def toEuro (o : Out) : Out :=
  let e (x : Int) : Int := divR .halfUp x 100
  { o with incomeTax := e o.incomeTax, surtaxes := o.surtaxes.map (fun (k, v) => (k, e v)),
           localIncomeTax := e o.localIncomeTax, employeeSocial := e o.employeeSocial, benefits := e o.benefits }

def country : Country :=
  { code := "IT", name := "Italy (IRPEF + Lazio + Roma Capitale)", currency := "EUR", year := "2025",
    compute := fun c => toEuro (out [] c), computeWith := fun args c => toEuro (out args c) }

end ITTax
