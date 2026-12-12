import IeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# IE 2025: capital acquisitions tax (4300)


## Capital acquisitions tax (4300), pass 3
Source: Revenue, Notes for Guidance, Capital Acquisitions Tax Consolidation Act 2003 "(as amended by subsequent Acts
up to and including the Finance Act 2024)", via the Internet Archive (captures 2025-08-09;
`ie/law/cat_nfg2024_schedules.pdf`, `cat_nfg2024_part09.pdf`, `cat_nfg2024_part01.pdf`); the Act's own text
(irishstatutebook / revisedacts) not read: grade B.
* Schedule 2: "3 group thresholds: Group A €400,000, Group B €40,000, Group C €20,000"; Group A where the donee or
  successor is "the child, or minor child of a deceased child of the disponer" (or a parent inheriting an absolute
  interest); Group B "a lineal ancestor, a lineal descendant (other than a child ...), a brother, a sister, or a
  child of a brother or of a sister"; Group C otherwise; "Benefits taken by a beneficiary since 5 December 1991,
  which have the same group threshold as the current benefit, are aggregated"; "A single 33% rate of tax applies
  for both gifts and inheritances" (Sch. 2 Part 1 paras. 1, 3, 4).
* s. 69: "the first €3,000 of the total taxable value of all taxable gifts taken by a donee from the disponer in any
  relevant period"; s. 70, 71: gifts and inheritances taken by the spouse/civil partner are exempt.

* **4200 not levied (cited, pass 6, grade B)**: PwC Worldwide Tax Summaries, IE, Individual - Other taxes, accessed  (live page; `law/pwc_indother_wb2025.txt`): net wealth tax on individuals: none (PwC WWTS Individual - Other taxes,  (live page))
-/

namespace IeGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- CATCA 2003 Sch. 2 Part 1 para. 1 (Notes for Guidance, FA 2024 edition): group thresholds; para. 4: 33 %. -/
def groupA : TaxClass := { allowance := 400000, sched := Schedule.flat 3300 }

-- provenance: property (well-formedness of the parameter record)
theorem groupA_valid : TaxKernel.Global.TaxClass.wf groupA = true := by decide
def groupB : TaxClass := { allowance := 40000, sched := Schedule.flat 3300 }

-- provenance: property (well-formedness of the parameter record)
theorem groupB_valid : TaxKernel.Global.TaxClass.wf groupB = true := by decide
def groupC : TaxClass := { allowance := 20000, sched := Schedule.flat 3300 }

-- provenance: property (well-formedness of the parameter record)
theorem groupC_valid : TaxKernel.Global.TaxClass.wf groupC = true := by decide
def groupOf : Relation → Nat
  | .child => 0
  | .grandchild | .parent | .sibling | .nieceNephew => 1
  | _ => 2
/-- Aggregation since 5 December 1991 (same donor in the input), the s. 69 small-gift exemption, the spouse exemption (ss. 70, 71). -/
def cat : InheritanceTax :=
  { name := "Capital acquisitions tax", classOf := groupOf, classes := [groupA, groupB, groupC],   exemptRelations := [.spouse], lookbackYears := 34,   exemptValue := fun t => if t.kind == .gift then min (pos t.statutoryValue) 3000 else 0 }

-- provenance: property (well-formedness of the parameter record)
theorem cat_valid : TaxKernel.Global.InheritanceTax.wf cat = true := by decide

/-- CATCA2003 Sch.2 Part1 para.3(a)-(c): tax on aggregate A less tax on B.
Earlier "taxable value" is supplied explicitly, not reduced by this gift's s.69
exemption. This route requires one current unrelated gift and declared earlier
same-year gifts to this donee from identified different donors. Each prior record
supplies actual taxableValue, kind, relation, person and yearsBefore=0. It covers
2025/2026; 2026 requires earlier actual dates in the same threshold period.
Other history retains the existing route; taxable values are never inferred. -/
def declaredPriorGiftAssessment (g : CanonGlobal) (raw : Lean.Json)
    (t : Transfer) (rule : InheritanceTax) : Option (Int × Int) :=
  let ps := (TaxKernel.K.«prior».arr raw).toList
  let donor := TaxKernel.K.«disponerId».str raw
  let day := TaxKernel.K.«date».str raw (TaxKernel.K.«date».str g.raw)
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 ||
      t.kind != .gift || t.relation != .unrelated || ps.isEmpty || donor == "" then none else
  let valid := ps.all fun p =>
    let taxable := TaxKernel.K.«taxableValue».int p (-1)
    let earlierDay := TaxKernel.K.«date».str p
    taxable >= 0 && taxable <= TaxKernel.K.«value».int p &&
      TaxKernel.K.«yearsBefore».int p (-1) == 0 && TaxKernel.K.«kind».str p == "gift" &&
      TaxKernel.K.«relation».str p == "unrelated" && TaxKernel.K.«person».int p (-1) == (t.person : Int) &&
      TaxKernel.K.«disponerId».str p != "" && TaxKernel.K.«disponerId».str p != donor &&
      (g.year == 2025 || (day.length == 10 && earlierDay.length == 10 &&
        day.startsWith "2026-" && earlierDay.startsWith "2026-" && decide (earlierDay < day) &&
        decide ((earlierDay < "2026-10-07") = (day < "2026-10-07"))))
  if !valid then none else
  let prior := isum (ps.map fun p => TaxKernel.K.«taxableValue».int p)
  let cls := rule.classFor t
  let current := pos (t.statutoryValue - rule.exemptValue t)
  let baseA := pos (prior + current - cls.allowance)
  let baseB := pos (prior - cls.allowance)
  some (baseA, pos (cls.tax baseA - cls.tax baseB))

/-- 2025: CATCA 2003 Sch. 2 Part 1 para. 1(a)(ii): a parent taking an inheritance on the child's death,
not a limited interest, has Group A. https://www.irishstatutebook.ie/eli/2003/act/1/schedule/2/enacted/en/html
Revenue CAT group thresholds, Examples 2-3, confirm that absolute and limited interests differ.
The existing transfer represents an absolute acquisition; transfers[].limitedInterest=true states the exception.
Gifts to a parent remain Group B. Other years retain their existing family until separately researched. -/
def catCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    let raw := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
    -- f29 correction (2026-11-26): standing law, not a 2025 rule. CATCA 2003 Sch. 2 Part 1 para. 1, "group threshold",
    -- (a) (ii) (irishstatutebook.ie/eli/2003/act/1/schedule/2/enacted, fetched 2026-11-26): "the successor is on that
    -- day a parent of the disponer and (I) the interest taken is not a limited interest, and (II) the inheritance is
    -- taken on the death of the disponer". The amount (EUR 400,000) is the one this model holds for 2025 and, by its
    -- 2026 plan (FA 2025 does not amend Sch. 2), for 2026.
    let parentA := t.kind == .inheritance && t.relation == .parent && !TaxKernel.K.«limitedInterest».bool raw
    let rule : InheritanceTax := if parentA then { cat with classOf := fun r => if r == .parent then 0 else groupOf r } else cat
    let declared := declaredPriorGiftAssessment g raw t rule
    charge .estate rule.name t.statutoryValue (fun v => if rule.exemptRelations.contains t.relation then 0 else
        (declared.map (·.1)).getD (rule.taxableOf t (rule.priorWithin t + v)))
      (fun _ => (declared.map (·.2)).getD (rule.tax t)) (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}")
      (statute := if parentA then "CATCA 2003 Sch. 2 Part 1 para. 1(a)(ii), paras. 3-4 (parent absolute inheritance Group A EUR 400,000, 33 %); ss. 69-71"
        else "CATCA 2003 Sch. 2 Part 1 paras. 1, 3, 4 (A 400 000, B 40 000, C 20 000; 33 %); ss. 69-71")

/-- CATCA 2003 Sch. 2 Part 1 para. 1, "group threshold" (Revenue.ie CAT group thresholds,
published 7 October 2026, https://www.revenue.ie/en/gains-gifts-and-inheritance/cat-thresholds-rates-and-aggregation-rules/cat-thresholds.aspx):
"On or after 7 October 2026: Group A €420,000, Group B €44,000, Group C €22,000";
"2 October 2024 - 6 October 2026: Group A €400,000, Group B €40,000, Group C €20,000";
para. 4: 33 % rate. -/
def groupA2026 : TaxClass := { allowance := 420000, sched := Schedule.flat 3300 }

-- provenance: property (well-formedness of the parameter record)
theorem groupA2026_valid : TaxKernel.Global.TaxClass.wf groupA2026 = true := by decide
def groupB2026 : TaxClass := { allowance := 44000, sched := Schedule.flat 3300 }

-- provenance: property (well-formedness of the parameter record)
theorem groupB2026_valid : TaxKernel.Global.TaxClass.wf groupB2026 = true := by decide
def groupC2026 : TaxClass := { allowance := 22000, sched := Schedule.flat 3300 }

-- provenance: property (well-formedness of the parameter record)
theorem groupC2026_valid : TaxKernel.Global.TaxClass.wf groupC2026 = true := by decide
/-- CATCA 2003 Sch. 2 Part 1 para. 3(a)(ii) (https://www.irishstatutebook.ie/eli/2003/act/1/schedule/2/enacted/en/html):
aggregate prior same-group benefits taken "on or after 5 December 1991" (for 2026: lookbackYears := 35, covering 1992-2026). -/
def cat2026PreOct : InheritanceTax :=
  { cat with lookbackYears := 35 }

-- provenance: property (well-formedness of the parameter record)
theorem cat2026PreOct_valid : TaxKernel.Global.InheritanceTax.wf cat2026PreOct = true := by decide
def cat2026 : InheritanceTax :=
  { cat with classes := [groupA2026, groupB2026, groupC2026], lookbackYears := 35 }

-- provenance: property (well-formedness of the parameter record)
theorem cat2026_valid : TaxKernel.Global.InheritanceTax.wf cat2026 = true := by decide

def isPreOct72026 (g : CanonGlobal) (raw : Lean.Json) : Bool :=
  let td := TaxKernel.K.«date».str raw
  let d := if td != "" then td else TaxKernel.K.«date».str g.raw
  d.length ≥ 10 && decide ("2026-01-01" ≤ d) && decide (d < "2026-10-07")

def catCharges2026 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    let raw := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
    let preOct := isPreOct72026 g raw
    let base := if preOct then cat2026PreOct else cat2026
    -- CATCA 2003 Sch. 2 Part 1 para. 1(a)(ii): parent absolute inheritance on child's death takes Group A.
    let parentA := t.kind == .inheritance && t.relation == .parent && !TaxKernel.K.«limitedInterest».bool raw
    let rule : InheritanceTax := if parentA then { base with classOf := fun r => if r == .parent then 0 else groupOf r } else base
    let declared := declaredPriorGiftAssessment g raw t rule
    charge .estate rule.name t.statutoryValue (fun v => if rule.exemptRelations.contains t.relation then 0 else
        (declared.map (·.1)).getD (rule.taxableOf t (rule.priorWithin t + v)))
      (fun _ => (declared.map (·.2)).getD (rule.tax t)) (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}")
      (statute := if preOct then
          (if parentA then "CATCA 2003 Sch. 2 Part 1 para. 1(a)(ii), paras. 3-4 (2 Oct 2024 - 6 Oct 2026: parent absolute inheritance Group A EUR 400,000, 33 %); ss. 69-71"
           else "CATCA 2003 Sch. 2 Part 1 paras. 1, 3, 4 (2 Oct 2024 - 6 Oct 2026: A 400 000, B 40 000, C 20 000; 33 %); ss. 69-71")
        else
          (if parentA then "CATCA 2003 Sch. 2 Part 1 para. 1(a)(ii), paras. 3-4 (on/after 7 Oct 2026, Revenue.ie cat-thresholds.aspx 7 Oct 2026: parent absolute inheritance Group A EUR 420,000, 33 %); ss. 69-71"
           else "CATCA 2003 Sch. 2 Part 1 paras. 1, 3, 4 (on/after 7 Oct 2026, Revenue.ie cat-thresholds.aspx 7 Oct 2026: A 420 000, B 44 000, C 22 000; 33 %); ss. 69-71"))

/-- CATCA2003 Sch.2 Part1 paras.3(a)-(c),5: aggregate earlier same-group
benefits per donee, then apportion same-day tax by taxable value. CATCA69 grants
"the first EUR3,000" per disponer per calendar year (Revenue,12June2025).
This route covers current-year records declaring no earlier external history.
Absent disponerId declares distinct donors; one shared ID shares the annual exemption.
Undated records use the existing annual-key threshold, after dated records; precise
liability when thresholds change requires actual dates. -/
def aggregateCurrentYear (g : CanonGlobal) (cs : List Charge) : List Charge :=
  let raws := TaxKernel.K.«transfers».arr g.raw
  let rawAt (i : Nat) := raws.getD i Lean.Json.null
  let actualDay (i : Nat) := TaxKernel.K.«date».str (rawAt i) (TaxKernel.K.«date».str g.raw)
  let inYear (i : Nat) := (actualDay i).length < 10 || (actualDay i).startsWith s!"{g.year}-"
  let day (i : Nat) := if (actualDay i).length >= 10 then actualDay i else "9999-12-31"
  let earlier (k j : Nat) := decide (day k < day j) || (day k == day j && k < j)
  let group (t : Transfer) (i : Nat) :=
    if t.kind == .inheritance && t.relation == .parent && !TaxKernel.K.«limitedInterest».bool (rawAt i)
    then 0 else groupOf t.relation
  cs.zipIdx.map fun (c, i) =>
    match g.transfers[i]? with
    | none => c
    | some t =>
      if !inYear i || cat.exemptRelations.contains t.relation then c else
      let members := g.transfers.zipIdx.filter fun (u, j) =>
        inYear j && u.person == t.person && group u j == group t i &&
        !cat.exemptRelations.contains u.relation
      if members.length < 2 || !(members.all (fun (u, _) => u.prior.isEmpty)) then c else
      let netOf (p : Transfer × Nat) : Int :=
        let (u, j) := p
        let value := pos u.statutoryValue
        if u.kind != .gift then value else
        let donor := TaxKernel.K.«disponerId».str (rawAt j)
        let used := if donor == "" then 0 else isum ((members.filter (fun (v, k) =>
          earlier k j && v.kind == .gift && TaxKernel.K.«disponerId».str (rawAt k) == donor)).map
          (fun (v, _) => pos v.statutoryValue))
        pos (value - pos (3000 - used))
      let today := members.filter (fun (_, j) => day j == day i)
      let priorValue := isum ((members.filter (fun (_, j) => decide (day j < day i))).map netOf)
      let totalValue := isum (today.map netOf)
      let base := if g.year >= 2026 then
        (if isPreOct72026 g (rawAt i) then cat2026PreOct else cat2026) else cat
      let cls := (base.classes[group t i]?).getD default
      -- Para.3: tax aggregate A less tax aggregate B, both at the current threshold.
      -- The current small-gift exemption is not deducted from earlier taxable values.
      let totalTax := pos (cls.tax (pos (priorValue + totalValue - cls.allowance)) -
        cls.tax (pos (priorValue - cls.allowance)))
      let before := isum ((today.filter (fun (_, j) => j < i)).map netOf)
      let value := netOf (t, i)
      -- Para.5, with cumulative allocation preserving each day's whole-euro total.
      let due := if totalValue <= 0 then 0 else
        totalTax * (before + value) / totalValue - totalTax * before / totalValue
      charge .estate c.tax t.statutoryValue (fun _ => value) (fun _ => due)
        (event := c.event)
        (statute := c.statute ++ "; Sch.2 Part1 paras.3,5: current-year same-group benefits aggregated per donee; s.69 annual exemption per disponer")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 capital acquisitions tax", covers := [.estate],
     run := fun args g prev =>
       aggregateCurrentYear g (catCharges g) }]

set_option linter.unusedVariables false in
def families2026 : List Family :=
  [{ name := "4300 capital acquisitions tax", covers := [.estate],
     run := fun args g prev =>
       aggregateCurrentYear g (catCharges2026 g) }]

def absent : List Absent :=
  [{ oecd := .wealth, why := "net wealth tax on individuals: none" }]

def notes : List String := ["IE 4300: CAT from Revenue Notes for Guidance (FA 2024 edition, an archived copy 2025-08-09): A 400 000, B 40 000, C 20 000, 33 %"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.transfers.isEmpty then ["4300 CAT: current-year same-group records with no earlier external history aggregate per person. Shared disponerId shares the EUR3000 annual donor exemption; absent IDs declare distinct donors. Dated records use their own threshold and prior current-year benefits; undated records use the existing annual-key threshold after dated records. Nonempty external prior histories retain the older separate-record route; full historical aggregation remains unsupported.", (if (TaxKernel.K.«transfers».arr g.raw).toList.any (fun j => TaxKernel.K.«qualifyingHomeValue».int j > 0) then
    "4300 CAT: the external prior-record route covers benefits from the same disponer only (the Act aggregates all benefits within the group since 5.12.1991); parent inheritance treated as absolute and taken on the child's death (Group A) unless limitedInterest=true; reliefs (agricultural, business; dwelling-house s. 86 requires qualifyingHomeValue), charities (s. 76), s.69 annual donor aggregation outside the new current-year route is not represented"
    else "4300 CAT: the external prior-record route covers benefits from the same disponer only (the Act aggregates all benefits within the group since 5.12.1991); parent inheritance treated as absolute and taken on the child's death (Group A) unless limitedInterest=true; reliefs (agricultural, business, dwelling-house s. 86), charities (s. 76), s.69 annual donor aggregation outside the new current-year route is not represented") ] else [])

-- child inherits 500 000: (500 000 - 400 000) x 33 % = 33 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cat.tax { kind := .inheritance, value := 500000, relation := .child } == 33000
#guard cat.tax { kind := .inheritance, value := 400000, relation := .child } == 0
-- nephew inherits 100 000: (100 000 - 40 000) x 33 % = 19 800
#guard cat.tax { kind := .inheritance, value := 100000, relation := .nieceNephew } == 19800
-- unrelated gift 50 000: (50 000 - 3 000 - 20 000) x 33 % = 8 910
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cat.tax { kind := .gift, value := 50000, relation := .unrelated } == 8910
#guard cat.tax { kind := .gift, value := 3000, relation := .unrelated } == 0
#guard cat.tax { kind := .inheritance, value := 5000000, relation := .spouse } == 0
-- a prior 30 000 benefit inside the look-back: tax on 130 000 less tax on 30 000 (nephew): 29 700 - 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cat.tax { kind := .inheritance, value := 100000, relation := .nieceNephew, prior := [(30000, 5)] } == 29700
-- 2026 (on/after 7 Oct 2026, Revenue.ie cat-thresholds.aspx Examples 1 & 5): A 420 000, B 44 000, C 22 000
#guard cat2026.tax { kind := .inheritance, value := 450000, relation := .child } == 9900
#guard cat2026.tax { kind := .gift, value := 8000, relation := .grandchild, prior := [(34000, 3)] } == 0
#guard cat2026.tax { kind := .inheritance, value := 30000, relation := .unrelated } == 2640
-- CATCA 2003 Sch. 2 Part 1 para. 3(a)(ii): 2026 lookback since 5 Dec 1991 is 35 years (y = 34 included, y = 35 excluded)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cat2026.tax { kind := .inheritance, value := 400000, relation := .child, prior := [(50000, 34)] } == 9900
#guard cat2026.tax { kind := .inheritance, value := 400000, relation := .child, prior := [(50000, 35)] } == 0
#guard cat2026PreOct.tax { kind := .inheritance, value := 400000, relation := .child, prior := [(50000, 34)] } == 16500

end IeGlobal.Wealth
