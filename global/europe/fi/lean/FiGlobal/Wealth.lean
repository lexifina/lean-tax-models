import FiGlobal.Pit
import TaxKernel.Global2.Basket
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# FI 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (Perintö- ja lahjaverolaki 378/1940): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4200 not levied (cited, pass 6, grade B)**: PwC Worldwide Tax Summaries, Finland, Individual - Other taxes, accessed 2025-06-13 (an archived copy; `law/pwc_indother_wb2025.txt`): net wealth tax: none (PwC WWTS Individual - Other taxes, 2025-06-13 (an archived copy))


## 4300 Perintövero (veroluokat I ja II) (pass 6)
Source: PwC Worldwide Tax Summaries, Finland, Individual - Other taxes, accessed 2025-06-13 (an archived copy; `law/pwc_indother_wb2025.txt`).
* inheritance tax class I (spouse, parents, lineal descendants, spouse's descendants): EUR 20 000-40 000: 100 + 7 %; 40 000-60 000: 1 500 + 10 %; 60 000-200 000: 3 500 + 13 %; 200 000-1 000 000: 21 700 + 16 %; above: 149 700 + 19 %
* the EUR 100 at 20 000 is written as a 1-euro band at 1 000 000 bp (19 999 to 20 000), so a value of exactly 20 000 bears 100 instead of 0


## 4300 Lahjavero (veroluokat I ja II) (pass 6)
Source: PwC Worldwide Tax Summaries, Finland, Individual - Other taxes, accessed 2025-06-13 (an archived copy; `law/pwc_indother_wb2025.txt`).
* gift tax class I: EUR 5 000-25 000: 100 + 8 %; to 55 000: 10 %; to 200 000: 12 %; to 1 000 000: 15 %; above: 17 %; same-donor gifts aggregated over 3 years
-/

/- Perintö- ja lahjaverolaki 31 § (4): taxable inheritance share is
rounded down to whole hundreds of euros after deductions; this schedule applies to inheritances. Official2025 text:
https://www.finlex.fi/fi/lainsaadanto/1940/378 (held2025-08-04 capture, read2026-11-26). -/

namespace FiGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- Perintö- ja lahjaverolaki 11–14 § (2025, veroluokat I ja II) -/
/- PerVL 11 § and 21 §: class I is spouse and direct line; other recipients are class II.
Official text: https://www.finlex.fi/fi/lainsaadanto/1940/378 (read 2026-11-26).
The 2025 scales are the pre-1 January 2026 tables in PerVL 14 § and 19 a §. -/
def successionClass : Relation → Nat
  | .spouse | .child | .grandchild | .parent => 0
  | _ => 1

/-- PerVL 12 §: spouse deduction. A minor descendant's nearest-heir status needs
additional facts, so the EUR 60 000 minor deduction remains explicitly unsupported. -/
def spouseDeduction (t : Transfer) : Int :=
  if t.kind == .inheritance && t.relation == .spouse then 90000 else 0

/-- Perintö- ja lahjaverolaki 14 § / 19 § (2025), veroluokka I: no tax below 20,000 EUR; the tax at 20,000 EUR is a fixed 100 EUR. A kernel
`Schedule` has rates of at most 100 % (`Schedule.wf`), so the 100 EUR is charged at 100 % on the 100 EUR below
20,000; the taxable value is always a whole hundred (PerVL 31 § 4 mom: "vahvistetaan täysin sadoin euroin",
`baseRound := Rule.downTo 100`), and at every whole hundred this is the former one-unit band at 1 000 000 bp
(`p6perintI_hundreds`). Re-encoded by reviewer MQ, 2026-12-11 (audit D2, L054/L066). -/
def p6perintI : Schedule := Schedule.ofList [(0, 0), (19900, 10000), (20000, 700), (40000, 1000), (60000, 1300), (200000, 1600), (1000000, 1900)]

/-- Perintö- ja lahjaverolaki 14 § / 19 § (2025), veroluokka II: no tax below 20,000 EUR; the tax at 20,000 EUR is a fixed 100 EUR. A kernel
`Schedule` has rates of at most 100 % (`Schedule.wf`), so the 100 EUR is charged at 100 % on the 100 EUR below
20,000; the taxable value is always a whole hundred (PerVL 31 § 4 mom: "vahvistetaan täysin sadoin euroin",
`baseRound := Rule.downTo 100`), and at every whole hundred this is the former one-unit band at 1 000 000 bp
(`p6perintII_hundreds`). Re-encoded by reviewer MQ, 2026-12-11 (audit D2, L054/L066). -/
def p6perintII : Schedule := Schedule.ofList [(0, 0), (19900, 10000), (20000, 1900), (40000, 2500), (60000, 2900), (200000, 3100), (1000000, 3300)]

/-- Perintö- ja lahjaverolaki 14 § / 19 § (2025), veroluokka I: no tax below 5,000 EUR; the tax at 5,000 EUR is a fixed 100 EUR. A kernel
`Schedule` has rates of at most 100 % (`Schedule.wf`), so the 100 EUR is charged at 100 % on the 100 EUR below
5,000; the taxable value is always a whole hundred (PerVL 31 § 4 mom: "vahvistetaan täysin sadoin euroin",
`baseRound := Rule.downTo 100`), and at every whole hundred this is the former one-unit band at 1 000 000 bp
(`p6lahjaI_hundreds`). Re-encoded by reviewer MQ, 2026-12-11 (audit D2, L054/L066). -/
def p6lahjaI : Schedule := Schedule.ofList [(0, 0), (4900, 10000), (5000, 800), (25000, 1000), (55000, 1200), (200000, 1500), (1000000, 1700)]

/-- Perintö- ja lahjaverolaki 14 § / 19 § (2025), veroluokka II: no tax below 5,000 EUR; the tax at 5,000 EUR is a fixed 100 EUR. A kernel
`Schedule` has rates of at most 100 % (`Schedule.wf`), so the 100 EUR is charged at 100 % on the 100 EUR below
5,000; the taxable value is always a whole hundred (PerVL 31 § 4 mom: "vahvistetaan täysin sadoin euroin",
`baseRound := Rule.downTo 100`), and at every whole hundred this is the former one-unit band at 1 000 000 bp
(`p6lahjaII_hundreds`). Re-encoded by reviewer MQ, 2026-12-11 (audit D2, L054/L066). -/
def p6lahjaII : Schedule := Schedule.ofList [(0, 0), (4900, 10000), (5000, 1900), (25000, 2500), (55000, 2900), (200000, 3100), (1000000, 3300)]

def p6perintClass : Relation → Nat := successionClass
def p6perint : InheritanceTax :=
  { name := "Perintövero (veroluokat I ja II)", classOf := p6perintClass,   classes := [{ allowance := 0, baseRound := Rule.downTo 100, sched := p6perintI },
    { allowance := 0, baseRound := Rule.downTo 100, sched := p6perintII }],   exemptRelations := [], lookbackYears := 0,   exemptValue := fun t => if t.kind == .gift then pos t.statutoryValue else spouseDeduction t }

/-- Perintö- ja lahjaverolaki 19 a §, 21 § (2025, veroluokat I ja II) -/
def p6lahjaClass : Relation → Nat := successionClass
/- PerVL31(4), national Finland,2025 and2026: "Verotettavan perintöosuuden tai lahjan arvo vahvistetaan täysin sadoin euroin siten, että ylimenevät eurot jätetään ottamatta huomioon." Taxable value must be floored to EUR100 after deductions regardless of valuation flags. This change implements ordinary classII; the ordinary classI branch outside the declarednetprofile remains incomplete pending independent referee correction (REFEREE_NOTES.md). Official https://www.finlex.fi/fi/lainsaadanto/1940/378; held2025-08-04 SHA256c5d628ef841912bcf0e71d894be00406d95f2ffe6bbd92f176d39a6601f2c16a; fetched2026-11-28 current SHA2561f9b61ad659baa3ff9bc70b4d64b4dc68a8aa0103b119cab83a7950ba39d7bed. No tariff rate changes. -/
def p6lahja : InheritanceTax :=
  { name := "Lahjavero (veroluokat I ja II)", classOf := p6lahjaClass,   classes := [{ allowance := 0, baseRound := Rule.downTo 100, sched := p6lahjaI },
    { allowance := 0, baseRound := Rule.downTo 100, sched := p6lahjaII }],   exemptRelations := [], lookbackYears := 3,   exemptValue := fun t => if t.kind == .gift then 0 else pos t.statutoryValue }

/- The declared net movable-acquisition flags describe valuation facts.
PerVL31(4) whole-hundred assessment now applies to ordinary classII,
including records outside this narrower declared valuation profile. -/
def netGiftFacts25 (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  g.year == 2025 && g.transfers.length == 1 && t.kind == .gift
    && decide (t.recipientAge >= 18) && t.prior.isEmpty
    && t.homeValue == 0 && t.businessValue == 0
    && TaxKernel.K.«fullOwnership».bool j && TaxKernel.K.«declaredValueIsNet».bool j
    && TaxKernel.K.«assetCountry».str j == "FI"
    && ((TaxKernel.K.«assetKind».str j == "movable") || (TaxKernel.K.«assetKind».str j == "deposits"))
    && (TaxKernel.K.«date».str j).startsWith "2025-"

def netGiftTax25 : InheritanceTax :=
  { p6lahja with classes := p6lahja.classes.map fun c => { c with baseRound := Rule.downTo 100 } }

/-! ### The re-encoded tables (a reviewer, 2026-12-11): same tax at every whole hundred, now well formed -/

-- provenance: property (the re-encoding charges, at every whole-hundred taxable value, exactly the former encoding's tax)
theorem p6perintI_hundreds (k : Int) : p6perintI.ticks (100 * k) = (Schedule.ofList [(0, 0), (19999, 1000000), (20000, 700), (40000, 1000), (60000, 1300), (200000, 1600), (1000000, 1900)]).ticks (100 * k) := by
  simp only [p6perintI, Schedule.ticks, Schedule.ofList, List.map, TaxKernel.bandsTicks, TaxKernel.pos]
  omega

-- provenance: property (the re-encoding charges, at every whole-hundred taxable value, exactly the former encoding's tax)
theorem p6perintII_hundreds (k : Int) : p6perintII.ticks (100 * k) = (Schedule.ofList [(0, 0), (19999, 1000000), (20000, 1900), (40000, 2500), (60000, 2900), (200000, 3100), (1000000, 3300)]).ticks (100 * k) := by
  simp only [p6perintII, Schedule.ticks, Schedule.ofList, List.map, TaxKernel.bandsTicks, TaxKernel.pos]
  omega

-- provenance: property (the re-encoding charges, at every whole-hundred taxable value, exactly the former encoding's tax)
theorem p6lahjaI_hundreds (k : Int) : p6lahjaI.ticks (100 * k) = (Schedule.ofList [(0, 0), (4999, 1000000), (5000, 800), (25000, 1000), (55000, 1200), (200000, 1500), (1000000, 1700)]).ticks (100 * k) := by
  simp only [p6lahjaI, Schedule.ticks, Schedule.ofList, List.map, TaxKernel.bandsTicks, TaxKernel.pos]
  omega

-- provenance: property (the re-encoding charges, at every whole-hundred taxable value, exactly the former encoding's tax)
theorem p6lahjaII_hundreds (k : Int) : p6lahjaII.ticks (100 * k) = (Schedule.ofList [(0, 0), (4999, 1000000), (5000, 1900), (25000, 2500), (55000, 2900), (200000, 3100), (1000000, 3300)]).ticks (100 * k) := by
  simp only [p6lahjaII, Schedule.ticks, Schedule.ofList, List.map, TaxKernel.bandsTicks, TaxKernel.pos]
  omega

-- provenance: property (every class rounds the taxable value down to a whole hundred, so `*_hundreds` covers every value charged)
theorem p6perint_base_hundreds : p6perint.classes.all (fun c => c.baseRound == Rule.downTo 100) = true := by decide
-- provenance: property (well-formedness of the parameter record)
theorem p6perint_valid : TaxKernel.Global.InheritanceTax.wf p6perint = true := by decide

-- provenance: property (every class rounds the taxable value down to a whole hundred, so `*_hundreds` covers every value charged)
theorem p6lahja_base_hundreds : p6lahja.classes.all (fun c => c.baseRound == Rule.downTo 100) = true := by decide
-- provenance: property (well-formedness of the parameter record)
theorem p6lahja_valid : TaxKernel.Global.InheritanceTax.wf p6lahja = true := by decide

-- provenance: property (every class rounds the taxable value down to a whole hundred, so `*_hundreds` covers every value charged)
theorem netGiftTax25_base_hundreds : netGiftTax25.classes.all (fun c => c.baseRound == Rule.downTo 100) = true := by decide
-- provenance: property (well-formedness of the parameter record)
theorem netGiftTax25_valid : TaxKernel.Global.InheritanceTax.wf netGiftTax25 = true := by decide


/-- National Finland, Perintö- ja lahjaverolaki 378/1940 section20(2)-(3):
"Jos lahjansaaja on kolmen vuoden kuluessa ... saanut samalta antajalta ...
lahjoja, on nekin veroa määrättäessä otettava lukuun"; "Eri antajilta saadut
lahjat on erikseen verotettava". Official2025-08-04 held copy SHA256
c5d628ef841912bcf0e71d894be00406d95f2ffe6bbd92f176d39a6601f2c16a;
current official https://www.finlex.fi/fi/lainsaadanto/1940/378, fetched
2026-11-28, SHA2561f9b61ad659baa3ff9bc70b4d64b4dc68a8aa0103b119cab83a7950ba39d7bed.
The operative20 wording is unchanged in the2025/2026 review. This annual
profile includes each represented current-year ordinary adult gift once,
by explicit donorId/person and valid receipt date, with compatible class
and no prior/home/business portions. An annual total includes earlier
receipts represented in that same total; prior-year actual paid-tax credits
are not reconstructed. Other history/valuation profiles remain incomplete. -/
def giftReceiptEligible (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company && t.kind == .gift
    && decide (0 < t.statutoryValue) && decide (18 <= t.recipientAge)
    && (match g.household.adults[t.person]? with
        | some a => decide (18 <= a.age)
        | none => false)
    && t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0
    && !(TaxKernel.K.«donorId».str j).isEmpty
    && (TaxKernel.K.«date».str j).startsWith s!"{g.year}-"
    && (dayOfYear? g.year (TaxKernel.K.«date».str j)).isSome

def giftSameDonorRecipient (t u : Transfer) (j k : Lean.Json) : Bool :=
  t.person == u.person && TaxKernel.K.«donorId».str j == TaxKernel.K.«donorId».str k

def giftGroupEligible (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  giftReceiptEligible g t j && g.transfers.zipIdx.all (fun (u, k) =>
    let uj := js.getD k Lean.Json.null
    !(u.kind == .gift && giftSameDonorRecipient t u j uj) ||
      (giftReceiptEligible g u uj && t.relation == u.relation))

def giftReceiptsCurrentYear (g : CanonGlobal) : List (Transfer × Nat) :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  g.transfers.zipIdx.filterMap fun (t, i) =>
    let j := js.getD i Lean.Json.null
    if !(giftGroupEligible g t j) then some (t, i) else
    let group := g.transfers.zipIdx.filter fun (u, k) =>
      u.kind == .gift && giftSameDonorRecipient t u j (js.getD k Lean.Json.null)
    if group.length <= 1 then some (t, i) else
    if group.any (fun (_, k) => decide (k < i)) then none else
    let total := isum (group.map fun (u, _) => u.statutoryValue)
    some ({ t with value := total, assessed := total }, i)

def giftAggregationNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) ||
      (g.transfers.filter fun t => t.kind == .gift).length <= 1 then [] else
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  if g.transfers.zipIdx.any (fun (t, i) => t.kind == .gift &&
      !(giftGroupEligible g t (js.getD i Lean.Json.null))) then
    ["PerVL20: the donor's cumulative liability is uncomputed for gift records without donorId, recipient, valid current-year dates and compatible history/valuation facts. Individual record amounts remain partial calculations; prior-year paid-tax credits need actual history."]
  else []

/-- National Finland, PerVL378/1940 section18(1), version8.12.1995/1392:
"Lahjaveroa on suoritettava, kun omaisuus lahjana siirtyy toiselle".
Gift kind is modelled; domestic residence/situs and diplomatic exemptions
remain outside this existing ordinary gift profile. Section16(2):
"Perintöverosta vähennetään ... se lahjavero, joka aikaisemmin on suoritettu";
that inheritance aggregation/paid-credit calculation remains unsupported.
Gift-kind condition unchanged in2025/2026. Official
https://www.finlex.fi/fi/lainsaadanto/1940/378; held2025-08-04 SHA256
c5d628ef841912bcf0e71d894be00406d95f2ffe6bbd92f176d39a6601f2c16a;
fetched2026-11-28 current SHA256
1f9b61ad659baa3ff9bc70b4d64b4dc68a8aa0103b119cab83a7950ba39d7bed. -/
def giftCharges25 (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  (giftReceiptsCurrentYear g).map fun (t, i) =>
    let netFacts := netGiftFacts25 g t (js.getD i Lean.Json.null)
    let it := if netFacts then netGiftTax25 else p6lahja
    charge .estate it.name t.statutoryValue
      -- PerVL18(1): gift tax requires a gift transfer; prior gifts do not make an inheritance a gift.
      (fun v => if t.kind != .gift || it.exemptRelations.contains t.relation then 0 else it.taxableOf t (it.priorWithin t + v))
      (fun _ => if t.kind == .gift then it.tax t else 0)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}")
      (statute := if netFacts then "Perintö- ja lahjaverolaki 19 a §, 21 §, 31 § (4) (2025 net acquisition)"
        else "Perintö- ja lahjaverolaki 19 a §, 21 §, 31 § (4) (2025, veroluokat I ja II)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Perintövero (veroluokat I ja II)", covers := [.estate],
     run := fun args g prev =>
       p6perint.charges g.transfers "Perintö- ja lahjaverolaki 11–14 § (2025, veroluokat I ja II)" },
   { name := "4300 Lahjavero (veroluokat I ja II)", covers := [.estate],
     run := fun args g prev =>
       giftCharges25 g }]

def absent : List Absent :=
  [{ oecd := .wealth, why := "net wealth tax: none" }]

def notes : List String := ["FI 4300 Perintövero (veroluokat I ja II): PwC WWTS Individual - Other taxes, 2025-06-13 (an archived copy) (grade B)", "FI 4300 Lahjavero (veroluokat I ja II): PwC WWTS Individual - Other taxes, 2025-06-13 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.transfers.any (fun t => t.kind == .inheritance && (t.relation == .child || t.relation == .grandchild) && decide (t.recipientAge < 18))
    then ["4300 PerVL 12 § minor descendant deduction: nearest-heir status not supplied"] else [])
  ++ (if g.transfers.any (fun t => t.kind == .inheritance && !t.prior.isEmpty)
    then ["4300 PerVL 16 § earlier gifts added to inheritance: inheritance advances and prior paid tax not supplied"] else [])
  ++ (if g.transfers.any (fun t => t.businessValue > 0)
    then ["4300 PerVL 55–57 § business/farm relief: qualifying continuation and claim facts not supplied"] else [])

  ++ giftAggregationNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6perint.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6perint.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 135300
#guard p6perint.tax { kind := .inheritance, value := 100000, relation := .child } == 8700
#guard p6perint.tax { kind := .inheritance, value := 1000000, relation := .child } == 149700
#guard p6perint.tax { kind := .inheritance, value := 100000, relation := .sibling } == 20500
#guard p6perint.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 297500
#guard p6perint.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 20500
#guard p6perint.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 297500
#guard p6perint.tax { kind := .gift, value := 1000000, relation := .unrelated } == 0
#guard p6lahja.tax { kind := .gift, value := 100000, relation := .spouse } == 10100
#guard p6lahja.tax { kind := .gift, value := 1000000, relation := .spouse } == 142100
#guard p6lahja.tax { kind := .gift, value := 100000, relation := .child } == 10100
#guard p6lahja.tax { kind := .gift, value := 1000000, relation := .child } == 142100
#guard p6lahja.tax { kind := .gift, value := 100000, relation := .sibling } == 24450
#guard p6lahja.tax { kind := .gift, value := 1000000, relation := .sibling } == 301450
#guard p6lahja.tax { kind := .gift, value := 100000, relation := .unrelated } == 24450
#guard p6lahja.tax { kind := .gift, value := 1000000, relation := .unrelated } == 301450
#guard p6lahja.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 0

end FiGlobal.Wealth
