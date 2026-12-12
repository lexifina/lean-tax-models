import BeGlobal.Pit
import BeGlobal.Y2026.Pit.Basic
import BeGlobal.Y2026.FinancialGains
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/be/lean/BeGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Belgium income year 2026 (AI 2027): the PIT line (the 1.x model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`;
2026 patched there by build/b2/be_patch26.py)

`origLine` is the 1.x line (`BETax.country`); `copyLine` the copy with the year the line gives (for every year but 2026
byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (income year 2026 whatever the line says). -/

namespace BeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BETax.country.computeWith args c).toJson

/-- Income year 2026 / assessment year 2027, CIR92 art289ter/1, L15July2026
arts96(2),(4),97(1): «33,14 % du montant du volet A», «63 % du montant du volet B»;
«ne peut excéder ... 970 euros (montant de base)».
SPF published indexation AI2027, 3August2026, art289ter/1 al3:
«Montant maximum du crédit d'impôt: 970 | 2.000».
Official source URLs, versions, hashes and condition ledger: owners/BE/SOURCES.md.
Applies per eligible resident adult to the personal contribution reduction actually
credited by the wage calculation, using the published dated2026 ONSS tables
for the ordinary employee equal-month profile. Actual monthly service remains an input limitation. -/
def fiscalCredit26 (a b : Int) : Int :=
  min 200000 (BETax26.hu (33140 * a) 100000 + BETax26.hu (63000 * b) 100000)

/-- Country-local post-processing; the generated 2026 PIT copy is retained. -/
def fixFiscalWorkBonus26 (args : List String) (c : Canon) (o : Out) : Out :=
  if c.year != 2026 then o else
  let op := BETax26.parseOpts args
  let P0 := BETax26.yearP c.year
  let P0' := if op.euromod then P0.atJune else P0
  let P1 := if op.eurostat then P0'.startOfYear else P0'
  let P := if op.janTable then P1.janOnly else P1
  let credit := sumInts (c.adults.map fun a =>
    let (_, ba, bb) := BETax26.onssYear (BETax26.cents a.wages) P
    fiscalCredit26 ba bb)
  match o.detail.lookup "fiscalWorkBonusCents", o.detail.lookup "federalCents" with
  | some (Json.num old), some (Json.num fed) =>
    let federal := fed.mantissa + old.mantissa - credit
    { o with
      incomeTax := BETax26.euros federal,
      detail := (o.detail.map fun (k, v) =>
        if k == "fiscalWorkBonusCents" then Out.d k credit
        else if k == "federalCents" then Out.d k federal else (k, v)),
      unsupported := (o.unsupported.map fun s =>
        s.replace "fiscal work bonus (loi du 15.7.2026: rate 63 % and cap 970 not modelled), " "") ++
        ["Income2026 fiscal work bonus: CIR92 art289ter/1,33.14% A/63% B,AI2027 indexed cap EUR2000 per taxpayer (official SPF3August2026,document042cb526,version2026-08-03,SHA68e221); social work bonus uses published2026 ONSS tables; ordinary employee100% scope and twelve equal months/full service; actual remuneration/service fractions, other reductions and holiday carryover unrepresented; September standing table used pending a later publication"] }
  | _, _ => o

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fiscalCredit26 0 0 == 0
#guard fiscalCredit26 100000 100000 == 96140
#guard fiscalCredit26 0 400000 == 200000
#guard fiscalCredit26 700000 0 == 200000

/-- Income2026 uses its separate generated parameter record. The same
CIR92art133 household-person restriction applies; the generated source is retained. -/
def fixParentAdditional26 (args : List String) (c : Canon) (o : Out) : Out :=
  if c.year != 2026 || !BeGlobal.parentAdditionalExcluded c ||
      (c.bool? "nonResident").getD false then o else
  let op := BETax26.parseOpts args
  let P0 := BETax26.yearP c.year
  let P0' := if op.euromod then P0.atJune else P0
  let P1 := if op.eurostat then P0'.startOfYear else P0'
  let P := if op.janTable then P1.janOnly else P1
  let restricted := { P with spExtraFull := 0 }
  let profs := c.adults.map fun a =>
    let w := BETax26.cents a.wages
    let (onss, ba, bb) := BETax26.onssYear w P
    BETax26.afterForfait (w - onss + ba + bb) P +
      BETax26.afterForfait (BETax26.cents a.selfEmployment) P + BETax26.cents a.pension
  let position := match profs with
    | [p] => BETax26.single p p c.nChildren (c.childrenUnder 3) true restricted
    | [p1, p2] =>
      let first := BETax26.combine
        (BETax26.single p1 p1 c.nChildren (c.childrenUnder 3) true restricted)
        (BETax26.single p2 p2 c.nChildren (c.childrenUnder 3) false restricted) [p1, p2] 0
      let second := BETax26.combine
        (BETax26.single p1 p1 c.nChildren (c.childrenUnder 3) false restricted)
        (BETax26.single p2 p2 c.nChildren (c.childrenUnder 3) true restricted) [p1, p2] 1
      if second.impotEtat - second.childCredit < first.impotEtat - first.childCredit then second else first
    | _ => BETax26.single 0 0 0 0 false restricted
  BeGlobal.updateParentTax o position.basic position.exemptTax position.impotEtat position.childCredit position.childrenTo

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (fixOrdinaryFinancialGain26 c (fixParentAdditional26 args c (fixFiscalWorkBonus26 args c (BETax26.country.computeWith args c)))).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md § 7): income year 2026 (`pitLine26`) against 2025 (`origLine`), City of Brussels residents. -/
def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def t26 (s : String) : Int := jsonIncomeTax (pitLine26 [] (P s))
def t25 (s : String) : Int := jsonIncomeTax (origLine [] (P s))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard BETax26.p2026.exemptBase == 1155000 && BETax26.p2025.exemptBase == 1091000 && (BETax26.yearP 2026).year == 2026
-- Published AI2027: forfait6070, ordinaryquotient11780 (bothspouses66:12790), parentextra1290, child1/2:2130/5130.
#guard (BETax26.p2026.forfaitCap, BETax26.p2026.quotientCap, BETax26.p2026.spExtraFull) == (607000, 1178000, 129000)
-- single employee, 40 000: quotité 11.550, tranches and forfait cap 6.070
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (t26 "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":40000}],\"married\":false,\"children\":[]}",
        t25 "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":40000}],\"married\":false,\"children\":[]}") == (6358, 6641)
-- One-adult/two-child source-arithmetic guard: published2130/5130supplements; existing single-assessment interpretation.
#guard t26 "{\"id\":\"k\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":60000}],\"married\":true,\"children\":[{\"age\":5},{\"age\":9}]}" == 12057
-- One-earner couple80000: published ordinaryAI2027quotient11780; AI2026quotient13460retained.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (t26 "{\"id\":\"q\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":80000},{\"age\":40,\"wages\":0}],\"married\":true,\"children\":[]}",
        t25 "{\"id\":\"q\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":80000},{\"age\":40,\"wages\":0}],\"married\":true,\"children\":[]}") == (17201, 17334)
-- Income2026 published ONSS A150936/B45120 cents: fiscal A50020+B28426=78446 cents; no pre-credit tax
#guard t26 "{\"id\":\"l\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":15000}],\"married\":false,\"children\":[]}" == -784

-- Famiris, five children born before 01/12/2019 (16, 13, 17, 10, 14) and one born later (6 at the end of 2026; builder 5,
-- theory2026 finding): the five keep their transitional amounts ranked among themselves (footnote (3)), the sixth gets
-- the Brussels amount. Household income 120 000 / 50 000: transitional; 30 000: the Brussels amounts are higher.
-- A5 11 Dec 2026: values re-pinned after the law fix famSep26 (Famiris barème indexed from 1.9.2026, BETax26.p2026).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard BETax26.famiris 12000000 [16, 13, 17, 10, 14, 6] false false BETax26.p2026 == (2166480, true)
#guard BETax26.famiris 5000000 [16, 13, 17, 10, 14, 6] false false BETax26.p2026 == (2275352, true)
#guard BETax26.famiris 3000000 [16, 13, 17, 10, 14, 6] false false BETax26.p2026 == (2436664, false)
#guard BETax26.famiris 12000000 [16, 13, 17, 10, 14] false false BETax26.p2026 == (1935926, true)
-- years before 2026 keep the 1.x reading (copy check: only 2026 differs), also with a child born after 2019 in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [3000000, 5000000, 12000000].all fun i => BETax26.famiris i [16, 13, 17, 10, 14, 5] false false BETax26.p2025 == BETax.famiris i [16, 13, 17, 10, 14, 5] false false BETax.p2025
#guard BETax26.famiris 3000000 [9, 3] true false BETax26.p2026 == (686689, false)

end BeGlobal.Y2026
