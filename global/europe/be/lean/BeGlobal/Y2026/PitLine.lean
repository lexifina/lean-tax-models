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
def fixFiscalWorkBonus26 (args : List String) (c : HouseholdLine) (o : Out) : Out :=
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
def fixParentAdditional26 (args : List String) (c : HouseholdLine) (o : Out) : Out :=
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

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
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

/-! ## B12 exact checks (income year 2026, AI 2027)
Expected values are hand arithmetic on the indexed figures of the SPF Finances AI2027 indexation notice
(Fisconet guid 042cb526-403e-4f40-9a45-dbccd0a12583, version 2026-08-03, SHA256 68e22103701c0379...; held as
global/owners/BE/fisconet_indexation_ai2027.txt) and on loi 30.03.1994 art. 108 (held law/l_19940330.u.html.txt,
SHA256 310fafc4c32af8b0...). All amounts in cents.
Art. 130: «8.120 16.720 | 14.330 29.510 | 24.800 51.070» at 25/40/45/50 %. Art. 134 § 2 al. 2: «5.705 11.750 |
8.120 16.720 | 13.530 27.860 | 24.800 51.070» at 25/30/40/45/50 %. Art. 131: «4.945 11.550». Art. 132: 1 child
2.130, 2: 5.130, 3: 11.440, 4: 18.510, + 7.070 per further child, 740 per child under 3. Art. 133 al. 1 1°
«870 1.980»; al. 2-3 «565 1.290», «8.445 19.720», «10.700 24.990», «1.800 4.200». Art. 51 al. 3 «2.950,00 6.070»
(30 %). Art. 289ter: 6.710 / 8.960 / 910 / 22.400 / 29.120. Art. 87-88 «5.860 11.780». Dividends «510 833».
-/
-- art. 130, x = 23 456,71: 0.25*16720 + 0.40*(23456.71-16720) = 4180 + 2694.684 = 6874.684 -> 6874.68
-- provenance: statute (CIR 92 art. 130, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art130 2345671 == 687468
-- x = 45 678,93: 4180 + 0.40*12790 + 0.45*(45678.93-29510) = 4180 + 5116 + 7276.0185 = 16572.0185 -> 16572.02
-- provenance: statute (CIR 92 art. 130, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art130 4567893 == 1657202
-- x = 76 543,21: 4180 + 5116 + 0.45*21560 + 0.50*(76543.21-51070) = 9296 + 9702 + 12736.605 = 31734.605 -> 31734.61
-- provenance: statute (CIR 92 art. 130, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art130 7654321 == 3173461
-- x = 12 345,67 (first band only): 0.25*12345.67 = 3086.4175 -> 3086.42
-- provenance: statute (CIR 92 art. 130, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art130 1234567 == 308642
-- art. 134, x = 12 345,67: 0.25*11750 + 0.30*595.67 = 2937.5 + 178.701 = 3116.201 -> 3116.20
-- provenance: statute (CIR 92 art. 134 § 2, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art134 1234567 == 311620
-- x = 23 456,71: 2937.5 + 0.30*4970 + 0.40*6736.71 = 2937.5 + 1491 + 2694.684 = 7123.184 -> 7123.18
-- provenance: statute (CIR 92 art. 134 § 2, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art134 2345671 == 712318
-- x = 45 678,93: 4428.5 + 0.40*11140 + 0.45*17818.93 = 4428.5 + 4456 + 8018.5185 = 16903.0185 -> 16903.02
-- provenance: statute (CIR 92 art. 134 § 2, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art134 4567893 == 1690302
-- x = 76 543,21: 8884.5 + 0.45*23210 + 0.50*25473.21 = 8884.5 + 10444.5 + 12736.605 = 32065.605 -> 32065.61
-- provenance: statute (CIR 92 art. 134 § 2, via anchor fisconet AI2027 idx)
#guard BETax26.schedTax BETax26.p2026.art134 7654321 == 3206561
-- art. 131 base 11 550; its tax at 25 % = 2 887,50
-- provenance: statute (CIR 92 art. 131 al. 1, via anchor fisconet AI2027 idx)
#guard BETax26.p2026.exemptBase == 1155000 && BETax26.schedTax BETax26.p2026.art134 BETax26.p2026.exemptBase == 288750
-- art. 132: 1 child 2 130; 2 children + 1 under 3: 5 130 + 740 = 5 870; 4 + 2 under 3: 18 510 + 1 480 = 19 990;
-- 6 children + 1 under 3: 18 510 + 2*7 070 + 740 = 33 390
-- provenance: statute (CIR 92 art. 132, via anchor fisconet AI2027 idx)
#guard BETax26.childSupp 1 0 BETax26.p2026 == 213000
-- provenance: statute (CIR 92 art. 132, via anchor fisconet AI2027 idx)
#guard BETax26.childSupp 2 1 BETax26.p2026 == 587000
-- provenance: statute (CIR 92 art. 132, via anchor fisconet AI2027 idx)
#guard BETax26.childSupp 3 0 BETax26.p2026 == 1144000
-- provenance: statute (CIR 92 art. 132, via anchor fisconet AI2027 idx)
#guard BETax26.childSupp 4 2 BETax26.p2026 == 1999000
-- provenance: statute (CIR 92 art. 132, via anchor fisconet AI2027 idx)
#guard BETax26.childSupp 6 1 BETax26.p2026 == 3339000
-- art. 133 al. 1 1°: 1 980
-- provenance: statute (CIR 92 art. 133 al. 1 1°, via anchor fisconet AI2027 idx)
#guard BETax26.p2026.singleParentSupp == 198000
-- art. 133 al. 2-3: t = 22 345,67, p = 5 000: 1290 * (24990 - 22345.67)/(24990 - 19720) = 1290*2644.33/5270
-- = 647.2799 -> 647.28; p = 4 199,99 < 4 200 -> 0; t = 19 720 -> full 1 290; t = 24 990 -> 0
-- provenance: statute (CIR 92 art. 133 al. 2-3, via anchor fisconet AI2027 idx)
#guard BETax26.spExtra 2234567 500000 BETax26.p2026 == 64728
-- provenance: statute (CIR 92 art. 133 al. 2-3, via anchor fisconet AI2027 idx)
#guard BETax26.spExtra 2234567 419999 BETax26.p2026 == 0
-- provenance: statute (CIR 92 art. 133 al. 2-3, via anchor fisconet AI2027 idx)
#guard BETax26.spExtra 1972000 420000 BETax26.p2026 == 129000
-- provenance: statute (CIR 92 art. 133 al. 2-3, via anchor fisconet AI2027 idx)
#guard BETax26.spExtra 2499000 800000 BETax26.p2026 == 0
-- art. 51: net 12 345,67 -> 30 % = 3703.701 -> 3703.70, after = 8641.97; net 34 567,89 -> cap 6 070 -> 28 497,89
-- provenance: statute (CIR 92 art. 51 al. 3, via anchor fisconet AI2027 idx)
#guard BETax26.afterForfait 1234567 BETax26.p2026 == 864197
-- provenance: statute (CIR 92 art. 51 al. 3, via anchor fisconet AI2027 idx)
#guard BETax26.afterForfait 3456789 BETax26.p2026 == 2849789
-- art. 87-88 quotient cap 11 780
-- provenance: statute (CIR 92 art. 87-88, via anchor fisconet AI2027 idx)
#guard BETax26.p2026.quotientCap == 1178000
-- dividend exemption 833
-- provenance: statute (CIR 92 art. 21 14°, via anchor fisconet AI2027 idx)
#guard BETax26.p2026.dividendExempt == 83300
-- art. 289ter: n = 7 777,77: 910*(7777.77-6710)/(8960-6710) = 910*1067.77/2250 = 431.8536 -> 431.85;
-- n = 25 000: 910*(29120-25000)/(29120-22400) = 910*4120/6720 = 557.917 -> 557.92; 15 000 -> 910; 6 710 -> 0
-- provenance: statute (CIR 92 art. 289ter, via anchor fisconet AI2027 idx)
#guard BETax26.principalActivityCreditCents26 777777 == 43185
-- provenance: statute (CIR 92 art. 289ter, via anchor fisconet AI2027 idx)
#guard BETax26.principalActivityCreditCents26 2500000 == 55792
-- provenance: statute (CIR 92 art. 289ter, via anchor fisconet AI2027 idx)
#guard BETax26.principalActivityCreditCents26 1500000 == 91000 && BETax26.principalActivityCreditCents26 671000 == 0
-- CSSS individual (loi 30.03.1994 art. 108 § 1 al. 2): 19 876,54: 5 % of 1284.52 = 64.226 -> 64.23;
-- 28 765,43: 123.95 + 1.3 % of 7694.47 = 123.95 + 100.028 = 223.98; 39 123,45: 335.50 + 4.009 % of 1779.45
-- = 335.50 + 71.338 = 406.84; 54 321,09: 481.96 + 1.2996 % of 13323.83 = 481.96 + 173.155 = 655.12;
-- 60 181,96: 731.28
-- provenance: statute (loi 30.03.1994 art. 108 § 1 al. 2, via anchor be law/l_19940330)
#guard BETax26.csssIndividual 1987654 == 6423 && BETax26.csssIndividual 1859202 == 0
-- provenance: statute (loi 30.03.1994 art. 108 § 1 al. 2, via anchor be law/l_19940330)
#guard BETax26.csssIndividual 2876543 == 22398
-- provenance: statute (loi 30.03.1994 art. 108 § 1 al. 2, via anchor be law/l_19940330)
#guard BETax26.csssIndividual 3912345 == 40684
-- provenance: statute (loi 30.03.1994 art. 108 § 1 al. 2, via anchor be law/l_19940330)
#guard BETax26.csssIndividual 5432109 == 65512 && BETax26.csssIndividual 6018196 == 73128
-- CSSS joint (art. 108 § 1 al. 3): 43 219,87: 123.95 + 1.3 % of 22148.90 = 123.95 + 287.9357 = 411.89;
-- 70 123,45: 632.39; 78 912,34: 632.39 + 1.3629 % of 4224.33 = 632.39 + 57.5734 = 689.96; 81 944,01: 731.28
-- provenance: statute (loi 30.03.1994 art. 108 § 1 al. 3, via anchor be law/l_19940330)
#guard BETax26.csssJoint 4321987 == 41189 && BETax26.csssJoint 7012345 == 63239
-- provenance: statute (loi 30.03.1994 art. 108 § 1 al. 3, via anchor be law/l_19940330)
#guard BETax26.csssJoint 7891234 == 68996 && BETax26.csssJoint 8194401 == 73128
-- LSF art. 5/2: impôt Etat 12 345,67 less 24,957 % (3081.0989 -> 3081.10) = 9264.57; Brussels 32,591 % of it
-- = 3019.4140 -> 3019.41
-- provenance: statute (LSF art. 5/2 § 1 and art. 5/1 § 1 1°, via anchor be Params autonomyPcm/brusselsCentimesPcm)
#guard BETax26.reduit 1234567 == 926456 && BETax26.regionalTax 926456 == 301941

end BeGlobal.Y2026
