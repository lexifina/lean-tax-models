import RoGlobal.Model

/-!
# RO 2026: impozitul pe veniturile obținute din România de nerezidenți (1200), builder B13

Codul fiscal art. 224 alin. (4) lit. b) as amended by Legea nr. 141/2025 (dividends distributed from 1.1.2026): 16 % on
dividends paid to non-residents (2025: 10 %, OUG 156/2024). Source: EU TEDB, Romania, non-resident income tax, situation
2026-07-01 against 2025-07-01 (research ro 4, grade B; the amending act was reported, not read). TEDB shows no other change
to the non-resident tax, so the other rules are those of 2025 (interest, royalties, services 16 %; art. 224 alin. (4)
lit. c^1) 10 % for individuals resident in the EU or a treaty state, which does not cover dividends), each citing that.
-/

namespace RoGlobal.Y2026.Wht
open TaxKernel TaxKernel.Global

def ev26 : String :=
  "; 2026: EU TEDB RO non-resident income tax 2026-07-01 vs 2025-07-01 changes only the dividend rate (research ro 4, B; builder B13)"

def rule26 (r : StateRule) : StateRule :=
  match r.rule.kind with
  | .dividend =>
    { r with rule := { r.rule with
        rateBp := 1600,
        statute := "Codul fiscal art. 223 (1) a), art. 224 (4) b) as amended by Legea 141/2025: 16 % on dividends from 1.1.2026 (2025: 10 %); EU TEDB RO 2026 (research ro 4, B; builder B13)" } }
  | _ => { r with rule := { r.rule with statute := r.rule.statute ++ ev26 } }

def wht26 : StateWht :=
  { RoGlobal.Corporate.p10roSw with rules := RoGlobal.Corporate.p10roSw.rules.map rule26 }

def famName : String := "1200 Impozit pe veniturile obținute din România de nerezidenți (pass 9)"

/-- The same art. 223 source test as in 2025, with the 2026 withholding rates. -/
def families : List Family :=
  (RoGlobal.model0.families.filter (·.name == famName)).map fun f =>
    { f with run := fun args g prev => if g.entity == .company then RoGlobal.Corporate.sourceWhtCharges wht26 g else [] }

-- dividend of 100 000 lei to a company abroad: 16 000 in 2026, 10 000 under the 2025 rules
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wht26.chargeOf { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 16000
#guard (RoGlobal.Corporate.p10roSw.chargeOf { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 10000
-- to an individual abroad: 16 % too (lit. c^1) covers art. 223 (1) b)-i), k)-p), not dividends)
#guard (wht26.chargeOf { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } {} 0).due == 16000
-- interest: 16 % in both years (unchanged)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wht26.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 16000
#guard (RoGlobal.Corporate.p10roSw.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 16000
#guard families.length == 1

-- Codul fiscal art. 224 alin. (4) (held law/cf_20261211.txt, version at 01-08-2025, Legea 141/2025): "b) 16% pentru
-- veniturile din dividende prevăzute la art. 223 alin. (1) lit. a)". Dividend 123 457 lei: 16 % = 19 753,12 -> 19 753.
-- provenance: statute (Codul fiscal art. 224 alin. (4) lit. b), in force 2026)
#guard (wht26.chargeOf { kind := .dividend, amount := 123457, toCompany := true, stakeBp := 0 } {} 0).due == 19753

end RoGlobal.Y2026.Wht
