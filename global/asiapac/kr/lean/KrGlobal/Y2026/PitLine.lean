import KrGlobal.Pit
import KrGlobal.Y2026.Pit.Out

-- input (L024, reviewer D2, 2026-12-11): global/asiapac/kr/lean/KrGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Korea 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py to `KrGlobal/Y2026/Pit/`, namespace
`KrTax26`; 2026 social-insurance parameters patched by y2026/build/b3/kr_patch26.py, each marked `-- Y2026`)

`origLine` is the 1.x line (`KrTax.country`), `copyLine` the copy with the year the line gives (the copy check: every year
but 2026 is the 1.x line, byte for byte), `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says).
Builder 3. -/

namespace KrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .ok c => (KrTax.country.computeWith args c).toJson
  | .error e => Json.mkObj [("error", toJson e)]

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .ok c => (KrTax26.country.computeWith args c).toJson
  | .error e => Json.mkObj [("error", toJson e)]

def k26 : Country :=
  { KrTax26.country with
    year := "2026"
    compute := fun c => KrTax26.country.compute { c with year := 2026 }
    computeWith := fun args c => KrTax26.country.computeWith args { c with year := 2026 } }

def pitLine26 (args : List String) (c : HouseholdLine) : Json := (k26.computeWith args c).toJson

def evidence : String :=
  "소득세법 §55, §47, §50, §59 in the version in force 2026-07-01 unchanged (research kr.json pit); 2026 employee premiums: 국민연금 4.75 % (국민연금법 부칙 제4조①1), 기준소득월액 400 000-6 370 000 Jan-Jun and 410 000-6 590 000 Jul-Dec (보건복지부고시 제2026-31호), 건강보험 3.595 % (시행령 제44조①), 장기요양 0.4724 % (시행령 제4조), 고용보험 0.9 % unchanged (errata 2026-11-22, A); 자녀세액공제, 장려금, 아동수당 not re-read (2025 rules kept)"

/- Employee, 60 m a year: pension 2 850 000 + health 2 157 000 + LTC 283 440 + employment 540 000 (2025: 2 700 000 +
2 127 000 + 275 460 + 540 000). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KrTax26.social 40 60000000 0 2026).total = 5830440 ∧ (KrTax.social 40 60000000 0 2025).total = 5642460
/- Pension ceiling (120 m: 6 x 4.75 % x 6 370 000 + 6 x 4.75 % x 6 590 000) and floor (3.6 m: 400 000 / 410 000). -/
#guard (KrTax26.social 40 120000000 0 2026).pension = 3693600 ∧ (KrTax.social 40 120000000 0 2025).pension = 3385800
#guard (KrTax26.social 40 3600000 0 2026).pension = 230850 ∧ (KrTax.social 40 3600000 0 2025).pension = 213300
/- Self-employed (지역가입자), 60 m: pension 9.5 %, health 7.19 % + LTC 0.9448 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KrTax26.social 40 0 60000000 2026).pension = 5700000 ∧ (KrTax26.social 40 0 60000000 2026).health = 4880880
/- The copy for 2025 is the 1.x. -/
#guard (KrTax26.social 40 60000000 0 2025).total = 5642460
/- Through the PIT line: employee 60 m (2026 vs 2025); a pensioner with dividends only: nothing changed. -/
def hW : HouseholdLine := { id := "w", adults := [{ age := 40, wages := 60000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hW).employeeSocial = 5830440 ∧ (KrTax.country.computeWith [] hW).employeeSocial = 5642460
def hD : HouseholdLine := { id := "d", adults := [{ age := 70 }], dividends := 10000000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hD).incomeTax = (KrTax.country.computeWith [] hD).incomeTax

end KrGlobal.Y2026
