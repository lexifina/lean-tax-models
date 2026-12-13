import TaxKernel.Global.Master
import PtGlobal.Y2026.Pit.Country
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Portugal (Região Autónoma da Madeira) 2026 — Regional Additional IRS Solidarity Surcharge (`Req65MadeiraSolidarity`)

Sub-national level and place: Autonomous Region — **Região Autónoma da Madeira** (`PT-30`).
Tax year in force: **2026** (wired into `PtGlobal.Y2026.model` only).

## Official Statutory Sources
1. **Decreto Legislativo Regional n.º 3/2001/M, de 22 de fevereiro** (adaptação do sistema fiscal nacional à Região
   Autónoma da Madeira), **Artigo 2.º-A**, aditado pelo art. 1.º n.º 2 do **DLR n.º 20/2011/M, de 26 de dezembro**
   (DR n.º 246/2011, Série I, 2011-12-26; AT-RAM PDF:
   `https://at.madeira.gov.pt/Ficheiros/Diplomas/DLR/2011/DLR_n%C2%BA%2020-2011-M_de_26-12_S%C3%A9rie%20I_n%C2%BA246.pdf`,
   SHA-256 `6034cc9f8799540e11490de168c293553cbffb7d4bede9e2446cea5c1d56ec04`), consolidado e republicado no Anexo do
   **DLR n.º 33/2016/M, de 20 de julho** (DR n.º 138/2016, Série I, 2016-07-20;
   `https://diariodarepublica.pt/dr/detalhe/decreto-legislativo-regional/33-2016-74985443`,
   SHA-256 `cfe58167fcdf7206cacc53e1612a4c9dfe005e0571e96b64528338180643a744`):
   - **Artigo 2.º-A n.º 1** (in force 2026; threshold **EUR 153 300**, rate **2,5 %**):
     > *"Sem prejuízo do disposto no artigo 2.º, ao quantitativo do rendimento coletável superior a (euro) 153 300 é
     > aplicada a taxa adicional de 2,5 %."*
   - **Artigo 2.º-A n.º 2** (in force 2026; married joint filing quotient of **2**):
     > *"Tratando-se de sujeitos passivos casados e não separados judicialmente de pessoas e bens, a taxa referida no
     > número anterior aplica-se à diferença positiva entre a divisão por dois do rendimento coletável e o limite
     > estabelecido no mesmo número, multiplicada por dois."*
   - **Artigo 2.º n.º 1, 3–4**: applies to IRS taxpayers tax-resident in Região Autónoma da Madeira (Lei Orgânica
     n.º 2/2013 art. 25.º al. a); CIRS art. 17.º). Whereas Artigo 2.º n.º 1 expressly states *"em substituição da
     tabela de taxas gerais previstas no artigo 68.º do CIRS"*, Artigo 2.º-A begins *"Sem prejuízo do disposto no
     artigo 2.º"* with no clause substituting or displacing national **CIRS art. 68.º-A** (taxa adicional de
     solidariedade: 2,5 % on EUR 80 000–250 000 and 5 % above EUR 250 000), and therefore operates cumulatively
     alongside CIRS art. 68.º-A.
2. **Orçamento da Região Autónoma da Madeira para 2026 — DLR n.º 8/2025/M, de 30 de dezembro** (AT-RAM PDF:
   `https://at.madeira.gov.pt/Ficheiros/Diplomas/DLR/ORAM2026.pdf`,
   SHA-256 `857432f705e9924f6f97bb68f94c7ab9e133d6ed8672492cebc2e1023b40a738`):
   - **Artigo 18.º** amends only Artigo 2.º of DLR n.º 3/2001/M (general IRS rate table for 2026); Artigo 2.º-A
     is untouched and remains in force in 2026 with the EUR 153 300 threshold and 2,5 % rate.
3. **CIRS art. 68.º-A** (held copy `global/gitlaw/git/portugal-law.git`, `HEAD:codigos/codigo-do-irs/artigo-068-a.md`):
   national taxa adicional de solidariedade, already computed by `PtGlobal.Y2026.Pit`.

## Input Keys Read
No new input keys are required. Uses existing household inputs:
- `region` on `household` (or fallback on top-level request): matches `"PT-30"`, `"Madeira"`, `"RAM"`,
  `"Região Autónoma da Madeira"`, `"Regiao Autonoma da Madeira"` (case-insensitive, trimmed).
- `year` (top-level or `household`): must be `2026`.
- Standard household income/filing inputs used by `PTTax26.country.computeWith` to determine `unit` (`single`,
  `joint`, `separate`, `unmarried`) and per-declaration `rendimento coletável`.

## Provision Conditions Matrix
- Tax year 2026 only: **modelled** (wired only in `PtGlobal.Y2026.model` and guarded on year 2026).
- Individual IRS taxpayer (not company): **modelled** (`g.entity != .company`).
- Tax residence in Região Autónoma da Madeira (DLR 3/2001/M art. 2.º n.º 3–4; CIRS art. 17.º): **modelled**
  (via `region` + exclusion when all adults are flagged non-resident by `PtGlobal.NonresidentIncome.isNonresident`).
- Rendimento coletável above EUR 153 300 taxed at 2,5 % (art. 2.º-A n.º 1): **modelled**.
- Married joint filing (casados e não separados judicialmente de pessoas e bens): 2,5 % applied to
  `2 * max(0, RC / 2 - 153 300)` (art. 2.º-A n.º 2): **modelled**.
- Separate / unmarried filing (two individual declarations): art. 2.º-A n.º 1 applied independently to each
  declaration's `rendimento coletável`: **modelled**.
- Cumulative operation alongside national CIRS art. 68.º-A surcharge: **modelled** (emitted as its own regional
  `oecd := .pit`, `level := .state` charge family without altering `PtGlobal.Y2026.Pit`).
- Partial-year regional residence transfer / judicial separation status outside `unit`: **not modelled**.
-/

namespace PtGlobal.Y2026.Req65MadeiraSolidarity
open TaxKernel TaxKernel.Global Lean

/-- Art. 2.º-A n.º 1 threshold in EUR cents: EUR 153 300,00. -/
def thresholdCents : Int := 15330000

/-- Art. 2.º-A n.º 1 rate in basis points: 2,5 % = 250 bp. -/
def rateBp : Int := 250

private def norm (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace |>.reverse.dropWhile Char.isWhitespace |>.reverse
  (String.ofList cs).toLower

/-- True when `r` designates Região Autónoma da Madeira (`PT-30`). -/
def isMadeiraRegion (r : String) : Bool :=
  let t := norm r
  PTTax26.regionKey (some t) == "madeira" || t == "regiao autonoma da madeira"

private def detailStr (detail : List (String × Json)) (k : String) (d : String := "") : String :=
  match detail.lookup k with
  | some (.str s) => s
  | _ => d

private def detailInt (detail : List (String × Json)) (k : String) (d : Int := 0) : Int :=
  match detail.lookup k with
  | some j =>
    match j.getInt? with
    | .ok n => n
    | .error _ => d
  | none => d

private def adultsJson (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjValD TaxKernel.K.«adults».name with
  | .arr xs => xs.toList
  | _ => []

private def allNonresident (g : CanonGlobal) : Bool :=
  let xs := adultsJson g
  !xs.isEmpty && xs.all PtGlobal.NonresidentIncome.isNonresident

private def prepCanon26 (g : CanonGlobal) (reg : String) : HouseholdLine :=
  let raw0 := match g.household.raw with
    | .obj _ => g.household.raw.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
    | other => other
  let raw1 := match raw0 with
    | .obj _ =>
      match g.household.str? "region" with
      | some _ => raw0
      | none => raw0.setObjVal! TaxKernel.K.«region».name (Json.str reg)
    | other => other
  { g.household with year := 2026, raw := raw1 }

/-- Pure computation of `(excessCents, taxCents)` under DLR n.º 3/2001/M art. 2.º-A n.º 1–2.
    - `unit == "joint"`: `excess = 2 * pos (pos rcTotalCents / 2 - 15330000)`, `tax = roundHalfUp (excess * 250 / 10000)`.
    - `unit == "separate" || unit == "unmarried"`: art. 2.º-A n.º 1 applied separately to declaration 1 (`d0Cents`)
      and declaration 2 (`pos (rcTotalCents - d0Cents)`).
    - otherwise (`"single"`): `excess = pos (rcTotalCents - 15330000)`, `tax = roundHalfUp (excess * 250 / 10000)`. -/
def computeCents (unit : String) (rcTotalCents d0Cents : Int) : Int × Int :=
  if unit == "joint" then
    let halfExcess := pos (pos rcTotalCents / 2 - thresholdCents)
    let excess := 2 * halfExcess
    (excess, divR .halfUp (excess * rateBp) 10000)
  else if unit == "separate" || unit == "unmarried" then
    let d1Cents := pos (rcTotalCents - d0Cents)
    let ex0 := pos (d0Cents - thresholdCents)
    let ex1 := pos (d1Cents - thresholdCents)
    let t0 := divR .halfUp (ex0 * rateBp) 10000
    let t1 := divR .halfUp (ex1 * rateBp) 10000
    (ex0 + ex1, t0 + t1)
  else
    let excess := pos (rcTotalCents - thresholdCents)
    (excess, divR .halfUp (excess * rateBp) 10000)

def family : Family :=
  { name := "1100 Taxa adicional de IRS (Madeira, DLR 3/2001/M art. 2.º-A)",
    covers := [],
    run := fun args g _ =>
      let effYear := if g.year != 0 then g.year else g.household.year
      if g.entity == .company || effYear != 2026 then [] else
      let reg :=
        match g.household.str? "region" with
        | some r => r
        | none => TaxKernel.K.«region».str g.raw ""
      if !isMadeiraRegion reg || allNonresident g then [] else
      let out := PTTax26.country.computeWith args (prepCanon26 g reg)
      let unit := detailStr out.detail "unit" "single"
      let rcTotalCents := detailInt out.detail "rendimentoColetavel_cents" 0
      let d0Cents := detailInt out.detail "firstDeclColetavel_cents" rcTotalCents
      let (excessCents, taxCents) := computeCents unit rcTotalCents d0Cents
      if excessCents <= 0 then [] else
      let baseEur := divR .halfUp (pos rcTotalCents) 100
      let excessEur := divR .halfUp excessCents 100
      let dueEur := divR .halfUp taxCents 100
      [charge .pit
        "Taxa adicional de IRS (Madeira, DLR 3/2001/M art. 2.º-A)"
        baseEur
        (fun _ => excessEur)
        (fun _ => dueEur)
        (event := "year")
        (level := .state)
        (bearer := .entity)
        (statute := "DLR n.º 3/2001/M art. 2.º-A n.º 1-2 (aditado DLR 20/2011/M art. 1.º n.º 2; rep. DLR 33/2016/M Anexo; não alterado por DLR 8/2025/M (ORAM 2026) art. 18.º): 2,5 % sobre o rendimento coletável superior a 153 300 EUR (casados tributação conjunta: sobre RC/2 - 153 300, multiplicado por 2); cumulativo com CIRS art. 68.º-A.")] }

/-! ## Unit Tests -/
-- Region matching
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isMadeiraRegion "PT-30" == true
#guard isMadeiraRegion "Madeira" == true
#guard isMadeiraRegion "Região Autónoma da Madeira" == true
#guard isMadeiraRegion "Regiao Autonoma da Madeira" == true
#guard isMadeiraRegion "PT-20" == false
#guard isMadeiraRegion "PT-11" == false
#guard isMadeiraRegion "" == false

-- Single at threshold €153,300 -> €0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCents "single" 15330000 15330000 == (0, 0)
-- Single example PT_mad2a: RC €178,000 -> excess €24,700 -> €617.50 (61750 cents -> €618)
#guard computeCents "single" 17800000 17800000 == (2470000, 61750)
#guard divR .halfUp (computeCents "single" 17800000 17800000).2 100 == 618
-- Single RC €200,000 -> excess €46,700 -> €1,167.50 (116750 cents -> €1,168)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCents "single" 20000000 20000000 == (4670000, 116750)
#guard divR .halfUp (computeCents "single" 20000000 20000000).2 100 == 1168
-- Joint RC €306,600 (RC/2 = €153,300) -> €0
#guard computeCents "joint" 30660000 30660000 == (0, 0)
-- Joint RC €222,500 (RC/2 = €111,250 <= €153,300) -> €0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCents "joint" 22250000 22250000 == (0, 0)
-- Joint RC €356,000 (RC/2 = €178,000) -> 2 * €24,700 = €49,400 -> €1,235.00
#guard computeCents "joint" 35600000 35600000 == (4940000, 123500)
#guard divR .halfUp (computeCents "joint" 35600000 35600000).2 100 == 1235
-- Separate / unmarried: d0 = €178,000, d1 = €100,000 -> only d0 exceeds -> €617.50
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCents "separate" 27800000 17800000 == (2470000, 61750)
#guard computeCents "unmarried" 27800000 17800000 == (2470000, 61750)

end PtGlobal.Y2026.Req65MadeiraSolidarity
