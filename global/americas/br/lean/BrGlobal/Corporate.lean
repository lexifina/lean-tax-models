import BrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import BrGlobal.FamilyIds
import BrGlobal.ChargeIds

/-!
# Brazil 2025: IRPJ and CSLL on lucro real (1200)

Sources: Lei 9.249/1995 (Planalto, archived 2025-07-02) and Lei 7.689/1988 (archived 2025-06-25), `br/law/`.
* **Lei 9.249 art. 3**: "A alíquota do imposto de renda das pessoas jurídicas é de quinze por cento"; § 1° the profit
  "que exceder a R$ 240.000,00 … sujeita-se à incidência de adicional de" ten per cent: 15 % + 10 % above R$ 240.000.
* **Lei 7.689 art. 3 III**: CSLL "9% (nove por cento), no caso das demais pessoas jurídicas".
* **Lei 9.249 art. 10**: dividends paid out of profits from 1996 are not subject to withholding (0 %).

**Pass 7 (2026-11-21), withholding on payments abroad:** IRRF on remittances abroad: interest 15 % (Lei 9.249 art. 28, the DL 5.844 art. 100 rate); royalties and technical services 15 % (MP 2.159-70 art. 3, with CIDE); other services 25 % (Lei 9.779 art. 7); 25 % for low-tax jurisdictions (Lei 9.779 art. 8). Dividends: Lei 9.249 art. 10 exempt in 2025 (Lei 15.270 of 26 Nov 2025 adds 10 % from 2026). Grade A.
-/

namespace BrGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon BrGlobal

-- Lei nº 8.981/1995 art. 42 (IRPJ) & art. 58 (CSLL) (held Planalto copy americas/br/law/l8981.htm,
-- SHA-256 459586ddbc9bba13bdc2b783a0187450c0d8de8109bccc437beda414b9b56cbe):
--   art. 42: "o lucro líquido ajustado pelas adições e exclusões ... poderá ser reduzido em, no máximo, trinta por cento"
--   art. 58: "o lucro líquido ajustado poderá ser reduzido por compensação da base de cálculo negativa ... em, no máximo, trinta por cento"
-- Decreto nº 9.580/2018 (RIR/2018) art. 580 (Lei nº 9.065/1995 art. 15, caput; Câmara consolidation
-- https://www2.camara.leg.br/legin/fed/decret/2018/decreto-9580-22-novembro-2018-787360-normaatualizada-pe.html,
-- SHA-256 a00fc69696365e121d223ff26f209b9dccb9894278229e09e03c041f98e03e21):
--   "observado o limite máximo, para compensação, de trinta por cento do referido lucro líquido ajustado"
-- In force for 2025 and 2026 (shared with BrGlobal.Y2026.Corporate via citFamilyFor).
def regime : CorpRegime :=
  { name := "IRPJ"
    sched := Schedule.ofList [(0, 1500), (240000, 2500)]
    lossFull := 0
    lossExcessBp := 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def hasField (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Lean.Json.null => false | .ok _ => true | .error _ => false

/-- Lei nº 9.249/1995 art. 3º §§ 1º–2º (Redação Lei nº 9.430/1996; held Planalto copy
`wb20261020194523_l9249.htm`, SHA-256 `265cd7ba...`, in force 2025 and 2026):
"A parcela do lucro real, presumido ou arbitrado, que exceder o valor resultante da multiplicação
de R$ 20.000,00 (vinte mil reais) pelo número de meses do respectivo período de apuração,
sujeita-se à incidência de adicional de imposto de renda à alíquota de dez por cento."
Defaults to 12 months (R$ 240,000) when `periodMonths` / `assessmentMonths` is absent;
clamped to 0..12 so partial-year periods (e.g. 3 or 6 months) or a second record of an
already-exhausted taxpayer band (`0`) do not grant an extra R$ 240,000 band. -/
def adicionalMonths (g : CanonGlobal) : Int :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let m :=
    if hasField c "periodMonths" then TaxKernel.K.«periodMonths».int c 12
    else if hasField c "assessmentMonths" then TaxKernel.K.«assessmentMonths».int c 12
    else if hasField g.raw "periodMonths" then TaxKernel.K.«periodMonths».int g.raw 12
    else if hasField g.raw "assessmentMonths" then TaxKernel.K.«assessmentMonths».int g.raw 12
    else 12
  max 0 (min 12 m)

/-- Number of internal divisions sharing one legal entity's IRPJ adicional band
(Lei 9.249/1995 art. 3 § 1, Lei 9.430/1996 art. 2 § 3 & art. 4): defaults to 1 (one full
legal entity); positive integer `divisionCount` / `adicionalDivisor` divides the single-entity
R$ 20,000/month band across same-CNPJ divisions without granting duplicate thresholds. -/
def adicionalDivisor (g : CanonGlobal) : Int :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let d :=
    if hasField c "divisionCount" then TaxKernel.K.«divisionCount».int c 1
    else if hasField c "adicionalDivisor" then TaxKernel.K.«adicionalDivisor».int c 1
    else if hasField g.raw "divisionCount" then TaxKernel.K.«divisionCount».int g.raw 1
    else if hasField g.raw "adicionalDivisor" then TaxKernel.K.«adicionalDivisor».int g.raw 1
    else 1
  max 1 d

/-- Single-taxpayer IRPJ adicional threshold in BRL (Lei 9.249/1995 art. 3 § 1, redação
Lei 9.430/1996 art. 4; Lei 9.430/1996 art. 2 § 3): R$ 20,000 × assessment-period months
(0..12, default 12 = R$ 240,000), allocated across internal divisions of one legal entity via
`adicionalThreshold` (clamped 0..maxBand) or `divisionCount`/`adicionalDivisor`. -/
def adicionalThreshold (g : CanonGlobal) : Int :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let maxBand := 20000 * adicionalMonths g
  if hasField c "adicionalThreshold" then max 0 (min maxBand (TaxKernel.K.«adicionalThreshold».int c maxBand))
  else if hasField g.raw "adicionalThreshold" then max 0 (min maxBand (TaxKernel.K.«adicionalThreshold».int g.raw maxBand))
  else divR .down maxBand (adicionalDivisor g)

def regimeForThreshold (thr : Int) : CorpRegime :=
  let t := max 0 thr
  { regime with sched := if t == 0 then Schedule.ofList [(0, 2500)] else Schedule.ofList [(0, 1500), (t, 2500)] }

def regimeFor (months : Int) : CorpRegime :=
  regimeForThreshold (20000 * max 0 (min 12 months))

def citStatute : String := "Lei 9.249/1995 art. 3 (15 % + 10 % adicional above R$ 240.000)"

def citStatuteForThreshold (thr : Int) (months : Int) : String :=
  let m := max 0 (min 12 months)
  let t := max 0 thr
  if m == 12 && t == 240000 then citStatute
  else s!"Lei 9.249/1995 art. 3 §§ 1-2 (Lei 9.430/1996 art. 4; 15 % + 10 % adicional above R$ {t} for {m}-month legal-entity period)"

def citStatuteFor (months : Int) : String :=
  let m := max 0 (min 12 months)
  citStatuteForThreshold (20000 * m) m

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 0, statute := "Lei 9.249/1995 art. 10 (wording in force in 2025; the 10 % of § 4 inserted by Lei 15.270/2025 applies from 1 Jan 2026, its art. 8)" }, { kind := .interest, rateBp := 1500, statute := "Lei 9.249/1995 art. 28 (DL 5.844/1943 art. 100): 15 %" }, { kind := .royalty, rateBp := 1500, statute := "MP 2.159-70/2001 art. 3: royalties 15 %" }, { kind := .services, rateBp := 2500, statute := "Lei 9.779/1999 art. 7 (Lei 13.315/2016): services 25 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- qualifiedTechnicalServices asserts that all services payments are technical services
    or technical assistance under MP 2.159-70 art. 3, with no art. 8 low-tax recipient. -/
def whtFor (co : Company) : Wht :=
  if co.flags.contains "qualifiedTechnicalServices" then
    { wht with rules := wht.rules.map (fun r => if r.kind == .services then { r with rateBp := 1500, statute := "MP 2.159-70/2001 art. 3: technical services or technical assistance IRRF 15 %; qualification supplied" } else r) }
  else wht

/-- Per-payment `lowTaxJurisdiction` flag on `paymentsAbroad[i]` (default `false` when absent),
implementing Lei nº 9.779/1999 art. 8º (official Senado Legis Compilação Monovigente
`https://legis.senado.leg.br/norma/551655/publicacao/34619772`, SHA-256 `21e1e68eeb01f7c1...`,
unchanged for 2025 and 2026):
"os rendimentos decorrentes de qualquer operação, em que o beneficiário seja residente ou
domiciliado em país que não tribute a renda ou que a tribute à alíquota máxima inferior a
vinte por cento, a que se refere o art. 24 da Lei nº 9.430, de 27 de dezembro de 1996,
sujeitam-se à incidência do imposto de renda na fonte à alíquota de vinte e cinco por cento."
Lei nº 9.481/1997 art. 1º V/VIII/IX/X/XI carveouts are not modelled. -/
def paymentLowTax (g : CanonGlobal) (idx : Nat) : Bool :=
  let rawArr :=
    match (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«paymentsAbroad».name with
    | .ok (.arr arr) => arr
    | _ =>
      match g.raw.getObjVal? TaxKernel.K.«paymentsAbroad».name with
      | .ok (.arr arr) => arr
      | _ => #[]
  match rawArr[idx]? with
  | some obj =>
    match obj.getObjVal? TaxKernel.K.«lowTaxJurisdiction».name with
    | .ok (.bool b) => b
    | _ => false
  | none => false

/-- Lei nº 9.779/1999 art. 8º (25 % IRRF on non-dividend remittances to a low-tax-jurisdiction
beneficiary under Lei nº 9.430/1996 art. 24); dividends remain governed by Lei nº 9.249/1995 art. 10. -/
def whtRuleLowTax (r : WhtRule) : WhtRule :=
  match r.kind with
  | .dividend => r
  | _ => { r with rateBp := 2500, statute := "Lei 9.779/1999 art. 8º (Lei 9.430/1996 art. 24): 25 % IRRF for beneficiary in low-tax jurisdiction (país que não tribute a renda ou a tribute à alíquota máxima inferior a 20 %; Lei 9.481/1997 art. 1º V/VIII/IX/X/XI carveouts not modelled)" }

def whtCharges25 (g : CanonGlobal) : List Charge :=
  let base := whtFor g.company
  let wLow := { base with rules := base.rules.map whtRuleLowTax }
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    (if paymentLowTax g i then wLow else base).chargeOf p i

/-- An explicit company flag asserts the legal class in LC 105 art. 1 § 1 I.
Lei 7.689 art. 3 II-A: 20 % from 1 Jan 2022 (Lei 14.183/2021);
LC 224/2025 arts. 7 and 14 preserves 20 % from 1 Apr 2026. -/
def csllLc105I (co : Company) : Bool := co.flags.contains "csllLc105I"

/-- Explicitly asserted art. 3 I class (seguros privados — excluding a local reinsurer under
art. 3 V — and LC 105/2001 art. 1 § 1 II, III, V, VI, VII, IX, X).
Lei 7.689/1988 art. 3 I (held Planalto copy wb20261003221443_l7689.htm, SHA-256 7b4212b8...):
15 % from 1 Jan 2022 (Lei 14.183/2021); LC 224/2025 art. 7 keeps 15 % from 1 Apr 2026. -/
def csllArt3I (co : Company) : Bool := co.flags.contains "csllArt3I"

/-- Explicitly asserted Lei 7.689/1988 art. 3 II-C class: LC 105/2001 art. 1 § 1 IV
(sociedades de crédito, financiamento e investimento) and capitalização companies.
In 2025 and 1 Jan–31 Mar 2026: 15 % under art. 3 I (Lei 14.183/2021: "15% (quinze por cento)
a partir de 1º de janeiro de 2022, no caso das pessoas jurídicas de seguros privados, das de
capitalização e das referidas nos incisos II, III, IV, V, VI, VII, IX e X do § 1º do art. 1º
da Lei Complementar nº 105"). From 1 Apr 2026: 17.5 % under art. 3 II-C "a" (LC 224/2025
arts. 7, 14 I "b", held wb20261019021555_lcp224.htm, SHA-256 9089eb69...). -/
def csllArt3IIC (co : Company) : Bool := co.flags.contains "csllArt3IIC"

/-- Explicitly asserted Lei 7.689/1988 art. 3 II-B class: payment institutions (Lei 12.865/2013)
and LC 105/2001 art. 1 § 1 VIII, XI, XII, XIII entities.
In 2025 and 1 Jan–31 Mar 2026: 9 % under art. 3 III ("demais pessoas jurídicas").
From 1 Apr 2026: 12 % under art. 3 II-B "a" (LC 224/2025 arts. 7, 14 I "b"). -/
def csllArt3IIB (co : Company) : Bool := co.flags.contains "csllArt3IIB"

def csllBp (co : Company) : Int :=
  if csllLc105I co then 2000
  else if csllArt3IIC co || csllArt3I co then 1500
  else 900

def csllStatute (co : Company) : String :=
  if csllLc105I co then
    "Lei 7.689/1988 art. 3 II-A (Lei 14.183/2021): 20 % from 1 Jan 2022 for an entity expressly in LC 105 art. 1 § 1 I"
  else if csllArt3IIC co then
    "Lei 7.689/1988 art. 3 I (Lei 14.183/2021): 15 % in 2025 and Jan–Mar 2026 for an expressly qualified LC 105 art. 1 § 1 IV or capitalização entity (moves to art. 3 II-C at 17.5 % from 1 Apr 2026 under LC 224/2025 arts. 7, 14 I b)"
  else if csllArt3I co then
    "Lei 7.689/1988 art. 3 I (Lei 14.183/2021): 15 % from 1 Jan 2022 for an expressly qualified art. 3 I entity"
  else if csllArt3IIB co then
    "Lei 7.689/1988 art. 3 III: 9 % in 2025 and Jan–Mar 2026 for an expressly qualified payment institution or LC 105 art. 1 § 1 VIII/XI/XII/XIII entity (moves to art. 3 II-B at 12 % from 1 Apr 2026 under LC 224/2025 arts. 7, 14 I b)"
  else "Lei 7.689/1988 art. 3 III (9 %)"

-- Lei 7.689/1988 art. 2º § 1º (c) and Lei 8.981/1995 art. 57 (Redação Lei 9.065/1995):
-- CSLL uses the adjusted profit base (add-backs, exclusions such as Lei 11.196/2005 art. 19 R&D
-- and Lei 8.668/1993 art. 10 FII exemption, Lei 9.249/1995 art. 13 § 2º III donations add-back,
-- and loss carryforward compensation under Lei 8.981/1995 art. 58), shared by 2025 and 2026 keys.
def citFamilyFor (selected : Wht) (csllBpOf : Company → Int := csllBp)
    (csllStatuteOf : Company → String := csllStatute) : Family :=
  let base := corpFamily "1200 IRPJ" (fun _ => regime) (fun _ => citStatute) selected
    (fun g => [charge .cit "CSLL" (regime.beforeLosses g.company)
      (fun _ => regime.taxableProfit g.company)
      (fun b => divR .down (csllBpOf g.company * b) BP)
      (statute := csllStatuteOf g.company) (chargeId := some BrGlobal.ChargeIds.csll)])
  { base with run := fun a g p =>
      let m := adicionalMonths g
      let thr := adicionalThreshold g
      let r := regimeForThreshold thr
      (corpFamily "1200 IRPJ" (fun _ => r) (fun _ => citStatuteForThreshold thr m) selected
        (fun g => [charge .cit "CSLL" (r.beforeLosses g.company)
          (fun _ => r.taxableProfit g.company)
          (fun b => divR .down (csllBpOf g.company * b) BP)
          (statute := csllStatuteOf g.company) (chargeId := some BrGlobal.ChargeIds.csll)])).run a g p }

def citF : Family := Family.withFamilyId (
  let standard := citFamilyFor wht
  { standard with run := fun a g p =>
      let irpjAndCsll := (citFamilyFor (whtFor g.company)).run a { g with company := { g.company with paymentsAbroad := [] } } p
      if g.entity == .company then
        match irpjAndCsll with
        | irpj :: rest => irpj :: (whtCharges25 g ++ rest)
        | [] => whtCharges25 g
      else irpjAndCsll }) BrGlobal.FamilyIds.fam1200Irpj

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let reg := TaxKernel.K.«regime».str g.raw
  let coReg := TaxKernel.K.«regime».str (g.raw.getObjValD TaxKernel.K.«company».name)
  let isPres := reg == "lucroPresumido" || coReg == "lucroPresumido" || g.company.flags.contains "lucroPresumido"
  let effReg := if reg != "" then reg else coReg
  when (g.entity == .company && !isPres) "losses brought forward capped at 30 % of adjusted profit (Lei 8.981/1995 arts. 42, 58; Lei 9.065/1995 art. 15; RIR/2018 art. 580); rural-activity exception (RIR/2018 art. 583), non-operating loss segregation (art. 581), control/activity change bar (art. 584), separate CSLL negative-base stock, interest limitation and foreign participation exemptions not modelled"
  ++ when (g.entity == .company && !["", "lucroReal", "lucroPresumido", "simples", "simplesNacional"].contains effReg) "1200 cit: the elected regime named in the entity (\"regime\") is not modelled (grade C for that regime): the model computes the general regime only"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "qualifiedTechnicalServices asserts foreign services payments meet MP 2.159-70 art. 3 (technical services or technical assistance): IRRF 15 %; otherwise general services 25 % (Lei 9.779/1999 art. 7º). Explicit per-payment lowTaxJurisdiction applies 25 % IRRF on non-dividend remittances (Lei 9.779/1999 art. 8º, Lei 9.430/1996 art. 24); CIDE and Lei 9.481/1997 art. 1º V/VIII/IX/X/XI carveouts are not computed"
  ++ when (g.entity == .company) "IRPJ adicional (R$ 20,000/month, Lei 9.249/1995 art. 3 § 1 as amended by Lei 9.430/1996 art. 4; Lei 9.430/1996 art. 2 § 3) applies once per legal entity per assessment period; internal divisions of one company do not receive separate thresholds (aggregate in company.divisions or allocate via periodMonths, divisionCount or adicionalThreshold)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 36000 + 190000
#guard regime.taxableProfit { profit := 200, lossesForward := 180 } == 140
#guard regime.taxableProfit { profit := 1000000, lossesForward := 100000 } == 900000
#guard regime.taxableProfit { profit := 1000000, lossesForward := 500000 } == 700000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard csllBp {} == 900 && csllBp { flags := ["csllLc105I"] } == 2000 && csllBp { flags := ["csllArt3I"] } == 1500
#guard csllBp { flags := ["csllArt3IIC"] } == 1500 && csllBp { flags := ["csllArt3IIB"] } == 900
-- Lei 9.249/1995 art. 3 §§ 1-2: R$ 20,000/month IRPJ adicional band (0, 3, 6, 12 months)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (regimeFor 12).citTax { profit := 1000000 } == 226000
#guard (regimeFor 6).citTax { profit := 500000 } + (regimeFor 6).citTax { profit := 500000 } == 226000
#guard (regimeFor 3).citTax { profit := 200000 } == 44000
#guard (regimeFor 0).citTax { profit := 200000 } == 50000
-- Lei 9.249/1995 art. 3 caput & § 1 (Lei 9.430/1996 arts. 2 § 3, 4): one annual lucro real taxpayer
-- with R$ 1,119,520 profit owes R$ 255,880; two internal divisions (R$ 559,760 each) share one R$ 240,000 band
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (regimeFor 12).citTax { profit := 1119520 } == 255880
#guard (regimeForThreshold 120000).citTax { profit := 559760 } + (regimeForThreshold 120000).citTax { profit := 559760 } == 255880
-- Lei 9.779/1999 art. 8º: per-payment lowTaxJurisdiction raises interest/royalty/qualified services to 25 % while leaving dividends unchanged (0 % in 2025)
#guard (whtCharges25 ({
  id := "g", entity := .company, household := { id := "g", year := 2025 },
  company := { flags := ["qualifiedTechnicalServices"],
               paymentsAbroad := [{ kind := .interest, amount := 1000000 }, { kind := .royalty, amount := 1000000 }, { kind := .services, amount := 1000000 }, { kind := .dividend, amount := 1000000 }] },
  raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad",
    Lean.Json.arr #[Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool true)],
                    Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool false)],
                    Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool true)],
                    Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool true)]])])] } : CanonGlobal)).map (·.gross) == [250000, 150000, 250000, 0]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (regimeForThreshold 240000).citTax { profit := 559760 } + (regimeForThreshold 0).citTax { profit := 559760 } == 255880

end BrGlobal.Corporate
