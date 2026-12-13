import BrGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.WellFormed
import BrGlobal.FamilyIds

/-!
# Brazil 2026: IRPJ, CSLL and the withholding on payments abroad (1200), builder B14

Research br 10 (reviewer H, B; dividend parameter A): Lei 15.270/2025 (26.11.2025, DOU 27.11.2025; MJ copy of the DOU text,
research/src/br/lei15270_mj.html) gives Lei 9.249/1995 art. 10 a § 4: profits and dividends paid or remitted abroad bear
IRRF at 10 % from 1.1.2026 (its art. 8). § 5 exempts results up to 2025 whose distribution was approved by 31.12.2025,
foreign governments (reciprocity), sovereign funds and foreign pension entities, and art. 10-A gives a credit where the
company's rate plus 10 % exceeds the nominal IRPJ + CSLL rates: none of these is an input, so they are listed, not
applied. The other 2026 withholding rates were verified from official held texts:
* Interest 15 %: Lei nº 9.249/1995 art. 28 (held Planalto an archived copy 2026-10-20 copy `wb20261020194523_l9249.htm`, SHA-256 `265cd7ba91f3291d...`: "passa, a partir de 1º de janeiro de 1996, a ser de quinze por cento").
* Royalties & qualified technical services 15 %: MP nº 2.159-70/2001 art. 3º (indefinite validity EC nº 32/2001 art. 2º; Senado Legis `https://legis.senado.leg.br/norma/558979/publicacao/15796472`, SHA-256 `681ae4423d31d47e...`, zero amendments to art. 3º in 2026 metadata).
* General services 25 % & low-tax-jurisdiction recipients 25 %: Lei nº 9.779/1999 arts. 7º (redação Lei nº 13.315/2016) & 8º (Senado Legis Compilação Monovigente `https://legis.senado.leg.br/norma/551655/publicacao/34619772`, SHA-256 `21e1e68eeb01f7c1...`, zero 2017–2026 amendments in metadata).
IRPJ and CSLL carry the evidence the 2026 key already cited (builder B1).
-/

namespace BrGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global AmerCommon BrGlobal BrGlobal.Corporate

def irpjEv26 : String :=
  "; 2026: Lei 9.249/1995 art. 3 (15 % + 10 % adicional) and Lei 7.689/1988 art. 3 III (9 %) unchanged in the Planalto compiled texts (an archived copy 20.10.2026 and 3.10.2026; research br 8, 9, reviewer H2, A); LC 224/2025 art. 7 financial-sector CSLL rates (II-B 12 %, II-C 17.5 % from 1 Apr 2026) modelled on explicit flags; Lei 15.525/2026 local reinsurer art. 3 V not modelled"

/-- Lei 7.689/1988 art. 3 (LC 224/2025 art. 7, in effect from 1 Apr 2026 per art. 14 I "b":
"a partir do primeiro dia do quarto mês subsequente ao de sua publicação, em relação: ... b) aos arts. 7º e 9º";
DOU 26.12.2025 Edição extra; held Planalto copy wb20261019021555_lcp224.htm, SHA-256 9089eb69...;
and Lei 7.689/1988 compiled copy wb20261003221443_l7689.htm, SHA-256 7b4212b8...):
* II-A: 20 % (LC 105 art. 1 § 1 I)
* II-C "a": 17.5 % until 31 Dec 2027 (LC 105 art. 1 § 1 IV and capitalização:
  "17,5% (dezessete inteiros e cinco décimos por cento), até 31 de dezembro de 2027")
* I: 15 % (private insurance excl. local reinsurers, and LC 105 art. 1 § 1 II, III, V, VI, VII, IX, X)
* II-B "a": 12 % until 31 Dec 2027 (payment institutions Lei 12.865/2013 and LC 105 art. 1 § 1 VIII, XI, XII, XIII:
  "12% (doze por cento), até 31 de dezembro de 2027")
* III: 9 % (general). -/
def csllBp26Apr (co : Company) : Int :=
  if csllLc105I co then 2000
  else if csllArt3IIC co then 1750
  else if csllArt3I co then 1500
  else if csllArt3IIB co then 1200
  else 900

def csllStatute26Apr (co : Company) : String :=
  if csllLc105I co then
    "Lei 7.689/1988 art. 3 II-A (LC 224/2025 arts. 7, 14 I b, from 1 Apr 2026): 20 % for an entity expressly in LC 105 art. 1 § 1 I"
  else if csllArt3IIC co then
    "Lei 7.689/1988 art. 3 II-C a (LC 224/2025 arts. 7, 14 I b, from 1 Apr 2026 through 31 Dec 2027): 17.5 % for an expressly qualified LC 105 art. 1 § 1 IV or capitalização entity"
  else if csllArt3I co then
    "Lei 7.689/1988 art. 3 I (LC 224/2025 arts. 7, 14 I b, from 1 Apr 2026): 15 % for an expressly qualified art. 3 I entity; art. 3 V local reinsurers excluded from this asserted class"
  else if csllArt3IIB co then
    "Lei 7.689/1988 art. 3 II-B a (LC 224/2025 arts. 7, 14 I b, from 1 Apr 2026 through 31 Dec 2027): 12 % for an expressly qualified payment institution (Lei 12.865/2013) or LC 105 art. 1 § 1 VIII/XI/XII/XIII entity"
  else "Lei 7.689/1988 art. 3 III (9 %)" ++ irpjEv26

def whtRule26 (r : WhtRule) : WhtRule :=
  match r.kind with
  | .dividend => { r with rateBp := 1000, statute := "Lei 9.249/1995 art. 10 § 4 (Lei 15.270/2025, from 1.1.2026, its art. 8): 10 % on profits and dividends paid or remitted abroad (research br 10, reviewer H, A; builder B14)" }
  | .interest => { r with statute := r.statute ++ "; 2026: Lei 9.249/1995 art. 28 unchanged (held Planalto an archived copy 20.10.2026 copy wb20261020194523_l9249.htm, SHA-256 265cd7ba...)" }
  | .royalty => { r with statute := r.statute ++ "; 2026: MP 2.159-70/2001 art. 3º unchanged (EC 32/2001 art. 2º; Senado Legis norma/558979/publicacao/15796472, SHA-256 681ae4423d31d47e...)" }
  | .services => { r with statute := r.statute ++ "; 2026: Lei 9.779/1999 art. 7º (Lei 13.315/2016) / MP 2.159-70/2001 art. 3º unchanged (Senado Legis norma/551655/publicacao/34619772, SHA-256 21e1e68eeb01f7c1..., & norma/558979/publicacao/15796472)" }
  | _ => r

/-- Federal 2026 foreign-dividend withholding. Held official MJ copy of Lei 15.270/2025,
art. 3 inserting Lei 9.249/1995 art. 10 § 5º I, DOU 27 November 2025,
https://dspace.mj.gov.br/bitstream/1/16356/1/LEI_PR_2025_15270.html,
SHA-256 ed5d15afd498bffcd68aabab88337209247858ff0fee8f81e2207ed703a60c5d:
"Não ficarão sujeitos à incidência do imposto de renda na fonte ... os lucros e
dividendos: I - relativos a resultados apurados até o ano-calendário de 2025:
a) cuja distribuição tenha sido aprovada até 31 de dezembro de 2025; e
b) sejam exigíveis nos termos da legislação civil ou empresarial, desde que seu
pagamento, crédito, emprego ou entrega ocorra nos termos originalmente previstos
no ato de aprovação". Art. 8 produces effects from 1 January 2026.
The company flag asserts that every foreign dividend payment in this input line
meets all these result-year, approval, enforceability and original-terms facts.
A mixed eligible/ineligible payment line must not use this aggregate assertion. -/
def allForeignDividendsPriorApproved (co : Company) : Bool :=
  co.flags.contains "brAllForeignDividendsPriorApproved"

/-- ENG44 typed fact `documentationHeld` on `company` (default `true` when absent):
under Lei 9.249/1995 art. 10 § 5º I "a"–"b" (inserted by Lei 15.270/2025 art. 3º, effective
1 Jan 2026 per art. 8º), the prior-results exemption requires distribution approved by
31 Dec 2025 and paid "nos termos originalmente previstos no ato de aprovação".
If `documentationHeld` is explicitly `false`, the approval act is not held and the ordinary
10 % IRRF under art. 10 § 4º applies. -/
def companyDocumentationHeld (g : CanonGlobal) : Bool :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  match c.getObjVal? TaxKernel.K.«documentationHeld».name with
  | .ok (.bool b) => b
  | _ =>
    match g.raw.getObjVal? TaxKernel.K.«documentationHeld».name with
    | .ok (.bool b) => b
    | _ => true

/-- Per-payment ENG44 typed fact `documentationHeld` on `paymentsAbroad[i]` (Lei nº 9.249/1995
art. 10 § 5º I "a"–"b", inserted by Lei nº 15.270/2025 art. 3º, effective 1 Jan 2026 per art. 8º):
checks `paymentsAbroad[i].documentationHeld` first, then falls back to `companyDocumentationHeld`.
Explicit `false` on a payment removes that payment from the § 5º I prior-results exemption and
leaves the ordinary 10 % IRRF (art. 10 § 4º) ON. -/
def paymentDocumentationHeld (g : CanonGlobal) (idx : Nat) : Bool :=
  let rawArr :=
    match (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«paymentsAbroad».name with
    | .ok (.arr arr) => arr
    | _ =>
      match g.raw.getObjVal? TaxKernel.K.«paymentsAbroad».name with
      | .ok (.arr arr) => arr
      | _ => #[]
  match rawArr[idx]? with
  | some obj =>
    match obj.getObjVal? TaxKernel.K.«documentationHeld».name with
    | .ok (.bool b) => b
    | _ => companyDocumentationHeld g
  | none => companyDocumentationHeld g

def allForeignDividendsPriorApprovedFor (g : CanonGlobal) : Bool :=
  allForeignDividendsPriorApproved g.company &&
  (g.company.paymentsAbroad.zipIdx.all fun (p, i) =>
    p.kind != .dividend || paymentDocumentationHeld g i)

def whtRule26For (co : Company) (r : WhtRule) (docHeld : Bool := true) : WhtRule :=
  let selectedRule := whtRule26 r
  if r.kind == .dividend && allForeignDividendsPriorApproved co && docHeld then
    { selectedRule with rateBp := 0, statute := "Lei 9.249/1995 art. 10 § 5º I (Lei 15.270/2025, effects from 2026): foreign dividends from results through 2025, distribution approved by 31 December 2025, legally due and paid on originally approved terms; all payments in the line asserted" }
  else selectedRule

def wht26 : Wht := { wht with rules := wht.rules.map whtRule26 }

-- provenance: property (well-formedness of the parameter record)
theorem wht26_valid : TaxKernel.Global.Wht.wf wht26 = true := by decide

/-- Per-payment 2026 WHT charges supporting ENG44 `paymentsAbroad[i].documentationHeld`
(Lei nº 9.249/1995 art. 10 §§ 4º–5º I, Lei nº 15.270/2025 arts. 3º, 8º) and per-payment
`lowTaxJurisdiction` (Lei nº 9.779/1999 art. 8º, 25 % on non-dividend remittances). -/
def wht26Charges (g : CanonGlobal) : List Charge :=
  let base := whtFor g.company
  let wDoc := { base with rules := base.rules.map (fun r => whtRule26For g.company r true) }
  let wNoDoc := { base with rules := base.rules.map (fun r => whtRule26For g.company r false) }
  let wLowDoc := { wDoc with rules := wDoc.rules.map whtRuleLowTax }
  let wLowNoDoc := { wNoDoc with rules := wNoDoc.rules.map whtRuleLowTax }
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    let doc := paymentDocumentationHeld g i
    let low := paymentLowTax g i
    (if low then (if doc then wLowDoc else wLowNoDoc) else (if doc then wDoc else wNoDoc)).chargeOf p i

def citF26Version (apr : Bool) : Family :=
  let f := citFamilyFor wht26
  { f with run := fun a g p =>
      let bpOf := if apr then csllBp26Apr else csllBp
      let stOf := if apr then csllStatute26Apr else csllStatute
      let irpjAndCsll := (citFamilyFor wht26 bpOf stOf).run a { g with company := { g.company with paymentsAbroad := [] } } p
      let rawCharges :=
        if g.entity == .company then
          match irpjAndCsll with
          | irpj :: rest => irpj :: (wht26Charges g ++ rest)
          | [] => wht26Charges g
        else irpjAndCsll
      rawCharges.map fun ch =>
      if apr then
        if ch.tax == "IRPJ" then { ch with statute := ch.statute ++ irpjEv26 } else ch
      else
        if ch.tax == "CSLL" && (csllLc105I g.company || csllArt3IIC g.company || csllArt3I g.company || csllArt3IIB g.company) then
          { ch with statute := ch.statute ++ "; 2026-01-01 to 2026-03-31 (prior to LC 224/2025 art. 7 effect on 1 Apr 2026 per art. 14 I b)" }
        else if ch.tax == "IRPJ" || ch.tax == "CSLL" then { ch with statute := ch.statute ++ irpjEv26 }
        else ch }

/-- Dated 2026 IRPJ/CSLL/WHT family: Jan–Mar 2026 keeps Lei 14.183/2021 CSLL classes;
from 1 Apr 2026 (LC 224/2025 arts. 7, 14 I b; default 2026-07-01 when date omitted) applies II-B (12 %) and II-C (17.5 %). -/
def citF26 : Family := Family.withFamilyId (
  -- Lei 9.249/1995 arts. 3, 10 § 4º (Lei 15.270/2025 art. 8), art. 28; MP 2.159-70/2001 art. 3; Lei 9.779/1999 art. 7:
  -- citF26Version models both 1200 IRPJ/CSLL and 1300 non-resident withholding (matching 2025 corpFamily covers).
  Family.dated "1200 IRPJ" [.cit, .incomeOther]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), citF26Version false), ((TaxKernel.Global.CalDay.ymd 2026 4 1), citF26Version true)])) BrGlobal.FamilyIds.fam1200Irpj

def families : List Family := [citF26]

def unsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .dividend) then
    if allForeignDividendsPriorApprovedFor g then
      ["1200 Withholding tax (non-residents): art. 10 § 5º I prior-results exemption asserted for all foreign dividend payments; other § 5º recipient classes and the art. 10-A credit are not computed"]
    else
      ["1200 Withholding tax (non-residents): dividends at 10 % (Lei 9.249 art. 10 § 4); the § 5 exemptions (results to 2025 approved by 31.12.2025, foreign governments, sovereign funds, pension entities) and the art. 10-A credit are not applied"]
  else []

-- dividends of R$ 1 000 000 paid abroad: 100 000 in 2026 (2025: 0); interest, royalties, services as in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht26.amount { kind := .dividend, amount := 1000000 } == 100000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0
#guard wht26.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht26.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht26.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard families.length == 1
#guard csllBp26Apr {} == 900 && csllBp26Apr { flags := ["csllLc105I"] } == 2000 && csllBp26Apr { flags := ["csllArt3I"] } == 1500
#guard csllBp26Apr { flags := ["csllArt3IIC"] } == 1750 && csllBp26Apr { flags := ["csllArt3IIB"] } == 1200
-- ENG44 documentationHeld: explicit false blocks Lei 9.249/1995 art. 10 § 5º I exemption (10 % IRRF stays ON)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (whtRule26For { flags := ["brAllForeignDividendsPriorApproved"] } { kind := .dividend, rateBp := 0, statute := "" } true).rateBp == 0
#guard (whtRule26For { flags := ["brAllForeignDividendsPriorApproved"] } { kind := .dividend, rateBp := 0, statute := "" } false).rateBp == 1000
#guard (wht26Charges ({
  id := "g", entity := .company, household := { id := "g", year := 2026 },
  company := { flags := ["brAllForeignDividendsPriorApproved"],
               paymentsAbroad := [{ kind := .dividend, amount := 1000000 }, { kind := .dividend, amount := 500000 }] },
  raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad",
    Lean.Json.arr #[Lean.Json.mkObj [("documentationHeld", Lean.Json.bool true)],
                    Lean.Json.mkObj [("documentationHeld", Lean.Json.bool false)]])])] } : CanonGlobal)).map (·.gross) == [0, 50000]
-- Lei 9.779/1999 art. 8º (2026): per-payment lowTaxJurisdiction raises interest/royalty/qualified services to 25 %; dividends stay 10 % (Lei 9.249/1995 art. 10 § 4º)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wht26Charges ({
  id := "g", entity := .company, household := { id := "g", year := 2026 },
  company := { flags := ["qualifiedTechnicalServices"],
               paymentsAbroad := [{ kind := .interest, amount := 1000000 }, { kind := .royalty, amount := 1000000 }, { kind := .services, amount := 1000000 }, { kind := .dividend, amount := 1000000 }] },
  raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad",
    Lean.Json.arr #[Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool true)],
                    Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool false)],
                    Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool true)],
                    Lean.Json.mkObj [("lowTaxJurisdiction", Lean.Json.bool true)]])])] } : CanonGlobal)).map (·.gross) == [250000, 150000, 250000, 100000]

end BrGlobal.Y2026.Corporate
