import PyGlobal.Pit
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Paraguay 2025: IRE and withholding on non-residents (1200)

Source: Ley 6380/19 (DNIT text of the act as enacted; `world/.../py/src/l6380page.txt`): grade B.
* **art. 21**: "La tasa del IRE será del 10% (diez por ciento), sobre la renta neta".
* Dividends (IDU, art. 43): "15% (quince por ciento) cuando el perceptor … sea … no residente".
* **art. 76** (INR): "La tasa del INR será del 15% (quince por ciento)" on the net income the act presumes for each
  kind of payment. Arts.75(1)(a),76 were read in the held official DNIT text: qualifying unrelated foreign-entity credit has a30% presumed net share; ordinary personal services use the70% base under art.75(4); other category branches remain uncomputed.
-/

namespace PyGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon PyGlobal

/-- Ley6380/2019 art18: "Las pérdidas de ejercicios anteriores podrán compensarse en forma anual
hasta el importe que represente el 20% (veinte por ciento) de la renta neta de futuros ejercicios fiscales."
The loss must arise during IRE application and be within "los próximos ejercicios hasta un máximo de cinco,
contados en forma consecutiva e ininterrumpida". Fixed provision for2025/2026.
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19 , fetched2026-11-26,
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
The annual cap applies directly to lossesForward, the supplied unused fiscal loss balance.
The model does not reconstruct loss vintages or expiration; the five-period limit remains a stated coverage gap. -/
def regime : CorpRegime :=
  { name := "Impuesto a la Renta Empresarial (IRE)", sched := Schedule.flat 1000,
    lossFull := 0, lossExcessBp := 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Ley 6380/19 art. 21 (10 %)"

/-- Primary national rule for2025/2026, Ley6380/2019 (25September2019) art75(4):
"El70% (setenta por ciento) sobre el monto del importe bruto de la realización de servicios personales,
profesionales o no"; art76: "La tasa del INR será del15% (quince por ciento)".
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19, read2026-11-26,
HTML SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Decreto3181/2019 Annex10: "excluido del IVA"; gross includes tax borne for the recipient.
Existing toCompany=false selects a natural recipient's ordinary personal services. Special digital,
transport and performing-art categories are not represented by this generic service kind.
The effective rate1050bp is70% times15%; no annual indexed amount. -/
def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1500, statute := "Ley 6380/19 art. 43 2 (IDU 15 %, non-resident)" }, { kind := .interest, toCompany := some true, rateBp := 450, statute := "Ley6380/2019 arts75(1)(a),76: ordinary unrelated foreign-entity credit;30% presumed net income at15% INR =4.5% of gross excluding IVA" }, { kind := .interest, toCompany := some false, rateBp := 1500, statute := "Ley6380/2019 arts75(7),76: ordinary direct credit from an individual,100% residual base at15% INR; qualifying securities and exemptions not inferred" }, { kind := .royalty, rateBp := 1500, statute := "Ley 6380/19 art. 76 (INR 15 %; presumed base not applied)" }, { kind := .services, toCompany := some false, rateBp := 1050, statute := "Ley6380/2019 arts75(4),76: ordinary personal services,70% presumed net income at15% INR =10.5% of gross before withholding, excluding IVA" }, { kind := .services, rateBp := 1500, statute := "Ley6380/2019 arts75(7),76: ordinary company services,100% residual base at15% INR; special service categories not inferred" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- National fixed provisions for2025/2026.
Ley6380/2019 (25September2019), art75(1): "El30% (treinta por ciento) ... del importe bruto";
art75(1)(a): "Los intereses o comisiones por préstamos u operaciones de crédito realizados por
entidades públicas o privadas y organismos multilaterales de crédito, radicados en el exterior,
siempre que no sean operaciones entre empresas o entidades vinculadas".
Art75(6): "El100% (cien por ciento) ... pagados a socios, accionistas, casa matriz, empresas
o entidades vinculadas, excluidos los conceptos mencionados ... precedentes".
Art76: "La tasa del INR será del15% (quince por ciento)". Thus ordinary entity credit450bp;
related credit1500bp. Decreto3181/2019 Annex10: "excluido del IVA"; gross includes withholding.
Official https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19,
held current HTML SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
DNIT binding consultation, January-June2021 catalogue, official PDF SHA256
17d0ce053999ec3981a58ab3e5e4d0213f7af92aa1c5448273a4089d56847004, read2026-11-27:
"supeditada a la concurrencia del factor de vinculación ... y no al objeto social de estos,
ni al destino de los préstamos". Full URL, quotes and conditions: owners/PY/CREDIT_REVIEW.md.
Existing paymentsAbroad[] relatedParty/headOffice flags: absent/false means no under the registered
input convention; true selects related treatment. Generic stakeBp is not voting control and does
not determine relation. Invalid supplied flags do not establish the ordinary condition.
The older whole-company qualifiedExternalCredit flag is no longer needed and cannot override
explicit payment-level relation. Paraguay-source/nonresident/no-PE ordinary-credit scope is supplied
by this payment route; instruments, exemptions, commissions and net-contract gross-up need facts. -/
def relationFlag (j : Lean.Json) (key : String) : Option Bool :=
  match j.getObjVal? key with
  | .error _ => some false
  | .ok (.bool b) => some b
  | .ok _ => none

def creditLinked (j : Lean.Json) : Option Bool :=
  let related := relationFlag j "relatedParty"
  let office := relationFlag j "headOffice"
  if related == some true || office == some true then some true
  else if related == some false && office == some false then some false
  else none

/-- Ley 6380/2019 art. 76: INR rate 15 % (basis points), applied by art. 75.6 to 100 % of the gross amount. -/
def inrRelatedRateBp : Nat := 1500
def relatedWht : Wht :=
  { wht with rules := wht.rules.map (fun r =>
      if r.kind == .interest && r.toCompany == some true then
        { r with rateBp := inrRelatedRateBp, statute := "Ley6380/2019 arts75(6),76: stated related-company or head-office credit;100% gross base at15% INR, excluding IVA" }
      else r) }

-- provenance: property (well-formedness of the parameter record)
theorem relatedWht_valid : TaxKernel.Global.Wht.wf relatedWht = true := by decide

def paymentJson (g : CanonGlobal) : Array Lean.Json :=
  arrField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null) "paymentsAbroad"

def creditCharges (g : CanonGlobal) : List Charge :=
  let js := paymentJson g
  g.company.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
    if p.kind != .interest || !p.toCompany then some (wht.chargeOf p i) else
    match creditLinked (js.getD i Lean.Json.null) with
    | some true => some (relatedWht.chargeOf p i)
    | some false => some (wht.chargeOf p i)
    | none => if p.amount > 0 then none else some (wht.chargeOf p i)

def creditNotes (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest && p.amount > 0))
    "INR interest: ordinary direct credit, gross excluding IVA and including withholding; foreign nonresident recipient without a Paraguay PE is input scope. For company creditors, relatedParty/headOffice absent or false means unrelated under the registered input convention; true retains15%. Relation/control is not reconstructed from stakeBp. Securities, special exemptions, commissions and net-contract gross-up are not inferred; qualifiedExternalCredit is no longer required and cannot override a stated relation." ++
  (if g.entity != .company then [] else
    g.company.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
      if p.kind == .interest && p.toCompany && p.amount > 0 && creditLinked ((paymentJson g).getD i Lean.Json.null) == none then
        some s!"INR interest payment {i+1}: not computed; relatedParty/headOffice must be boolean when supplied; neither unrelated nor related treatment is established."
      else none)

def citF : Family :=
  let standard := corpFamily "1200 Impuesto a la Renta Empresarial (IRE)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])
  { standard with run := fun _ g _ =>
      if g.entity == .company then
        [regime.citCharge g.company (if g.company.lossesForward > 0 then citStatute ++ "; Ley6380/2019 art18: fiscal losses, annual20%cap; five-period vintage eligibility not reconstructed" else citStatute)] ++ creditCharges g
      else [] }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def serviceNotes (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services))
    "INR services: generic services represent ordinary services, with personal services selected by toCompany=false. Paraguay source and nonresident status are input scope; gross amount excludes IVA and includes withholding. Special digital, transport, performing-art and other art75(1) categories, diplomatic exemption, PE/source facts, and net-contract gross-up are not represented."

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  serviceNotes g ++ creditNotes g ++
  when (g.entity == .company) "interest limitation and participation exemptions not modelled: profit before loss offset = profit + add-backs − exempt income"
  ++ when (g.entity == .company && g.company.lossesForward > 0) "lossesForward offset capped at20% of current net income (Ley6380 art18); supplied amount is unused fiscal loss balance, five-period vintage eligibility and future balance not reconstructed"
  ++ when (g.entity == .company) "IRE SIMPLE / RESIMPLE regimes not modelled; category-specific INR coverage is stated beside each payment rule."
  ++ when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest || p.kind == .royalty || p.kind == .services || p.kind == .dividend)) "payments abroad of a kind without a rule read get no withholding"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 100000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 150000
#guard wht.amount { kind := .interest, amount := 1000000 } == 45000
#guard relatedWht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .interest, amount := 1000000, toCompany := false } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000, toCompany := false } == 105000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000, lossesForward := 1000000 } == 80000
#guard regime.citTax { profit := 1000000, lossesForward := 10000 } == 99000
#guard regime.citTax { profit := 1000000, lossesForward := 0 } == 100000

end PyGlobal.Corporate
