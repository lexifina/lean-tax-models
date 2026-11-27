import BrGlobal.Model

/-!
# Brazil 2026: IRPJ, CSLL and the withholding on payments abroad (1200)

Research br 10 (B; dividend parameter A): Lei 15.270/2025 (26.11.2025, DOU 27.11.2025; MJ copy of the DOU text,
research/src/br/lei15270_mj.html) gives Lei 9.249/1995 art. 10 a § 4: profits and dividends paid or remitted abroad bear
IRRF at 10 % from 1.1.2026 (its art. 8). § 5 exempts results up to 2025 whose distribution was approved by 31.12.2025,
foreign governments (reciprocity), sovereign funds and foreign pension entities, and art. 10-A gives a credit where the
company's rate plus 10 % exceeds the nominal IRPJ + CSLL rates: none of these is an input, so they are listed, not
applied. The other withholding rates (interest, royalties 15 %, services 25 %) were not re-read: kept as 2025, citing that. IRPJ and CSLL carry the evidence the 2026 key already cited.
-/

namespace BrGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global AmerCommon BrGlobal BrGlobal.Corporate

def irpjEv26 : String :=
  "; 2026: Lei 9.249/1995 art. 3 (15 % + 10 % adicional) and Lei 7.689/1988 art. 3 III (9 %) unchanged in the Planalto compiled texts (copy of 20.10.2026 and 3.10.2026); Lei 15.525/2026 and LC 224/2025 change only reinsurer and financial-sector rules (not modelled)"

def whtRule26 (r : WhtRule) : WhtRule :=
  match r.kind with
  | .dividend => { r with rateBp := 1000, statute := "Lei 9.249/1995 art. 10 § 4 (Lei 15.270/2025, from 1.1.2026, its art. 8): 10 % on profits and dividends paid or remitted abroad (A)" }
  | _ => { r with statute := r.statute ++ "; 2026: not re-read (B)" }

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

def whtRule26For (co : Company) (r : WhtRule) : WhtRule :=
  let selectedRule := whtRule26 r
  if r.kind == .dividend && allForeignDividendsPriorApproved co then
    { selectedRule with rateBp := 0, statute := "Lei 9.249/1995 art. 10 § 5º I (Lei 15.270/2025, effects from 2026): foreign dividends from results through 2025, distribution approved by 31 December 2025, legally due and paid on originally approved terms; all payments in the line asserted" }
  else selectedRule

def wht26 : Wht := { wht with rules := wht.rules.map whtRule26 }

def citF26 : Family :=
  let f := citFamilyFor wht26
  { f with run := fun a g p =>
      let selected := { (whtFor g.company) with rules := (whtFor g.company).rules.map (whtRule26For g.company) }
      ((citFamilyFor selected).run a g p).map fun ch =>
      if ch.tax == "CSLL" && csllLc105I g.company then
        { ch with statute := ch.statute ++ "; 2026: LC 224/2025 arts. 7, 14 preserves art. 3 II-A at 20 % from 1 Apr 2026" }
      else if ch.tax == "CSLL" && csllArt3I g.company then
        { ch with statute := ch.statute ++ "; 2026: LC 224/2025 arts. 7, 14 keeps art. 3 I at 15 % from 1 Apr 2026; art. 3 V local reinsurers excluded from this asserted class" }
      else if ch.tax == "IRPJ" || ch.tax == "CSLL" then { ch with statute := ch.statute ++ irpjEv26 }
      else ch }

def families : List Family := [citF26]

def unsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .dividend) then
    if allForeignDividendsPriorApproved g.company then
      ["1200 Withholding tax (non-residents): art. 10 § 5º I prior-results exemption asserted for all foreign dividend payments; other § 5º recipient classes and the art. 10-A credit are not computed"]
    else
      ["1200 Withholding tax (non-residents): dividends at 10 % (Lei 9.249 art. 10 § 4); the § 5 exemptions (results to 2025 approved by 31.12.2025, foreign governments, sovereign funds, pension entities) and the art. 10-A credit are not applied"]
  else []

-- dividends of R$ 1 000 000 paid abroad: 100 000 in 2026 (2025: 0); interest, royalties, services as in 2025
#guard wht26.amount { kind := .dividend, amount := 1000000 } == 100000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0
#guard wht26.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht26.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht26.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard families.length == 1

end BrGlobal.Y2026.Corporate
