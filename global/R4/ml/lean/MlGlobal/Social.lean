import MlGlobal.MineProfit

/-! # ML 2025: Social (P3-P7; generated from specs/pkgs/ml.json)

Contribution forfaitaire à la charge des employeurs (3,5 %) (CGI art. 159-160 (consolidation 2017; later finance laws not held, flagged)): art. 160: 3,5 % of gross remuneration including benefits in kind, payable by all individuals and companies paying wages.

Taxe de formation professionnelle (2 %) (CGI art. 183-184 (consolidation 2017, flagged)): art. 184: 2 % of gross remuneration paid by persons liable to IS, BIC or agricultural profits tax.

Taxe-emploi jeunes (2 %) (CGI art. 185-A, 185-B (loi n° 2008-020; consolidation 2017, flagged)): art. 185-B: 2 % of gross remuneration paid by persons liable to IS, BIC or BA and subject to the contribution forfaitaire.

INPS / AMO employer contributions (family 8 %, AMO 3,5 %, work accidents 1 %, old age 3,4 %, invalidity-death 2 %) (Code de prévoyance sociale, art. 187 (wage base); INPS, Guide du cotisant, p. 3: « varie selon les branches d’activités ». CLEISS, Mali, 1 January 2025: « de 1 à 4 % […] suivant les risques encourus ». The calculation uses the minimum 1% for work injury; the employer’s actual risk rate is not determined.): Guide: 'Les prestations familiales 8 % ; L'assurance maladie obligatoire : part de l'employeur 3,50 %, part du salarié 3,06 % ; Les accidents du travail ... 1 % à 4 % ; Assurance vieillesse : part de l'employeur 3,4 %, part du salarié 3,6 % ; L'invalidité et le décès 2 %'; base: 'l'ensemble des rémunérations du salarié' (art. 187). -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

def cfe : Family :=
  R4.payrollFamily .payroll "Contribution forfaitaire à la charge des employeurs (3,5 %)" 350 "CGI art. 159-160 (consolidation 2017; later finance laws not held, flagged)" (level := .central)

def cfeT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((cfe.run [] cfeT []).map (·.due)) == [35000]

private def researchPayrollTreatment (input : CanonGlobal) : Except String Bool := do
  if input.entity != .company || input.company.payroll ≤ 0 then return false
  let firm := (propVal input.raw "company").getD Lean.Json.null
  let some title := propVal firm "miningPermit" | return false
  if strField title "kind" != "research" then return false
  let scope := strField title "payrollScope"
  if scope == "outsideTitle" then return false
  let some first := (propVal title "heldFrom").bind MineProfit.dayKey? | throw "missing or invalid start of title holding"
  let some last := (propVal title "heldThrough").bind MineProfit.dayKey? | throw "missing or invalid end of title holding"
  if last < first then throw "title holding dates are reversed"
  let year := ((propVal input.raw "year").bind fun value => value.getNat?.toOption).getD input.year
  let start := year * 10000 + 101
  let finish := year * 10000 + 1231
  if last < start || finish < first then return false
  if strField title "governingCode" != "2023-040" || first < 20230901 then throw "applicable research title regime not established"
  if first > start || last < finish then throw "payroll during the holding period not separately valued"
  if scope != "holderResearchOnly" then throw "holder's own research payroll not isolated from other payroll"
  let sectors := (companySectors input).getD []
  if !sectors.isEmpty && !sectors.contains "mining" then throw "declared activities do not identify the research operation"
  return true

private def researchPayrollFamily (ordinary : Family) : Family :=
  { ordinary with run := fun args input pit =>
      match researchPayrollTreatment input with
      | .ok false => ordinary.run args input pit
      | _ => [] }

def tfp : Family :=
  researchPayrollFamily (R4.payrollFamily .payroll "Taxe de formation professionnelle (2 %)" 200 "CGI art. 183-184 (consolidation 2017, flagged)" (level := .central))

def tfpT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((tfp.run [] tfpT []).map (·.due)) == [20000]

def tej : Family :=
  researchPayrollFamily (R4.payrollFamily .payroll "Taxe-emploi jeunes (2 %)" 200 "CGI art. 185-A, 185-B (loi n° 2008-020; consolidation 2017, flagged)" (level := .central))

def tejT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((tej.run [] tejT []).map (·.due)) == [20000]

def inps : Family :=
  R4.payrollCapFamily .sscEmployer "INPS / AMO employer contributions (family 8 %, AMO 3,5 %, work accidents 1 %, old age 3,4 %, invalidity-death 2 %)" 1790 (-1) "Code de prévoyance sociale, art. 187 (wage base); INPS, Guide du cotisant, p. 3: « varie selon les branches d’activités ». CLEISS, Mali, 1 January 2025: « de 1 à 4 % […] suivant les risques encourus ». The calculation uses the minimum 1% for work injury; the employer’s actual risk rate is not determined." (level := .social)

def inpsT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((inps.run [] inpsT []).map (·.due)) == [179000]

def socialNotes (g : CanonGlobal) : List String :=
  match researchPayrollTreatment g with
  | .error reason => ["Code minier, arts. 50–53 et 218: TFP and TEJ not computed: " ++ reason]
  | .ok _ => []

end MlGlobal
