import R4Common
import TaxKernel.WellFormed

/-!
# Guinea-Bissau 2026: contribuição industrial (1200), added 1 Dec 2026 (rate cross-check, rc)

The 2025 model booked no company tax (its note: the charging provisions were incomplete for 2025/2026). Sources:
* Código da Contribuição Industrial (Decreto n.º 39/83, de 30 de Dezembro), the official DGCI consolidation "atualizado
  até 1 de fevereiro de 2022" (Lei n.º 1/2022 and the LGT), Ministério da Economia e Finanças, Kontaktu
  (https://kontaktu.mef.gw/legislation?sel_comm_tag=Ato%20Normativo):
  * art. 49.º n.º 1 (redação do art. 14.º da Lei n.º 8/2020): "A taxa da Contribuição Industrial é fixada em 25%";
  * art. 49.º n.º 3 (redação do art. 8.º da Lei n.º 1/2022): "O montante do imposto a pagar nos termos do número anterior
    (1) não será inferior a 1% do volume anual de negócios";
  * art. 49.º-A n.ºs 1-2 (redação do art. 9.º da Lei n.º 1/2021): "A taxa da derrama ... é de 2%", which "recai sobre o
    lucro tributável e não isento da Contribuição Industrial", liquidated by the taxpayer on modelo 2 or 3 (n.º 3);
  * art. 35.º a): the losses of the three preceding years are deducted (the input `lossesForward` is one total).
* Lei do Orçamento Geral do Estado para 2026 (Ministério das Finanças, Dezembro de 2025) art. 15.º only adds art. 49.º-B
  (autonomous taxation of undocumented and representation expenses); arts. 49.º and 49.º-A are unchanged in 2026.
* IMF, Guinea-Bissau: Selected Issues (2025, domestic revenue mobilization): "CIT (corporate income tax, locally
  'industrial contribution'): 25 percent (within WAEMU band of 25-30 percent)".
Not modelled: Group B presumed profit (art. 11 (3)), the three-year vintage limit on losses, exemptions and investment
reliefs (arts. 7-10-B), autonomous taxation (art. 49.º n.º 2, art. 49.º-B) and advance payments.
-/

namespace GwGlobal.Y2026.Ci
open TaxKernel TaxKernel.Global

def ciR : CorpRegime := { name := "Contribuição Industrial", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem ciR_valid : TaxKernel.Global.CorpRegime.wf ciR = true := by decide

/-- CCI art. 49.º n.º 3: the tax is not below 1 % of the annual turnover. -/
def ciMin : R4.MinTax := { bp := 100 }

/-- CCI art. 49.º-A n.º 1: derrama 2 % of the taxable profit. -/
def derramaBp : Int := 200

def derramaBase (co : Company) : Int := pos (R4.taxableStep ciR 1 co)
def derramaOf (co : Company) : Int := divR .down (derramaBp * derramaBase co) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax ciR ciMin { profit := 1000000, turnover := 10000000, lossesForward := 0 } 1 == 250000
#guard R4.corpTax ciR ciMin { profit := 100000, turnover := 100000000, lossesForward := 0 } 1 == 1000000
#guard R4.corpTax ciR ciMin { profit := 0, turnover := 100000000, lossesForward := 0 } 1 == 1000000
#guard derramaOf { profit := 1000000, turnover := 10000000, lossesForward := 0 } == 20000
#guard derramaOf { profit := 0, turnover := 10000000, lossesForward := 0 } == 0

def ciStatute : String :=
  "Código da Contribuição Industrial art. 49.º n.º 1 (25 %, Lei 8/2020 art. 14.º) and n.º 3 (not below 1 % of the annual turnover, Lei 1/2022 art. 8.º), art. 35.º a) losses of the three preceding years; official DGCI consolidation to 1 Feb 2022 (kontaktu.mef.gw); 2026: OGE 2026 art. 15.º adds only art. 49.º-B; IMF Selected Issues 2025: CIT 25 %"

def derramaStatute : String :=
  "Código da Contribuição Industrial art. 49.º-A n.ºs 1-3 (Lei 1/2021 art. 9.º): derrama 2 % of the taxable profit not exempt from the contribuição industrial, self-assessed on modelo 2/3; unchanged by the OGE 2026"

def family : Family :=
  { name := "1200 Contribuição Industrial (2026)", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [R4.citCharge ciR ciMin g.company ciStatute (step := 1)] ++
      (if derramaOf g.company <= 0 then [] else
        [charge .cit "Derrama (2 % do lucro tributável)" (derramaBase g.company) id (fun _ => derramaOf g.company)
          (level := .local) (statute := derramaStatute)]) }

end GwGlobal.Y2026.Ci
