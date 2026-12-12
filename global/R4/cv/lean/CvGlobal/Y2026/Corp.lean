import CvGlobal.Model
import TaxKernel.WellFormed

/-!
# Cabo Verde 2026: IRPC and non-resident withholding (1200), transfer tax on immovables (4400), builder B14

Research (reviewer R13, PwC Cabo Verde reviewed 29.5.2026, B):
* cv 7: the State Budget 2026 (Lei n.º 69/X/2025 of 31.12.2025) reduced the general IRPC rate to 20 % (previously 21 %;
  the 2025 model charges 22 % from the 2020 republication: a 2025 doubt listed in FIXES_2025.md, not changed here).
  The 2 % fire-brigade surcharge in Praia and Mindelo (20.40 %) needs the municipality: listed, not computed.
* cv 8: non-residents without a PE bear final withholding at the category rates of the 2025 model (interest 20 %,
  royalties 20 %, services 15 %, dividends 10 %): kept, citing that.
* cv 3: the IUP (Lei 79/V/98) is repealed from 1.1.2026; transfers of immovables bear the municipal ITI (Código do ITI,
  Lei n.º 54/X/2025 of 6.6.2025, in force 1.1.2026) on the acquirer at 1 % of the taxable value (the property's
  valuation plus any declared amount not included in it: the higher of price and assessed value here); 3 % where the
  seller or buyer has a privileged tax regime, and the exemptions, are not inputs: listed.
-/

namespace CvGlobal.Y2026.Corp
open TaxKernel TaxKernel.Global

def citR26 : CorpRegime := { citR with sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR26_valid : TaxKernel.Global.CorpRegime.wf citR26 = true := by decide

def citStatute26 : String :=
  "Código do IRPC art. 84.º n.º 1 as amended by Lei n.º 69/X/2025 (Orçamento do Estado 2026, 31.12.2025): 20 % for residents and PEs (PwC Cabo Verde reviewed 29.5.2026; research cv 7, reviewer R13, B; builder B14)"

def whtEv26 : String :=
  "; 2026: PwC Cabo Verde (reviewed 29.5.2026): non-residents without a PE bear final WHT at the category rates as in 2025 (research cv 8, reviewer R13, B; builder B14)"

def whtR26 : Wht := { whtR with rules := whtR.rules.map fun r => { r with statute := r.statute ++ whtEv26 } }

-- provenance: property (well-formedness of the parameter record)
theorem whtR26_valid : TaxKernel.Global.Wht.wf whtR26 = true := by decide

def corporate26 : Family :=
  { corporate with
    run := fun _ g _ => if g.entity != .company then [] else
      [R4.citCharge citR26 minT g.company citStatute26 (step := 1)] ++ whtR26.charges g.company }

def corpFamilies : List Family := [corporate26]

def itiName : String := "Imposto sobre a Transmissão de Imóveis (ITI, 1 %, on the acquirer)"

def iti26 : Family :=
  { R4.transferDutyFamily itiName 100 [.home, .realEstate, .land]
      "Official BO I46 of6June2025 actualLei54/X/2025 promulgated30May, law4 effective1Jan2026; AnnexCodeITI11(1)ordinary1%,11(2)privilegedregime3%withoutrelief. Ordinaryacquirer/price-assessmentbase interpretation retained, exceptionsnotcomputed. Source Y26/work/y26b/sources/CV_ITI159.pdf.txt; PDF parser printedflate-image warnings, operative text11 and law4 readable; image completeness not certified."
      (level := .local) with
    name := "4400 Imposto Único sobre o Património (IUP) on onerous transfers of immovable property (3 %, on the acquirer)" }

/-- Yearly property tax from 1 January 2026 (2 Dec 2026). Código do IPI, annexed to Lei n.º 55/X/2025 de 6 de junho
(Boletim Oficial I Série n.º 46, 6.6.2025; boe.incv.cv act 85811): art. 1.º «O Imposto Sobre a Propriedade de Imóveis
(IPI) incide sobre o valor tributável dos prédios rústicos, urbanos e mistos, situados no território de cada
município»; art. 8.º n.º 1 «O imposto é devido pelo proprietário do prédio a 31 de dezembro do ano a que o mesmo
respeite»; art. 28.º «A taxa do imposto sobre a propriedade de imóveis é fixada em 0,1%». The base here is the
holding's assessed (matrix) value, else its market value. Not applied: the art. 11.º exemptions (families in levels 1
and 2 of the Cadastro Social Único, rustic property used only for farming, national monuments), the art. 23.º rule
for building land, the art. 24.º surcharges on vacant or ruined buildings and the five-year cap of the approving law
(art. 4.º: no more than 10 % above the tax of the year before). -/
def ipi26 : Family :=
  R4.propertyValueFamily "Imposto sobre a Propriedade de Imóveis (IPI, 0,1 %)" 10 [.home, .realEstate, .land]
    "Código do IPI (Lei n.º 55/X/2025 de 6 de junho, in force 1.1.2026) arts. 1.º, 8.º n.º 1, 28.º: 0,1 % of the taxable value, owner on 31 December; art. 11.º exemptions, art. 23.º building land and art. 24.º surcharges not applied"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ipi26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 20000000 }] } []).map (·.due)) == [20000]

def transferFamilies : List Family := [iti26, ipi26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.entity != .company then [] else
    ((corporateNotes g).filter fun s => !(s.startsWith "the CIRPC was amended by" || s.startsWith "the 2022 and 2023 amending laws"))
    ++ ["IRPC: the 2 % fire-brigade surcharge on the tax in Praia and Mindelo (20.40 %) is not computed (the municipality is not an input)"])
  ++ (if g.purchases.isEmpty then [] else
    ["ITI: the 3 % rate where the seller or buyer has a privileged tax regime, and the exemptions (credit institutions acquiring in payment or enforcement, insolvency acquisitions), are not applied"])

-- IRPC on 1 000 000: 200 000 in 2026 (2025: 210 000, CV 2025-FIX-B17; before the fix the 2025 model charged 220 000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR26 minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 200000
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 210000
-- withholding unchanged
#guard whtR26.amount { kind := .dividend, amount := 1000000 } == 100000
#guard whtR26.amount { kind := .interest, amount := 1000000 } == 200000
#guard whtR26.amount { kind := .services, amount := 1000000 } == 150000
-- ITI 1 % of a 1 000 000 home (IUP 2025: 30 000); the higher of price and assessed value
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((iti26.run [] iupTransmissaoT []).map (·.due)) == [10000]
#guard ((iupTransmissao.run [] iupTransmissaoT []).map (·.due)) == [30000]
#guard ((iti26.run [] { iupTransmissaoT with purchases := [{ kind := .home, price := 1000000, assessed := 1500000 }] } []).map (·.due)) == [15000]
#guard iti26.name == iupTransmissao.name

end CvGlobal.Y2026.Corp
