import HnGlobal.Pit
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Honduras 2025: impuesto sobre la renta de personas jurídicas (1200)

Source: LISR consolidated by SAR (07-2025; `world/.../hn/src/lisr.txt`).
* **art. 22**: personas jurídicas 25 %. **art. 53**: non-residents: 4) profits of branches 10 %, 5) "Rentas,
  utilidades, dividendos …" 10 %, 3) compensation for services 25 %, 1) rents 25 %.
* Decreto278-2013 art15, replacing Decreto51-2003 art22:5% solidarity contribution aboveHNL1million from2014; export/tourism special regimes excluded. Gross-income minimum remains outside this change.

**Pass 8 (2026-11-21), withholding on payments abroad:** LISR art. 5 (the consolidation's "Artículo 53" is art. 5 with footnote 3): non-residents pay on gross Honduran-source income: 25 % on services (num. 3), 10 % on dividends (num. 5), 25 % on royalties (num. 6), 10 % on interest (num. 7); art. 50: the payer withholds. Grade A.
-/

namespace HnGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon HnGlobal

def regime : CorpRegime :=
  { name := "Impuesto sobre la renta (personas jurídicas)", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "LISR art. 22 (25 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1000, statute := "LISR (Decreto-Ley 25, SAR consolidation to Acuerdo SAR 07-2025) art. 5 num. 5): dividendos 10 %" }, { kind := .services, rateBp := 2500, statute := "LISR (Decreto-Ley 25, SAR consolidation to Acuerdo SAR 07-2025) art. 5 num. 3): compensación por servicios prestados dentro o fuera del territorio 25 %" }, { kind := .interest, rateBp := 1000, statute := "LISR (Decreto-Ley 25, SAR consolidation to Acuerdo SAR 07-2025) art. 5 num. 7): intereses 10 %" }, { kind := .royalty, rateBp := 2500, statute := "LISR (Decreto-Ley 25, SAR consolidation to Acuerdo SAR 07-2025) art. 5 num. 6): regalías por patentes, marcas, derechos de autor 25 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

-- Decreto 278-2013 art. 15: «Cinco Por Ciento (5%)», basis points.
def solidarityRateBp : Int := 500
-- Decreto 278-2013 art. 15: «Un Millón de Lempiras (L1,000,000.00)».
def solidarityThreshold : Int := 1000000

/-- Decreto278-2013 art15, Decreto51-2003 art22:5% aboveHNL1million, from2014. -/
def solidarity (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.flags.contains "solidarityExempt" then [] else
  let base := pos (regime.taxableProfit g.company - solidarityThreshold)
  [flatCharge .cit "Aportación solidaria" (divR .down (solidarityRateBp * base) BP)
    (base := base)
    (statute := "Decreto 278-2013 art. 15, replacing Decreto 51-2003 art. 22: 5 % on taxable net income above HNL 1000000 from fiscal 2014 onward; special export/tourism regimes excluded; nondeductible")]

/-- LISR art. 12(e), SAR consolidation through SAR-007-2025, national 2025/2026:
"Los intereses de los capitales invertidos o prestados en las empresas mercantiles,
por los dueños o sus parientes, socios o accionistas" are not deductible.
Held official copy: world/B12-latin-america/hn/src/lisr_consolidado_sar07_2025.pdf.
`company.hnOwnerLoanInterest` is that interest already deducted in `profit`
and not yet included in `addBacks`; unrelated productive debt remains under art. 11(c).
The August 2026 SAR code-103 guide pp. 26-27 restricts third-party interest
expenses to unrelated companies. This local input applies to both rule years. -/
def ownerLoanAdjusted (g : CanonGlobal) : CanonGlobal :=
  if g.entity != .company then g else
  let amount := pos (intField (g.raw.getObjValD TaxKernel.K.«company».name) TaxKernel.K.«hnOwnerLoanInterest».name)
  { g with company := { g.company with addBacks := g.company.addBacks + amount } }

def citF : Family :=
  let base := corpFamily "1200 Impuesto sobre la renta (personas jurídicas)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])
  { base with run := fun a g p =>
      let adjusted := ownerLoanAdjusted g -- LISR art. 12(e): same taxable net income for ISR and solidarity.
      base.run a adjusted p ++ solidarity adjusted }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

/-- LISR arts. 12(e), 11(c): owner-interest input conditions, both rule years. -/
def ownerLoanNotes (g : CanonGlobal) : List String :=
  when (g.entity == .company) "LISR art. 12(e): hnOwnerLoanInterest is interest from owners, their relatives, partners or shareholders already deducted in profit and not yet in addBacks; art. 11(c) productive-debt eligibility and other interest restrictions need separate facts"
  ++ when (g.entity == .company && g.company.interestExpense > 0 &&
      !(match (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«hnOwnerLoanInterest».name with
        | .ok .null => false | .ok _ => true | .error _ => false))
      "LISR art. 12(e): lender identity is not provided; supply hnOwnerLoanInterest (zero for no unadded owner-class interest) or include nondeductible interest in addBacks"

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  ownerLoanNotes g
  ++ when (g.entity == .company) "gross-income minimum not modelled; solidarityExempt flag asserts a qualifying statutory special export/tourism regime; the solidarity contribution otherwise uses ISR taxable net income"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "LISR art. 5: interest paid to a related party is taxed as a dividend (also 10 %); num. 9 (10 % software and telecoms) and num. 13 (10 % other operating income) not distinguished from services"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 100000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .interest, amount := 1000000 } == 100000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 250000

end HnGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/sar_decreto51-2003_equidad.txt: "juridicas domiciliadas en el pais, de acuerdo a las disposiciones siguientes: a) Las personas juridicas pagardn una tarifa de veinticinco por ciento (25%) sobre el total de la renta neta gra", quoted): 25 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 250,000 / 2,500,000
#guard HnGlobal.Corporate.regime.citTax { profit := 1000000, turnover := 0 } == 250000
#guard HnGlobal.Corporate.regime.citTax { profit := 10000000, turnover := 0 } == 2500000
-- B3 statute tests: end
