import HtGlobal.Pit
import TaxKernel.WellFormed

/-!
# Haiti: TCA on standard-rated household consumption, fiscal keys 2025 and 2026

Décret du 19 décembre 2022 portant Code fiscal, Le Moniteur spécial no 3,
20 janvier 2023, arts. 175-186; art. 653: « Le présent Décret entre en vigueur
au 1er octobre 2024. » National tax. Official held copy:
https://www.mef.gouv.ht/storage/app/uploads/public/64b/6f8/bdb/64b6f8bdb0581583070335.pdf
owners/HT/sources/code_fiscal_2023.pdf, SHA256
353a7a6259a559b5565e0d5e6c8049099fbe4f592c0d960d5edad1e937b06cb6.

Art. 175 taxable deliveries by a taxable supplier and art. 176 Haitian place of
supply: the basket represents ordinary domestic final consumption. Arts. 177-180
supplier status and art. 181 special exemptions are not separately represented;
only standard-rated clothing and other goods are computed. Other categories,
business returns, input credits and the art. 193 supplier franchise are not modelled.
Tax-inclusive basket amounts and per-line whole-unit downward rounding are the
kernel input/output convention, not an additional statutory rounding rule.
-/

namespace HtGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon HtGlobal

-- Art. 186: « Le taux de la Taxe sur le Chiffre d’Affaires est de dix pour cent (10%). »
def tca : Vat := { name := "Taxe sur le chiffre d'affaires", standard := 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem tca_valid : TaxKernel.Global.Vat.wf tca = true := by decide

def standardGood (g : Good) : Bool := g == .clothing || g == .other

def statute : String := "Code fiscal, décret du 19 décembre 2022, Le Moniteur spécial no 3 du 20 janvier 2023, arts. 175-176, 184, 186: taux de dix pour cent (10%); art. 653: entrée en vigueur au 1er octobre 2024; biens ordinaires au taux normal, prix TTC"

def tcaFamily : Family :=
  { name := "5111 TCA", covers := [.vat], run := fun _ g _ =>
      if g.entity == .household then
        let xs := g.consumption.filter fun s => standardGood s.good
        if xs.isEmpty then [] else [tca.basketCharge xs statute]
      else [] }

def families : List Family := [tcaFamily]
def absent : List Absent := []
def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => !standardGood s.good)
    "TCA: basket categories other than standard-rated clothing and other goods are not computed."
  ++ when (g.entity == .company)
    "TCA: business returns, supplier franchise, exemptions and input credits are not computed."
  ++ ["Droits d'accises: dated provisions not modelled."]

-- Pin of the art. 186 rate (10 % = 1000 bp): TCA inside a tax-inclusive 123,457 G purchase of other goods is
-- 123,457 x 1000 / 11000 = 11,223.36, rounded down 11,223 (a 1001 bp rate would give 11,233).
-- provenance: statute (Code fiscal 2023 art. 186 « dix pour cent (10%) », owners/HT/sources/code_2023_pit_tca_ocr.txt line 548)
#guard tca.basket [{ good := .other, amount := 123457 }] == 11223

end HtGlobal.Consumption
