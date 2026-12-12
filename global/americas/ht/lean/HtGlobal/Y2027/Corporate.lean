import HtGlobal.Corporate
import TaxKernel.WellFormed

/-! # Haiti, key 2027 (fiscal year 2026-27): 1200 impôt sur les sociétés and withholding (builder B1)

Code fiscal (Décret remplaçant le Décret du 19 décembre 2022, Le Moniteur Spécial N° 48-A, 30.9.2026; DGI PDF
`y2026/research/src/ht/code_fiscal_2026.pdf`, text `cf.txt`), in force 1.10.2026 (art. 540):
* art. 137 3.: "Le taux applicable est de 30%" (the 2025 rate; coopératives d'épargne et de crédit 10 %, not modelled);
* art. 116 1.: distributed income "font l'objet d'une retenue à la source libératoire de vingt pour cent (20%)"
  (2025, décret 2005: 15 %);
* art. 121 1.: interest paid by enterprises or financial institutions, "retenue à la source libératoire de 20%"
  (2025: 15 %).
Key 2027 used to take the whole 2025 family `.same` (IS evidence only): its 15 % withholding was the 2005 decree's.
The family is now rebuilt with the 2005 regime (30 %, unchanged) and the 2026 code's withholding rates. -/

namespace HtGlobal.Y2027.Corporate
open TaxKernel TaxKernel.Global AmerCommon HtGlobal

def cf : String :=
  "Code fiscal (Décret, Le Moniteur Spécial N° 48-A, 30.9.2026; DGI PDF), in force 1.10.2026 (art. 540)"

def citStatute27 : String := cf ++ " art. 137 3.: Impôt sur les Sociétés 30 %"

def wht27 : Wht :=
  { HtGlobal.Corporate.wht with
    rules := [{ kind := .dividend, rateBp := 2000, statute := cf ++ " art. 116 1.: revenus distribués, retenue à la source libératoire de 20 % (2025: 15 %)" },
              { kind := .interest, rateBp := 2000, statute := cf ++ " art. 121 1.: intérêts et arrérages, retenue à la source libératoire de 20 % (2025: 15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht27_valid : TaxKernel.Global.Wht.wf wht27 = true := by decide

def citF27 : Family :=
  corpFamily "1200 Impôt sur les sociétés" (fun _ => HtGlobal.Corporate.regime) (fun _ => citStatute27) wht27 (fun _ => [])

def families : List Family := [citF27]

def unsupported27 (g : CanonGlobal) : List String :=
  (if g.entity == .company then ["HT 2027 (Code fiscal 2026): coopératives d'épargne et de crédit 10 % (art. 137 3.), the 30 % on profits undistributed for 5 years (art. 116 4.) and the parent-subsidiary exemption (art. 120) not modelled"] else [])
  ++ (if g.entity == .company && !g.company.paymentsAbroad.isEmpty then ["HT 2027 withholding: services paid to non-residents (art. 97, 20 %) and royalties not modelled: not charged"] else [])

-- 1 000 000 gourdes: dividends and interest 200 000 (2025: 150 000); IS 30 % in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht27.amount { kind := .dividend, amount := 1000000 } == 200000
#guard HtGlobal.Corporate.wht.amount { kind := .dividend, amount := 1000000 } == 150000
#guard wht27.amount { kind := .interest, amount := 1000000 } == 200000
#guard HtGlobal.Corporate.wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht27.amount { kind := .royalty, amount := 1000000 } == 0
#guard HtGlobal.Corporate.regime.citTax { profit := 1000000 } == 300000
#guard wht27.name == HtGlobal.Corporate.wht.name

end HtGlobal.Y2027.Corporate
