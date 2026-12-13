import ToGlobal.Pit
import TaxKernel.WellFormed
import ToGlobal.FamilyIds

/-!
# Tonga 2025: company tax and non-resident withholding (1200)

Income Tax Act (Cap. 11.05, 2020 revised edition, `to/law/IncomeTaxAct_3.txt`): rates as read by the registry (B): companies
25 %; non-resident withholding 15 % (dividends, interest, royalties, services).
-/

namespace ToGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Income Tax Act (Cap. 11.05) Schedule"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 1500, statute := "Income Tax Act (Cap. 11.05) (non-resident withholding)" },
      { kind := .interest, rateBp := 1500, statute := "idem" },
      { kind := .royalty, rateBp := 1500, statute := "idem" },
      { kind := .services, rateBp := 1500, statute := "idem" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some ToGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit.citCharge g.company citStatute]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000 } == 150
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 150
#guard wht.amount { kind := .services, amount := 1000 } == 150

-- provenance: independent (Income Tax Act Cap. 11.05 non-resident withholding 15 %, read by the registry; non-round amount)
-- 12 345 x 15 % = 1 851.75 -> rounded down 1 851
#guard wht.amount { kind := .dividend, amount := 12345 } == 1851
#guard wht.amount { kind := .interest, amount := 12345 } == 1851
#guard wht.amount { kind := .royalty, amount := 12345 } == 1851
#guard wht.amount { kind := .services, amount := 12345 } == 1851

end ToGlobal.Corporate
