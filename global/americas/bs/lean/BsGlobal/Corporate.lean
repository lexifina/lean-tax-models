import BsGlobal.Pit
import TaxKernel.WellFormed

/-!
# BS 2025: Corporate family

The Bahamas levies no corporate income tax: the Ministry of Finance's consultation paper on the Domestic Minimum Top-up Tax (Aug 2024, opm.gov.bs) says an income tax system would have to be developed "from the ground up" and that smaller businesses stay under the Business Licence Tax. Grade B (an official statement, not a statute). Payments abroad therefore bear no withholding: cited zeros on all four kinds (`Wht.zeroOn`). The DMTT (Pillar Two, in-scope MNE groups with at least EUR 750 million revenue) stays C: the enacted Act (Nov 2024) was not reached; the Bill was read.
-/

namespace BsGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

def wht : Wht :=
  { name := "Withholding on payments abroad (none levied)",
    rules := Wht.zeroOn [.dividend, .interest, .royalty, .services] "no income tax is levied in The Bahamas (Ministry of Finance, Introduction of a Domestic Minimum Top-up Tax in The Bahamas, Aug 2024: an income tax would have to be built 'from the ground up'; smaller businesses pay the Business Licence Tax): none withheld" }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- Business Licence Act, 2023 (tab corprate, 1 Dec 2026): s. 32 turnover = all revenues "without any deductions";
Second Schedule Part I, general rates: below $100,000 exempt; above $100,000 to $500,000 0.5 %; above $500,000 to
$5 million 0.75 %; above $5 million 1.25 % of turnover (Delaney Partners, The New Business Licence Act 2023, July 2023;
PwC The Bahamas, corporate other taxes, reviewed 21 July 2026: assessed on turnover at the statutory rate). The
Business Licence (Amendment) Act, 2025 adds a credit for DMTT payers only. Financial-services entities and IBCs
(Parts II-III) are not distinguished. -/
def licenceBp (t : Int) : Int := if t ≤ 100000 then 0 else if t ≤ 500000 then 50 else if t ≤ 5000000 then 75 else 125

def licenceF : Family :=
  { name := "5200 Business licence tax", covers := [.useOfGoods],
    run := fun _ g _ =>
      if g.entity != .company || licenceBp g.company.turnover == 0 then [] else
      [charge .useOfGoods "Business licence tax" g.company.turnover id (fun v => v * licenceBp v / 10000) (event := "year")
        (statute := "Business Licence Act, 2023 s. 32, Second Schedule Part I: 0.5 % / 0.75 % / 1.25 % of the whole turnover above $100,000 / $500,000 / $5 million")] }

def families : List Family := [wht.family, licenceF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "Domestic minimum top-up tax (in-scope MNE groups only): enacted Act not read (grade C): not computed"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0
#guard wht.amount { kind := .interest, amount := 1000000 } == 0
#guard wht.amount { kind := .royalty, amount := 1000000 } == 0
#guard wht.amount { kind := .services, amount := 1000000 } == 0
#guard licenceBp 100000 == 0
#guard licenceBp 400000 == 50
#guard licenceBp 5000000 == 75
#guard ((licenceF.run [] { id := "x", household := { id := "x" }, entity := .company, company := { turnover := 10000000, profit := 1000000 } } []).map (·.due)) == [125000]

-- provenance: independent (Business Licence Act, 2023 Second Schedule Part I as summarised by Delaney Partners 2023 and PwC; Act text not held: exempt to $100,000; 0.5 % to $500,000; 0.75 % to $5 million; 1.25 % above)
#guard licenceBp 100000 == 0 && licenceBp 100001 == 50 && licenceBp 500000 == 50 && licenceBp 500001 == 75
#guard licenceBp 5000000 == 75 && licenceBp 5000001 == 125

end BsGlobal.Corporate
