import KnGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Saint Kitts and Nevis 2025: Value Added Tax (5111); excise grade C

Source: Value Added Tax Act, Cap. 18.47, Revised Laws (revision date 31 Dec 2017), lawcommission.gov.kn, an archived copy
2024-08-07 (`kn/law/vat_ch18_47_2017.pdf`). Later amendments not checked (the Special VAT Reduction Orders of 2018 and
2019 were temporary): grade B.
* **s. 27 (1)**: "(a) 17 percent of the value of every taxable supply ...; (d) to the extent provided in regulations, 10
  percent of the value of a taxable supply ... of (i) accommodation services by a hotel, guest house, inn".
* **Second Schedule (zero rated)** 3 (2) listed basic foods, (4) locally produced bread, (5) fuel.
* **Third Schedule (exempt)**: 2 financial services incl. "long term insurance, general insurance and reinsurance";
  4 education; 6 accommodation in a dwelling; 9 "water provided to a residential dwelling"; 11 transportation of
  passengers; 13 medically-related goods; 15 electricity "to the extent provided in regulations"; 16 medicines for
  chronic disease; 17 medical services.
* Food read as zero rated (listed basic foods only: lower bound); electricity read as standard (regulation relief not
  read: upper bound); medicines standard except those for chronic disease (flagged).

Pass 6: general sales tax (5112) cited not levied (grade A): Value Added Tax Regulations (in the VAT Act Cap. 18.47 Revised Edition 2017, `kn/law/vat_ch18_47_2017.txt`) **reg. 19 (1)**: transition rules "from the coming into force of the value added tax and the repeal of the Consumption Tax Act, Cap. 20.02 and the Hotel Accommodation and Restaurant Tax Act, Cap. 20.20": the VAT of the P1 row replaced the consumption tax.
-/

namespace KnGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon KnGlobal

def vat : Vat :=
  { name := "Value Added Tax", standard := 1700, reduced := 1000,
    classOf := fun gd => match gd with
      | .food | .petrol | .diesel => .zero
      | .hotels => .reduced
      | .water | .education | .transport | .financial | .insurance | .health | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act Cap. 18.47 s. 27 (1) (a) 17 %, (d) 10 % (hotel accommodation); Sched. 2 para 3 (2), (4), (5) (zero); Sched. 3 paras 2, 4, 6, 9, 11, 17 (exempt)"

/-- The 17 % regime on its own (key 2026 and the second half of 2025). -/
def vatF17 : Family := vatFamily "Value Added Tax" vat vatStatute .vat .central

/-- 1 January to 30 June 2025: the standard rate was lowered from 17 % to 13 % for the first six months of 2025
(Budget Address 2026 para. 127, 16.12.2025: "lowering the VAT rate from 17 percent to 13 percent for the first six months of this year"; grade B, the instrument was not read; 2025 fix X3). -/
def vatH1 : Vat := { vat with standard := 1300 }

-- provenance: property (well-formedness of the parameter record)
theorem vatH1_valid : TaxKernel.Global.Vat.wf vatH1 = true := by decide

def vatDated : DatedVat :=
  { periods := [{ vat := vatH1, statute := "VAT Act Cap. 18.47 s. 27 (1) (a) with the temporary reduction to 13 % for 1 January - 30 June 2025 (Budget Address 2026 para. 127); Sched. 2 para 3 (2), (4), (5) (zero); Sched. 3 (exempt)" },
                { start := some (TaxKernel.Global.CalDay.ymd 2025 7 1), vat := vat, statute := vatStatute }],
    undatedSupplies := .split,
    splitNote := fun d n => s!"; {d}/{n} of the undated basket lines" } -- VAT Act Cap. 18.47 s. 27(1)(a); 2026 Budget Address para. 127.

def vatF : Family := { name := "Value Added Tax", covers := [.vat], run := fun _ g _ => vatDated.charges g }

def families : List Family := [vatF]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "the Consumption Tax Act Cap. 20.02 was repealed when VAT came into force (VAT Regulations reg. 19 (1), Cap. 18.47 Rev. Ed. 2017)" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (!g.consumption.isEmpty) "VAT: 13 % to 30 June 2025 and 17 % from 1 July 2025 (Budget Address 2026 para. 127, grade B); an undated basket line is split by days (181/365 at 13 %)"
  ++ when (g.consumption.any fun s => s.good == .food) "food: only the basic foods listed in VAT Sched. 2 para 3 (2) and local bread are zero rated; other food 17 % (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .electricity || s.good == .medicines) "electricity (exempt to the extent of regulations) and medicines for chronic disease (exempt) charged at 17 % (upper bound)"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "excise tax not modelled (Excise Tax Act Cap. 20.11 not captured)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vatF.run [] (gl "{\"id\":\"x3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x3\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":1130,\"date\":\"2025-03-01\"}]}") []).map (·.due) == [130]
#guard (vatF.run [] (gl "{\"id\":\"x3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x3\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":1170,\"date\":\"2025-09-01\"}]}") []).map (·.due) == [170]
#guard (vatF.run [] (gl "{\"id\":\"x3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x3\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":1170,\"date\":\"2026-03-01\"}]}") []).map (·.due) == [170]
#guard vat.embedded { good := .clothing, amount := 1170 } == 170
#guard vat.embedded { good := .hotels, amount := 1100 } == 100
#guard vat.embedded { good := .water, amount := 1170 } == 0

end KnGlobal.Consumption
