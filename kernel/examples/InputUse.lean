import TaxKernel.Global

-- Own namespace so that every example can be imported together (lib KernelExamples).
namespace KernelExamples.InputUse
/-! ENG56 toy calls of kernel 2.22.0 (input VAT by use). `lake env lean examples/InputUse.lean` -/
open TaxKernel TaxKernel.Global

def czv : Vat := { standard := 2100, classOf := fun g => if g == .financial then .exempt else .standard }
def coMixed (u : InputUse) : Company :=
  { turnover := 22300000, sales := [{ good := .other, net := 11150000 }, { good := .financial, net := 11150000 }],
    inputs := [{ good := .other, net := 8920000, inputUse := u }] }
def coTaxable : Company :=
  { turnover := 11150000, sales := [{ good := .other, net := 11150000 }], inputs := [{ good := .other, net := 8920000 }] }

-- LH14's reproduction (CZ 2026): untagged = the rule before (1,404,900); tagged taxable = the taxable company alone
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard czv.net (coMixed .mixed) == 1404900
#guard czv.netPooled (coMixed .mixed) == 1404900
#guard czv.net (coMixed .taxable) == 468300
#guard czv.net coTaxable == 468300
#guard czv.net (coMixed .taxable) == czv.net coTaxable + 0
-- an input used only for the exempt sales: no deduction
#guard czv.net (coMixed .exempt) == 2341500
-- the switch in the model: attributeInputs := false is the rule before, whatever the tag
#guard ({ czv with attributeInputs := false } : Vat).net (coMixed .taxable) == 1404900
-- parse: "use" read from the input; anything else is mixed
#guard (parseSupply (Lean.Json.mkObj [("good", "other"), ("net", (5 : Int)), ("use", "taxable")])).inputUse == .taxable
#guard (parseSupply (Lean.Json.mkObj [("good", "other"), ("net", (5 : Int)), ("use", "exempt")])).inputUse == .exempt
#guard (parseSupply (Lean.Json.mkObj [("good", "other"), ("net", (5 : Int)), ("use", "Taxable")])).inputUse == .mixed
#guard (parseSupply (Lean.Json.mkObj [("good", "other"), ("net", (5 : Int))])).inputUse == .mixed
-- rounded pro rata: 1/3 taxable -> 3334 bp; whole percent up -> 3400; CZ 95 % rule
def co3 : Company :=
  { turnover := 3000, sales := [{ good := .other, net := 1000 }, { good := .financial, net := 2000 }],
    inputs := [{ good := .other, net := 1000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard czv.proRataLawBp co3.sales == 3334
#guard ({ czv with proRataStepBp := 100 } : Vat).proRataLawBp co3.sales == 3400
def co96 : Company :=
  { turnover := 10000, sales := [{ good := .other, net := 9600 }, { good := .financial, net := 400 }],
    inputs := [{ good := .other, net := 10000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ({ czv with proRataStepBp := 100, proRataFullFromBp := 9500 } : Vat).proRataLawBp co96.sales == 10000
#guard ({ czv with proRataStepBp := 100, proRataFullFromBp := 9500 } : Vat).deductible co96 == 2100
#guard czv.deductible co96 == 2016
-- de minimis (UK reg. 106 shape): not deductible 84 of 2100 (4 %) under 100 and half -> all 2100
#guard ({ czv with deMinimis := 100 } : Vat).deductible co96 == 2100
#guard ({ czv with deMinimis := 50 } : Vat).deductible co96 == 2016
-- the off switch's line rewrite: every input mixed; other lines untouched
#guard mixInputs "{\"company\":{\"inputs\":[{\"good\":\"other\",\"net\":5,\"use\":\"taxable\"}]},\"id\":\"1\"}" ==
  "{\"company\":{\"inputs\":[{\"good\":\"other\",\"net\":5,\"use\":\"mixed\"}]},\"id\":\"1\"}"
#guard mixInputs "{\"id\":\"1\"}" == "{\"id\":\"1\"}"
#guard mixInputs "not json" == "not json"
#print axioms Vat.net_untagged
#print axioms Vat.usedFor_nil_of_mixed

end KernelExamples.InputUse
