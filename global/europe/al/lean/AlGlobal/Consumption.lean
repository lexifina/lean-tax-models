import AlGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# AL 2025: Tatimi mbi vlerën e shtuar (5111); excises not modelled in this pass

Source: PwC Worldwide Tax Summaries, Albania, Corporate - Other taxes, accessed 2025-08-03 (an archived copy; `al/law/pwc_other_wb2025.html`); sha256 in `law/SHA256SUMS`.
* VAT 20 %; registration: annual turnover > ALL 10 000 000
* 6 %: accommodation, certified agritourism, audiovisual advertising, books, ... (PwC page reviewed 30 June 2025)
-/

namespace AlGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Tatimi mbi vlerën e shtuar", standard := 2000, reduced := 600, threshold := 10000000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .hotels | .books => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Ligji për TVSH (20 %, 6 %; registration above ALL 10 000 000)"

set_option linter.unusedVariables false in
/-! 2025 fix (builder 5, research c2025/al.json entry 2): akciza, Ligji 61/2012 "Për akcizat" Shtojca nr. 1 (version 5 of
qbz.gov.al, valid from 26.7.2024, archived europe/al/law/akciza_61-2012_v5.pdf):
* cigarettes (T200): 7 500 lekë per 1 000 sticks on 1 January 2025 (the annex calendar), A;
* beer (B000): 744,4 lekë per hl and degree of alcohol by volume (= per litre of pure alcohol), B;
* spirits (S200): 88 597,8 lekë per hl of pure alcohol (raki of art. 66 and ethyl alcohol not distinguished), B;
* unleaded petrol and gasoil (E4xx): 38,8 lekë per litre, B.
Non-tobacco amounts are the annex's (B: whether the biennial indexation of neni 18 p. 3 applied on 1.1.2025 is not
stated). Not modelled (C): wine (the rate depends on the producer's yearly output), other tobacco, coffee, other goods. -/
def akNm : String := "Ligji 61/2012 për akcizat, Shtojca 1"
def ak25 : List ExciseRule :=
  [{ good := .cigarettes, name := "Akciza (cigare)", perUnitNum := 75, perUnitDen := 10, validFrom := "2025-01-01",
     statute := s!"{akNm} T200: 7500 lekë/1000 fije më 1 janar 2025" },
   { good := .beer, name := "Akciza (birrë)", perUnitNum := 7444, perUnitDen := 10, onPureAlcohol := true,
     statute := s!"{akNm} B000: 744,4 lekë/HL/shkallë alkoolometrike (per litre of pure alcohol)" },
   { good := .spirits, name := "Akciza (pije alkoolike)", perUnitNum := 885978, perUnitDen := 1000, onPureAlcohol := true,
     statute := s!"{akNm} S200: 88597,8 lekë për HL alkool anhidër (raki of art. 66 not distinguished)" },
   { good := .petrol, name := "Akciza (benzinë)", perUnitNum := 388, perUnitDen := 10,
     statute := s!"{akNm} E4xx: benzinë pa plumb 38,8 lekë/litri" },
   { good := .diesel, name := "Akciza (gazoil)", perUnitNum := 388, perUnitDen := 10,
     statute := s!"{akNm} E4xx: gazoil 38,8 lekë/litri" }]
def akF (rules : List ExciseRule) : Family :=
  { name := "5121 Akciza", covers := [.excise], run := fun _ g _ => exciseRuleCharges rules g }
def akNotes (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .wine || s.good == .tobaccoOther) then ["5121 akciza on wine (rate by the producer's yearly output) and tobacco other than cigarettes not modelled (grade C)"] else []

def families : List Family :=
  [{ name := "5111 Tatimi mbi vlerën e shtuar", covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) },
   akF ak25]

def absent : List Absent :=
  []

def notes : List String := ["AL 5111: PwC, last reviewed 30 June 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure the source describes (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if !g.consumption.isEmpty then ["the act's own text not reached: rates from PwC Worldwide Tax Summaries (reliable secondary host)"] else [])
  ++ akNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .hotels, amount := 10600 } == 600
#guard vat.net { turnover := 10000000, sales := [{ good := .other, net := 10000000 }] } == 0

-- 2025 fix guards (builder 5): 1 000 cigarettes 7 500; 100 l of 5 % beer (5 l pure alcohol) 3 722;
-- 100 l of 40 % spirits (40 l) 35 439,12 -> 35 439; 100 l petrol / gasoil 3 880
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ak25.map fun e => e.dutyOn { good := e.good, amount := 100000, quantity := 1000000 } {}).head? == some 7500
#guard (ak25.filter (·.good == .beer)).map (fun e => e.dutyOn { good := .beer, amount := 30000, quantity := 100000, abvBp := 500 } {}) == [3722]
#guard (ak25.filter (·.good == .spirits)).map (fun e => e.dutyOn { good := .spirits, amount := 300000, quantity := 100000, abvBp := 4000 } {}) == [35439]
#guard (ak25.filter fun e => e.good == Good.petrol || e.good == Good.diesel).map (fun e => e.dutyOn { good := e.good, amount := 20000, quantity := 100000 } {}) == [3880, 3880]

end AlGlobal.Consumption
