import BwGlobal.Model
import BwGlobal.Y2026.Model
import BwGlobal.InterestDraft

/-! # BW pins (O8b): exact-value tests of literal sites (expected values from the statute and hand arithmetic) -/

namespace BwGlobal.PinsO8b
open Lean TaxKernel TaxKernel.Global

def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

def cu (hs o : String) (v : Nat) : List Int :=
  (BwGlobal.tariff.charges (BwGlobal.custT s!"\{\"id\":\"t\",\"household\":\{\"id\":\"t\",\"adults\":[\{\"age\":40}]},\"consumption\":[\{\"good\":\"other\",\"amount\":2000000,\"hs\":\"{hs}\",\"origin\":\"{o}\",\"customsValue\":{v}}]}")).map (·.due)

-- provenance: statute (Income Tax Act 2026, R4/bw/law/bw_ita2026_burs_20261211.txt sha256 cc8cd252c566a0b1, withholding schedule para 7(a): «Dividends paid to a resident ... 10 per cent»: 1,234,567 x 10 % = 123,456.7 -> 123,456)
#guard (BwGlobal.divWht.run [] ({ id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1234567 }] } : CanonGlobal) []).map (·.due) == [123456]

-- provenance: statute (Botswana Customs and Excise Tariff Sched. 1 Part 1, 01.07.2025, R4/fetch/bw10/tariff_vol1_july2025.pdf sha256 6eb9b7a61e36099c, columns General / EU/UK / SADC / EFTA: 6109.10 «45% 27% free 20%»: GB 1,234,567 x 27 % = 333,333.09 -> 333,333; NO 20 % = 246,913.4 -> 246,913; ZZ 45 % = 555,555.15 -> 555,555)
#guard cu "610910" "GB" 1234567 == [333333] ∧ cu "610910" "NO" 1234567 == [246913] ∧ cu "610910" "ZZ" 1234567 == [555555]

-- provenance: statute (same tariff: 8703.23.90 «25% 18% free 25%»: GB 1,234,567 x 18 % = 222,222.06 -> 222,222; NO 1,234,564 x 25 % = 308,641)
#guard cu "87032390" "GB" 1234567 == [222222] ∧ cu "87032390" "NO" 1234564 == [308641]

-- provenance: statute (same tariff: 2204.10 «25% free free 25%», 2204.21.41 «25% free free 25%»: EFTA (NO) 1,234,564 x 25 % = 308,641)
#guard cu "22041000" "NO" 1234564 == [308641] ∧ cu "22042141" "NO" 1234564 == [308641]

-- provenance: statute (same tariff: 2402.20.90 Other «45% free free 45%»: NO 1,234,567 x 45 % = 555,555.15 -> 555,555; 2402.20.10 Imported from Switzerland «45% free free free»: CH -> 0)
#guard cu "24022090" "NO" 1234567 == [555555] ∧ cu "24022010" "CH" 1234567 == [0]

def pu (nc : Bool) (p : Nat) : CanonGlobal := gl s!"\{\"id\":\"p\",\"household\":\{\"id\":\"p\",\"adults\":[\{\"age\":40}]},\"purchases\":[\{\"kind\":\"home\",\"price\":{p},\"bwNonCitizen\":{nc}}]}"
def td (g : CanonGlobal) : List Int := (BwGlobal.transferDuty.run [] g []).map (·.due)

-- provenance: statute (Transfer Duty Act Cap. 53:01 s. 2(4)(a)(i), s. 20(1)(t), R4/bw/law/bw_cap53_01_s-002_gl.md, s-020_gl.md: citizen 5 % above P1 500 000: (2,345,678 - 1,500,000) x 5 % = 42,283.9 -> 42,283; 1,499,999 -> 0; s. 2(4)(a)(ii) non-citizen 10 % to P2 000 000, 15 % above: 200,000 + 345,678 x 15 % = 251,851.7 -> 251,851)
#guard td (pu false 2345678) == [42283] ∧ td (pu false 1499999) == [0] ∧ td (pu true 2345678) == [251851]

def hR : HouseholdLine := { id := "r", adults := [{ age := 40, wages := 234567 }] }
def hN : HouseholdLine := { id := "n", adults := [{ age := 40, wages := 234567 }], raw := BwGlobal.Y2026.rawNR }

-- provenance: statute (Income Tax Act 2026 Sched. 1 Part I para 1, R4/bw/law/bw_ita2026_burs_20261211.txt: resident 13,050 at 156,000 + 25 % x 78,567 = 19,641.75 -> 32,691; non-resident 15,450 + 19,641.75 -> 35,091)
#guard (BwGlobal.Y2026.pit26 hR).incomeTax = 32691 ∧ (BwGlobal.Y2026.pit26 hN).incomeTax = 35091

-- provenance: statute (Income Tax Act 2026 s. 28(5): deduction «shall not exceed 15 per cent of the taxable income»: 234,567 x 15 % = 35,185.05 -> 35,185; retire 50,000 -> 234,567 - 35,185 = 199,382; retire 20,000 -> 214,567)
#guard BwTax.personTI 234567 50000 = 199382 ∧ BwTax.personTI 234567 20000 = 214567

def ih (w : Int) : HouseholdLine :=
  { id := "i", adults := [{ age := 40, wages := 100000 }], interest := 323457, dividends := 54321,
    raw := Json.mkObj [("__bwInterest", Json.mkObj [("aggregate", toJson (0:Int)), ("payer", Json.null),
      ("records", Json.arr #[Json.mkObj [("kind", "interest"), ("amount", toJson (123457:Int)), ("person", toJson (0:Nat)), ("payer", "bank"), ("payerResident", Json.bool true), ("withheld", toJson w)],
        Json.mkObj [("kind", "interest"), ("amount", toJson (200000:Int)), ("person", toJson (0:Nat)), ("payer", "company"), ("payerResident", Json.bool true), ("withheld", toJson (0:Int))]])])] }

-- provenance: statute (Income Tax Act 2026 withholding schedule para 7(b): «Interest paid to a resident ... 10 per cent» on bank interest, final: withheld 12,345 = 123,457 x 10 % (12,345.7 down) is accepted; 12,346 is not)
#guard (BwGlobal.InterestDraft.rawParts (ih 12345)).bank == 123457 ∧ !(BwGlobal.InterestDraft.rawParts (ih 12345)).unknown ∧ (BwGlobal.InterestDraft.rawParts (ih 12346)).unknown

-- provenance: statute (para 7(a)/(b): final withholding 10 % x (dividends 54,321 + bank interest 123,457) = 17,777.8 -> 17,777)
#guard ((BwGlobal.InterestDraft.out (ih 12345)).surtaxes.lookup "finalWithholdingInterestDividends") == some 17777

end BwGlobal.PinsO8b
