import BrGlobal.Consumption
import TaxKernel.Global2

/-!
# BR 2026: IPI on cigarettes, drinks and other tobacco (5121) (builder 5, errata reviewer H4 br 5, 6)

* br 6 (A): Decreto 12.922 of 7.4.2026: the specific IPI on cigarettes (RIPI art. 212-B) is R$ 3,50 per maço or box from
  1.8.2026 (was R$ 2,25); the ad valorem 66,70 % is unchanged; the minimum retail price R$ 7,50 per vintena from 1.5.2026
  (was 6,50) is not a tax parameter of the model (not applied, as in 2025). The 15 % valor tributável is kept as built;
  the current RIPI art. 212-B I (Decreto 10.668/2021) expressly supplies that base, as read in the Câmara compilation 26.11.2026.
* br 5 (evidence A, entry B): TIPI rates of drinks and other tobacco unchanged (RFB consolidated TIPI to ADE RFB 5/2026).
* CIDE-combustíveis is charged from the 2026 dated rules below; Decreto 5.060/2004 art. 1º-A sets the temporary gasoline zero period.
-/

namespace BrGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global BrGlobal.Consumption

/-- `perPack` in centavos per maço of 20 (2,25 -> 225; 3,50 -> 350): (q × perPack × 100 + 20.010.000 × price) / 2 × 10⁸ -/
def ipiCig26 (perPack : Int) (s : Spend) : Int := divR .down (s.quantity * perPack * 100 + 20010000 * pos s.amount) 200000000

def stCig (perPack : String) : String :=
  "IPI cigarros, regime especial: RIPI art. 212-B § 1: 66,70 % + R$ " ++ perPack ++ " per maço or box (Decreto 12.127/2024; Decreto 12.922/2026 from 1.8.2026: R$ 3,50); valor tributável 15 % of retail under current RIPI art. 212-B I (Decreto 10.668/2021, Câmara compilation read 26.11.2026)"
def stDrink : String := "TIPI (Decreto 11.158/2022), RFB consolidated table updated to ADE RFB 5/2026: no chapter 22 or 24 change (errata reviewer H4 br 5)"

/-- CIDE-combustíveis 2026 (builder B14, research br 7, reviewer H2): Decreto 5.060/2004 art. 1 I R$ 100 per m³ of gasoline;
art. 1º-A (Decreto 13.134/2026) reduces it to zero from 10.10.2026 to 9.11.2026; diesel zero (parágrafo único VII). -/
def cide26 (perM3 : Int) (s : Spend) : Int := if s.good == .petrol then divR .down (s.quantity * perM3) 1000000 else 0

def cideSt100 : String :=
  "CIDE-combustíveis: Lei 10.336/2001 art. 5; Decreto 5.060/2004 art. 1 I (R$ 100,00 per m³ of gasoline) and parágrafo único VII (diesel zero); 2026: art. 1º-A (Decreto 13.134/2026) zero only from 10.10.2026 to 9.11.2026 (Planalto compiled text, an archived copy 18.10.2026; research br 7, reviewer H2, A; later decrees not checked; builder B14)"

def cideSt0 : String :=
  "CIDE-combustíveis: Decreto 5.060/2004 art. 1º-A (Decreto 13.134/2026): gasoline reduced to zero from 10.10.2026 to 9.11.2026; diesel zero (art. 1 parágrafo único VII) (Planalto compiled text, an archived copy 18.10.2026; research br 7, reviewer H2, A; builder B14)"

def ipiF (perPack : Int) (lbl : String) (cidePerM3 : Int := 100) (cideLbl : String := cideSt100) : Family :=
  { name := "5121 IPI (cigarros, bebidas, demais tabacos), CIDE-combustíveis", covers := [.excise],
    run := fun _ g _ => (consumptionV g).filterMap fun (s, x, _, v) =>
      if s.good == .cigarettes then
        some (charge .excise "IPI (cigarros, regime especial)" s.amount id (fun _ => ipiCig26 perPack s) (event := s.good.name)
          (bearer := .consumer) (statute := stCig lbl))
      else if ipiRate s.good != 0 then
        some (charge .excise "IPI (bebidas, demais produtos do tabaco: TIPI)" s.amount (fun _ => (drinkReleaseValue s x v).getD s.amount) (fun _ => ipiDrinkValue s x v) (event := s.good.name)
          (bearer := .consumer) (statute := stDrink ++ "; RIPI art190 II and paragraph1: supplied complete domestic industrial release value includes charged freight/ancillary expenses; current TIPI ADE5/2026 independently read26Nov2026"))
      else if s.good == .petrol || s.good == .diesel then
        some (charge .excise "CIDE-combustíveis" s.quantity id (fun _ => cide26 cidePerM3 s) (event := s.good.name)
          (bearer := .consumer) (statute := cideLbl))
      else none }

def families : List Family :=
  [Family.dated "5121 IPI (cigarros, bebidas, demais tabacos), CIDE-combustíveis" [.excise]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), ipiF 225 "2,25"), ((TaxKernel.Global.CalDay.ymd 2026 8 1), ipiF 350 "3,50"), ((TaxKernel.Global.CalDay.ymd 2026 10 10), ipiF 350 "3,50" 0 cideSt0),
      ((TaxKernel.Global.CalDay.ymd 2026 11 10), ipiF 350 "3,50")])]

/-- builder B14: CIDE-combustíveis is computed in 2026 (research br 7): nothing listed -/
def unsupported (_ : List String) (_ : CanonGlobal) : List String :=
  []

-- 1 000 sticks (50 maços) at R$ 500: to 31.7.2026 50 × 2,25 + 10,005 % × 500 = 112,5 + 50,025 = 162 (as 2025);
-- from 1.8.2026 50 × 3,50 + 50,025 = 225
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ipiCig26 225 { good := .cigarettes, amount := 500, quantity := 1000000 } == 162
#guard ipiCigarros { good := .cigarettes, amount := 500, quantity := 1000000 } == 162
#guard ipiCig26 350 { good := .cigarettes, amount := 500, quantity := 1000000 } == 225
#guard ipiCig26 225 { good := .cigarettes, amount := 10000, quantity := 20000000 } == ipiCigarros { good := .cigarettes, amount := 10000, quantity := 20000000 }

-- CIDE (builder B14): 1 000 l of gasoline: R$ 100 per m³ = 100 (2025: 100); from 10.10 to 9.11.2026 zero; diesel zero
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cide26 100 { good := .petrol, amount := 6000, quantity := 1000000 } == 100
#guard cide { good := .petrol, amount := 6000, quantity := 1000000 } == 100
#guard cide26 0 { good := .petrol, amount := 6000, quantity := 1000000 } == 0
#guard cide26 100 { good := .diesel, amount := 6000, quantity := 1000000 } == 0
#guard (families.length == 1)

end BrGlobal.Y2026.Excise

-- B9 statute tests: begin (IPI cigarettes and CIDE 2026 at large quantities, wrong-number detection)
/- B9: the existing 2026 guards use 1 000 cigarettes and 1 000 l, so the centavos round away (50 maços x 2,25 + 50,025 =
162,525 -> 162). RIPI art. 212-B as set by Decreto 12.127/2024 (law/d12127_wb.txt: "R$ 2,25" per maço or box) and by Decreto
12.922/2026 from 1.8.2026 (law/d12922_planalto_20261211.txt: "R$ 3,50"), specific part only (retail price 0): 1 000 000
cigarettes = 50 000 maços -> 112 500 / 175 000; Decreto 5.060/2004 art. 1 I as given by Decreto 8.395/2015 (law/d5060_wb.htm:
"R$ 100,00 (cem reais) por metro cúbico de gasolinas") on 1 234 567 l = 1 234,567 m3 -> 123 456,70 -> 123 456 (reais, down). -/
-- provenance: statute (RIPI art. 212-B (Decretos 12.127/2024, 12.922/2026), Decreto 5.060/2004 art. 1 I, law/d12922_planalto_20261211.txt, law/d5060_wb.htm)
#guard BrGlobal.Y2026.Excise.ipiCig26 225 { good := .cigarettes, amount := 0, quantity := 1000000000 } == 112500
#guard BrGlobal.Y2026.Excise.ipiCig26 350 { good := .cigarettes, amount := 0, quantity := 1000000000 } == 175000
#guard BrGlobal.Y2026.Excise.cide26 100 { good := .petrol, amount := 1, quantity := 1234567000 } == 123456
-- B9 statute tests: end
