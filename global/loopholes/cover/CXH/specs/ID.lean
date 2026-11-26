namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Indonesia (UU PPh No. 7/1983 as amended by UU HPP 7/2021; PP 68/2009; PP 55/2022; PMK 66/2023) -/

def idFinal (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 4800000000

def rules25 : List Rule := [
  { key := "terminationPayment", who := .adult, name := "PPh final atas uang pesangon",
    statute := "PP 68/2009 Pasal 2, 3 (0 % sampai Rp 50 juta, 5 % sampai Rp 100 juta, 15 % sampai Rp 500 juta, 25 % di atasnya)",
    taxable := fun a _ => num a "terminationPayment",
    acts := [.scale "PPh final pesangon" [(0, 0), (50000000, 500), (100000000, 1500), (500000000, 2500)] 10000] },
  { key := "retirementLumpSum", who := .adult, name := "PPh final atas manfaat pensiun dan jaminan hari tua sekaligus",
    statute := "PP 68/2009 Pasal 4 (0 % sampai Rp 50 juta, 5 % di atasnya)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.scale "PPh final manfaat pensiun" [(0, 0), (50000000, 500)] 10000] },
  { key := "employerHousingValue", who := .adult, name := "Natura berupa tempat tinggal",
    statute := "UU PPh Pasal 4 (1) a (penggantian atau imbalan dalam bentuk natura dan kenikmatan); PMK 66/2023 Pasal 9",
    taxable := fun a _ => num a "employerHousingValue", acts := [.alias "benefitsInKind"] },
  { key := "businessRevenue", who := .adult, name := "Penghasilan usaha (tarif Pasal 17)",
    statute := "UU PPh Pasal 4 (1), Pasal 6, Pasal 17",
    taxable := fun a _ => if idFinal a then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "PPh final 0,5 % atas peredaran bruto",
    statute := "PP 55/2022 Pasal 56-60 (0,5 % dari peredaran bruto sampai Rp 4,8 miliar; orang pribadi: peredaran bruto sampai Rp 500 juta setahun tidak dikenai)",
    taxable := fun a _ => if idFinal a then pos (num a "businessRevenue" - 500000000) else 0,
    acts := [.flat "PPh final UMKM" 50] },
  { key := "childInvestmentIncome", who := .child, name := "Bunga deposito anak belum dewasa digabung dengan penghasilan orang tua",
    statute := "UU PPh Pasal 8 ayat (4) (penghasilan anak yang belum dewasa digabung dengan penghasilan orang tuanya), Pasal 4 (2) a; PP 131/2000 (20 % final)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Penghasilan anak belum dewasa digabung dengan penghasilan orang tua",
    statute := "UU PPh Pasal 8 ayat (4) (penghasilan anak yang belum dewasa, di bawah 18 tahun dan belum pernah menikah, digabung dengan penghasilan orang tuanya), Pasal 4 (1) a",
    taxable := fun c _ => if num c "age" < 18 then num c "childEarnings" else 0, acts := [.add "wages" .income] },
  { key := "childInvestmentIncome", who := .child, name := "PPh final atas bunga deposito anak dewasa",
    statute := "UU PPh Pasal 2, Pasal 4 (2) a; PP 131/2000 (20 % final)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "PPh Pasal 21 anak dewasa",
    statute := "UU PPh Pasal 2 (subjek pajak orang pribadi), Pasal 4 (1) a",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
