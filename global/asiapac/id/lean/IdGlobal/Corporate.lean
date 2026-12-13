import IdGlobal.Pit
import TaxKernel.WellFormed

/-!
# Indonesia 2025: corporate income tax and art. 26 withholding (1200)

Source: UU 7/2021 (Harmonisasi Peraturan Perpajakan), `world/B02-g20/id/law/uu_7_2021.txt`.
* **UU PPh Pasal 17 (1) b** as amended by UU 7/2021: "Wajib Pajak badan dalam negeri dan bentuk usaha tetap sebesar 22%
  (dua puluh dua persen) yang mulai berlaku pada tahun pajak 2022".
* **Pasal 26 (1)** (UU 36/2008, not amended on rates by UU 7/2021): 20 % on dividends, interest, royalties and services paid
  to non-residents; text of UU 36/2008 not on the build server (B).
-/

namespace IdGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Pajak Penghasilan badan (corporate income tax)",
    sched := Schedule.flat 2200 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "UU PPh Pasal 17 (1) b (UU 7/2021)"

/- G-gfmt-ID (30 Nov 2026). UU PPh Pasal 31E, inserted by UU 36/2008 (jdih.kemenkeu.go.id fulltext/2008/36TAHUN2008UU.htm;
not amended by UU 7/2021, whose text holds no Pasal 31E; in force for 2025 and 2026): "(1) Wajib Pajak badan dalam negeri
dengan peredaran bruto sampai dengan Rp50.000.000.000,00 (lima puluh miliar rupiah) mendapat fasilitas berupa pengurangan
tarif sebesar 50% (lima puluh persen) dari tarif sebagaimana dimaksud dalam Pasal 17 ayat (1) huruf b dan ayat (2a) yang
dikenakan atas Penghasilan Kena Pajak dari bagian peredaran bruto sampai dengan Rp4.800.000.000,00 (empat miliar delapan
ratus juta rupiah)."
Read here: `company.turnover` is the peredaran bruto; the part of the taxable income from the first 4.8 bn of turnover is
taxable income x 4.8 bn / turnover (all of it at turnover up to 4.8 bn); that part bears 11 %, the rest 22 %. A turnover
not stated (0) gets no cut. Not distinguished: the PP 55/2022 0.5 % final regime (elective and time-limited), income under
final taxes, listed companies (Pasal 17 (2b)). -/

/-- Pasal 31E (1): the cut, 50 % of 22 % (= 11 %) of the taxable income from the first 4.8 bn of turnover. -/
def cut31E (co : Company) : Int :=
  let t := co.turnover
  if t ≤ 0 || t > 50000000000 then 0 else
  let pkp := cit.taxableProfit co
  let part := if t ≤ 4800000000 then pkp else pkp * 4800000000 / t
  part * 1100 / 10000

def citCharge31E (co : Company) : Charge :=
  let c := cut31E co
  if c ≤ 0 then cit.citCharge co citStatute else
  charge .cit cit.name (chargeId := cit.chargeId) (cit.beforeLosses co) (fun _ => cit.taxableProfit co) (fun _ => cit.citTax co - c)
    (statute := "UU PPh Pasal 17 (1) b (22 %), Pasal 31E (1) (rate cut of 50 % on the taxable income from the first Rp 4.8 bn of turnover, turnover up to Rp 50 bn; UU 36/2008)")

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 2000, statute := "UU PPh Pasal 26 (1) a" },
      { kind := .interest, rateBp := 2000, statute := "Pasal 26 (1) b" },
      { kind := .royalty, rateBp := 2000, statute := "Pasal 26 (1) c" },
      { kind := .services, rateBp := 2000, statute := "Pasal 26 (1) d" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [citCharge31E g.company]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["listed-company 19 % (Pasal 17 (2b)), PP 55/2022 0.5 % final tax on small turnover (elective, time-limited) and the branch-profits tax (Pasal 26 (4)) not modelled; Pasal 31E applied from company.turnover (none when turnover is not stated)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 220000
-- Pasal 31E: turnover 2.5 bn, all of a 100 m profit at 11 %; turnover 9.6 bn, half of it
#guard cut31E { profit := 100000000, turnover := 2500000000 } == 11000000
#guard cut31E { profit := 100000000, turnover := 9600000000 } == 5500000
#guard cut31E { profit := 100000000, turnover := 60000000000 } == 0
#guard cut31E { profit := 100000000 } == 0
#guard wht.amount { kind := .dividend, amount := 1000 } == 200
#guard wht.amount { kind := .interest, amount := 1000 } == 200
#guard wht.amount { kind := .royalty, amount := 1000 } == 200
#guard wht.amount { kind := .services, amount := 1000 } == 200

end IdGlobal.Corporate
