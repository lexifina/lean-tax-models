import TaxKernel.World

/-!
# Indonesia: Pajak Penghasilan of a resident individual (employee), tax year 2025

Statutes (pajak.go.id, the Directorate General of Taxes):
* UU 7/2021 (Harmonisasi Peraturan Perpajakan), official copy "Salinan UU Nomor 7 Tahun 2021" (sha256 4e4be3e2…):
  Pasal 17 (1) a as amended: "sampai dengan Rp60.000.000,00 5% / di atas Rp60.000.000,00 sampai dengan
  Rp250.000.000,00 15% / di atas Rp250.000.000,00 sampai dengan Rp500.000.000,00 25% / di atas Rp500.000.000,00 sampai
  dengan Rp5.000.000.000,00 30% / di atas Rp5.000.000.000,00 35%"; Pasal 7 (1) PTKP "paling sedikit" Rp54.000.000
  (self), Rp4.500.000 (married), Rp54.000.000 (wife whose income is joined), Rp4.500.000 per dependant "paling banyak 3
  (tiga) orang"; the Penjelasan of Pasal 7 (1) worked example: a husband with a wife employed by one employer and four
  children gets "Rp72.000.000,00 {Rp54.000.000,00 + Rp4.500.000,00 + (3 x Rp4.500.000,00)}" while the wife gets
  "Rp54.000.000,00" at withholding (checked by `#guard`).
* PMK 101/PMK.010/2016 Pasal 1 (pajak.go.id page, sha256 97ad65b5…): the same PTKP amounts, "mulai berlaku pada Tahun
  Pajak 2016" (no later PTKP regulation found in the DGT's catalogue search for "penghasilan tidak kena pajak").
* PMK 168/2023 (sha256 ae7db3db…), Pasal 10 (2) "biaya jabatan … 5% (lima persen) dari penghasilan bruto, paling
  banyak Rp6.000.000,00 … setahun"; Pasal 11 (2) "biaya pensiun … 5% … paling banyak Rp2.400.000,00 … setahun";
  Pasal 8 (4) "penghasilan kena pajak … dibulatkan ke bawah hingga ribuan rupiah penuh"; Pasal 9 (2) a "bagi karyawati
  kawin, sebesar Penghasilan Tidak Kena Pajak untuk dirinya sendiri".
Unit: the husband's return carries the family PTKP; a wife's employment income from one employer is taxed apart with
her own PTKP (Penjelasan Pasal 7 (1)). Investment income (interest, dividends, rent, share sales) is subject to final
taxes set by government regulations that were not read: flagged and excluded. Employee JHT/JP are deducted; employee health is reported separately and is not deductible.
The detailed provisions and dated scope are recorded below.
-/

namespace IdTax
open TaxKernel

/-- Pasal 17 (1) a (UU 7/2021). -/
def sched : Schedule :=
  Schedule.ofList [(0, 500), (60000000, 1500), (250000000, 2500), (500000000, 3000), (5000000000, 3500)]

def ptkpSelf : Int := 54000000
def ptkpMarried : Int := 4500000
def ptkpDependant : Int := 4500000
def maxDependants : Nat := 3

def ptkp (married : Bool) (deps : Nat) : Int :=
  ptkpSelf + (if married then ptkpMarried else 0) + ptkpDependant * (min deps maxDependants : Nat)

/- The Penjelasan example: husband, wife employed elsewhere, four children: 72 000 000; joined: 126 000 000. -/
#guard ptkp true 4 = 72000000 ∧ ptkp true 4 + ptkpSelf = 126000000

def jabatan (gross : Int) : Int := min 6000000 (divR .down (500 * gross) BP)
def pensiun (gross : Int) : Int := min 2400000 (divR .down (500 * gross) BP)

/- PMK 168/2023 Pasal 5 (3): the employee's income includes "d. pembayaran iuran jaminan kecelakaan kerja dan iuran
jaminan kematian ... yang dibayarkan oleh pemberi kerja; e. pembayaran iuran jaminan pemeliharaan kesehatan ... yang
dibayarkan oleh pemberi kerja; f. pembayaran premi asuransi kesehatan, asuransi kecelakaan kerja, asuransi jiwa ...
yang dibayarkan oleh pemberi kerja"; Pasal 10 (1) b: deductible "iuran terkait program pensiun dan hari tua, yang
terkait dengan gaji, yang dibayar oleh Pegawai melalui pemberi kerja" (JHT, JP). The following optional overrides are in basis points of wages:
`idEmployerInsuranceRate` (employer-paid JKK + JKM + health contributions and premiums) and `idEmployeeRetirementRate`
(employee JHT + JP). These combined-rate overrides are uncapped; the ordinary2025 default below applies separate statutory component caps. -/
/-- Employee contributions, compulsory for workers of employers other than the state (W4, texts from JDIH Kemnaker,
): PP 46/2015 Pasal 16 (1) "Iuran JHT ... sebesar 5,7% ... dari Upah, dengan ketentuan: a. 2% (dua persen)
ditanggung oleh Pekerja" (pp46_2015.pdf, sha256 ac289e99...); PP 45/2015 Pasal 28 (1) "Iuran Jaminan Pensiun wajib
dibayarkan setiap bulan", (3) b "1% (satu persen) dari upah ditanggung oleh Peserta"; Pasal 29 (2) "Batas paling tinggi
Upah ... untuk tahun 2015 ditetapkan sebesar Rp7.000.000,00 ... setiap bulan", (3)-(4) adjusted every year by BPJS
Ketenagakerjaan by 1 + the previous year's GDP growth and announced by it (pp45_2015.pdf, sha256 cadb2b02...). The
2025 indexed monthly ceiling is Rp10,547,400 in the official BPJS Ketenagakerjaan Penerima Upah contribution
table (held official capture). Its article of 17 December 2025
rounds this to Rp10,547,000. The precise contributor table supplies the 2025 default; idJpWageCapMonthly
remains an override. This annual calculation uses one monthly ceiling throughout the year; the within-year
effective-month sequence is not established here. Other-year defaults are unchanged and remain unverified. `idEmployeeRetirementRate` (W2) still overrides JHT + JP with one uncapped rate. -/
structure Bpjs where
  employerRate : Int := 0
  employerHealthRate : Int := 0
  employerHealthCapMonthly : Int := 12000000
  override : Option Int := none
  jhtRate : Int := 200
  jpRate : Int := 100
  jpCapMonthly : Int := 7000000

/-- PMK168/2023 arts5(3)(d)-(f),8: taxable employer JKK/JKM and health premiums.
The explicit idWagesExcludeEmployerInsurance cash-wage profile for an ordinary
low-risk 2025 employee agrees with IdGlobal.Social:
JKK0.24% + JKM0.3% (official BPJS contributor table), plus employer health4%
on at most12million per month (Perpres64/2020 arts30,32). The regional wage
floor is not inferred. Without the cash-wage profile, the established input is
taxable gross before only the separately supplied employer-premium additions. An explicitly supplied combined employer rate retains
its established meaning and replaces these default components. -/
def employerPaid (b : Bpjs) (w : Int) : Int :=
  divR .down (b.employerRate * pos w) BP +
    perPeriod 12 (fun m => divR .down
      (b.employerHealthRate * min (pos m) b.employerHealthCapMonthly) BP) (pos w)
/-- Employee JHT + JP for wages `w` paid evenly over 12 months. -/
def employeeRetirement (b : Bpjs) (w : Int) : Int :=
  match b.override with
  | some r => divR .down (r * pos w) BP
  | none => perPeriod 12 (fun m => divR .down (b.jhtRate * pos m) BP + divR .down (b.jpRate * min (pos m) b.jpCapMonthly) BP) w

/-- Net employment income: gross (wages + employer-paid insurance) less biaya jabatan on that gross, less the
employee's own pension / JHT contributions. -/
def empNeto (b : Bpjs) (w : Int) : Int :=
  if w ≤ 0 then 0 else
  let g := w + employerPaid b w
  pos (g - jabatan g - employeeRetirement b w)

/-- Net income of one person (employment + pension + business net). -/
def neto (b : Bpjs) (a : Adult) : Int :=
  empNeto b a.wages + pos (a.pension - pensiun a.pension) + a.selfEmployment

/- Without the inputs the employment net is wages less biaya jabatan, as before; with 0.54 % employer JKK + JKM
+ 4 % health and 3 % employee JHT + JP on 120 million: gross 125.448 million, jabatan 6 million, less 3.6 million. -/
#guard empNeto { jhtRate := 0, jpRate := 0 } 120000000 = 114000000
#guard empNeto { employerRate := 454, override := some 300 } 120000000 = 125448000 - 6000000 - 3600000
/- Default: 10 million a month: JHT 200,000 + JP 1 % of the capped 7,000,000 = 70,000 a month. -/
#guard employeeRetirement {} 120000000 = 12 * (200000 + 70000)

/-- W5 pattern A (2026-11-20): BPJS Kesehatan employee share. Perpres 82/2018 as amended by Perpres 64/2020
(peraturan.go.id/files/ps64-2020.pdf), Pasal 30 (1) "Iuran bagi Peserta PPU yaitu sebesar 5% (lima persen)
dari Gaji atau Upah per bulan ... b. 1% (satu persen) dibayar oleh Peserta"; Pasal 32 (1) "Batas paling tinggi Gaji atau
Upah per bulan ... Rp12.000.000,00"; (2) the lowest base is the regional minimum wage (not applied: region-specific).
Perpres 59/2024 (third amendment) leaves Pasal 30 and 32. Not deductible: PMK 168/2023 Pasal 10 (1) b deducts only the
pension / JHT contributions. Reported as employeeSocial only; input `"w5Contrib": false` drops it. -/
def kesehatanMonth (m : Int) : Int := divR .down (100 * min (pos m) 12000000) BP
def kesehatan (w : Int) : Int := perPeriod 12 kesehatanMonth (pos w)

#guard kesehatan 120000000 = 1200000 ∧ kesehatan 600000000 = 12 * 120000

def taxOn (pkp : Int) : Int := sched.tax Rule.unitDown (toMultiple .down 1000 (pos pkp))

def out (c : Canon) : Out :=
  let kids := c.nChildren
  let employerOverride := c.int? "idEmployerInsuranceRate"
  let standard2025 := c.year == 2025 && employerOverride.isNone &&
    (c.bool? "idWagesExcludeEmployerInsurance").getD false
  let b : Bpjs := { employerRate := employerOverride.getD (if standard2025 then 54 else 0),
                    employerHealthRate := if standard2025 then 400 else 0,
                    override := c.int? "idEmployeeRetirementRate",
                    jpCapMonthly := (c.int? "idJpWageCapMonthly").getD (if c.year == 2025 then 10547400 else 7000000) }
  let neto := neto b
  let a1 := c.adult1
  let (t, ti) : Int × Int := match c.adult2? with
    | none => let ti := pos (neto a1 - ptkp false kids); (taxOn ti, ti)
    | some a2 =>
      if c.married then
        -- wife (second adult) taxed apart on her employment income with her own PTKP; any other income joined
        let wifeEmp := empNeto b a2.wages
        let wifeOther := pos (a2.pension - pensiun a2.pension) + a2.selfEmployment
        let ti1 := pos (neto a1 + wifeOther - ptkp true kids - (if wifeOther > 0 && a2.wages = 0 then ptkpSelf else 0))
        let ti2 := pos (wifeEmp - ptkpSelf)
        (taxOn ti1 + taxOn ti2, ti1 + ti2)
      else
        let ti1 := pos (neto a1 - ptkp false kids)
        let ti2 := pos (neto a2 - ptkp false 0)
        (taxOn ti1 + taxOn ti2, ti1 + ti2)
  Out.make c "ID" "IDR" t
    (employeeSocial := sumInts (c.adults.map fun a => employeeRetirement b a.wages) +
      (if (c.bool? "w5Contrib").getD true then sumInts (c.adults.map fun a => kesehatan a.wages) else 0))
    (detail := [Out.d "taxableIncome" ti,
      Out.d "bpjsEmployerTaxableInsurance" (sumInts (c.adults.map fun a => employerPaid b a.wages)),
      Out.d "bpjsKesehatanEmployee" (if (c.bool? "w5Contrib").getD true then sumInts (c.adults.map fun a => kesehatan a.wages) else 0)])
    (unsupported := (if c.interest + c.dividends + c.capitalGains + c.rentalIncome ≠ 0 then
        ["interest, dividends, rent and share gains: final taxes under government regulations not read; excluded"] else []) ++
      ["BPJS: employee JHT 2 % (PP 46/2015 Pasal 16) and JP 1 % (PP 45/2015 Pasal 28) deducted (PMK 168/2023 Pasal 10 (1) b) and reported as employeeSocial; JP base capped at idJpWageCapMonthly, 2025 default Rp10,547,400 from the official BPJS contributor table, uniformly applied across12months; within-year ceiling dates not established; other-year legacy default Rp7,000,000 remains unverified; wages taken as Upah (basic + fixed allowances); employer-paid JKK/JKM/health contributions are income (Pasal 5 (3) d-f) 2025 explicit cash-wage profile idWagesExcludeEmployerInsurance=true includes employer JKK0.24% + JKM0.3% and separately capped health4% up to12million monthly (official BPJS table; Perpres64/2020 arts30,32); this profile means cash basic pay plus fixed allowances, excluding employer premiums, and assumes ordinary low-risk insurance; absent/false preserves the established taxable-gross input, with no inferred employer-premium addition; idEmployerInsuranceRate explicitly overrides all taxable employer premiums as one uncapped combined rate, including0 for no employer premiums; other years retain their prior default; occupation/risk class, insurance eligibility, actual premium variation and regional health-base floor require explicit facts; employee health contribution 1 % up to Rp12 million a month (Perpres 64/2020 Pasal 30, 32) reported, not deducted; its regional-minimum-wage floor not applied",
       "the wife's PTKP when her employment income must be joined with the husband's (Pasal 8 (2)-(3)) not modelled"])

def country : Country := { code := "ID", name := "Indonesia (PPh orang pribadi)", currency := "IDR", year := "2025", compute := out }

theorem sched_progressive : sched.progressive = true := by decide

end IdTax
