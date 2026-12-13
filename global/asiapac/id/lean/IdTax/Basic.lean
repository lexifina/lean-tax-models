import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Indonesia: Pajak Penghasilan of a resident individual (employee), tax year 2025

Statutes (pajak.go.id, the Directorate General of Taxes; files in `id/law/`):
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

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def ptkpSelf : Int := 54000000
def ptkpMarried : Int := 4500000
def ptkpDependant : Int := 4500000
def maxDependants : Nat := 3

def ptkp (married : Bool) (deps : Nat) : Int :=
  ptkpSelf + (if married then ptkpMarried else 0) + ptkpDependant * (min deps maxDependants : Nat)

/- The Penjelasan example: husband, wife employed elsewhere, four children: 72 000 000; joined: 126 000 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ptkp true 4 = 72000000 ∧ ptkp true 4 + ptkpSelf = 126000000

def jabatan (gross : Int) : Int := min 6000000 (divR .down (500 * gross) BP)
def pensiun (gross : Int) : Int := min 2400000 (divR .down (500 * gross) BP)

/- PMK 168/2023 Pasal 5 (3) d-e includes "pembayaran iuran jaminan kecelakaan kerja dan iuran jaminan kematian ... yang dibayarkan oleh pemberi kerja" and "pembayaran iuran jaminan pemeliharaan kesehatan ... yang dibayarkan oleh pemberi kerja" in a Pegawai Tetap's income; Pasal 10 (1) b keeps the employee-paid JHT/JP deduction. `idEmployerInsuranceRate` is an explicit combined basis-point override for all employer premiums. Without it, the 2025 and 2026 wage keys add class-based JKK + JKM and employer health premiums by default. The missing-class assumption is recorded in the output; `employerRiskClass` on each adult overrides it. -/
/-- Employee contributions, compulsory for workers of employers other than the state (W4, texts from JDIH Kemnaker,
`id/law/w4/`): PP 46/2015 Pasal 16 (1) "Iuran JHT ... sebesar 5,7% ... dari Upah, dengan ketentuan: a. 2% (dua persen)
ditanggung oleh Pekerja" (pp46_2015.pdf, sha256 ac289e99...); PP 45/2015 Pasal 28 (1) "Iuran Jaminan Pensiun wajib
dibayarkan setiap bulan", (3) b "1% (satu persen) dari upah ditanggung oleh Peserta"; Pasal 29 (2) "Batas paling tinggi
Upah ... untuk tahun 2015 ditetapkan sebesar Rp7.000.000,00 ... setiap bulan", (3)-(4) adjusted every year by BPJS
Ketenagakerjaan by 1 + the previous year's GDP growth and announced by it (pp45_2015.pdf, sha256 cadb2b02...). The
2025 indexed monthly ceiling is Rp10,547,400 in the official BPJS Ketenagakerjaan Penerima Upah contribution
table (held official capture y2026/research/src/id/h7/bpjs_penerima-upah.html). Its article of 17 December 2025
rounds this to Rp10,547,000. The precise contributor table supplies the 2025 default; idJpWageCapMonthly
remains an override. This annual calculation uses one monthly ceiling throughout the year; the within-year
effective-month sequence is not established here. Other-year defaults are unchanged and remain unverified. `idEmployeeRetirementRate` (W2) still overrides JHT + JP with one uncapped rate. -/
structure Bpjs where
  employerRate : Option Int := none
  employerHealthRate : Int := 0
  employerHealthCapMonthly : Int := 12000000
  override : Option Int := none
  jhtRate : Int := 200
  jpRate : Int := 100
  jpCapMonthly : Int := 7000000
  /-- the cap of March to December when it differs from January-February (0: one cap all year) -/
  jpCapLateMonthly : Int := 0

/-- PP 44/2015 Pasal 16 (1) rate words: "tingkat risiko sangat rendah: 0,24%", "rendah: 0,54%",
"sedang: 0,89%", "tinggi: 1,27%", "sangat tinggi: 1,74% dari Upah sebulan". Pasal 16 (2) assigns each
company by Lampiran I; it sets no rate for an omitted class. PP 49/2023 Pasal 16A (2)-(3) keeps the original
rates for wage recipients not registered in JKP, and recomposes them only for participants required and
registered in JKP. The absent-class fallback to very low/class I below is an explicit modelling assumption. -/
def employerRiskClassInput (c : HouseholdLine) (adultIndex : Nat) : Option String :=
  match (TaxKernel.K.«adults».arr c.raw)[adultIndex]? with
  | none => none
  | some a =>
    match a.getObjVal? TaxKernel.K.«employerRiskClass».name with
    | .ok (.str cls) => some cls
    | .ok (.num n) => some (toString (numToInt n))
    | .ok _ => some ""
    | .error _ => none

def employerJkkRateForClass (cls : String) : Option Int :=
  match cls with
  | "1" => some 24
  | "I" => some 24
  | "2" => some 54
  | "II" => some 54
  | "3" => some 89
  | "III" => some 89
  | "4" => some 127
  | "IV" => some 127
  | "5" => some 174
  | "V" => some 174
  | _ => none

def employerJkkRateForAdult (c : HouseholdLine) (adultIndex : Nat) : Option Int :=
  match employerRiskClassInput c adultIndex with
  | some cls => employerJkkRateForClass cls
  | none =>
    -- PP 44/2015 Pasal 16(1)(b): "tingkat risiko rendah: 0,54% ... dari Upah sebulan".
    -- The household-level risk fact applies only when the adult has no stated class.
    match c.raw.getObjVal? TaxKernel.K.«idJkkRiskLevel».name with
    | .ok (.str "sangat rendah") => some 24
    | .ok (.str "rendah") => some 54
    | .ok (.str "sedang") => some 89
    | .ok (.str "tinggi") => some 127
    | .ok (.str "sangat tinggi") => some 174
    | .ok _ => none
    | .error _ => some 24

/-- PMK 168/2023 Pasal 5 (3) d-e makes employer-paid JKK, JKM and health premiums income.
PP 44/2015 Pasal 18 (1) says JKM is "sebesar 0,30% ... dari Upah sebulan"; the employer pays it under Pasal 18 (2).
Perpres 64/2020 Pasal 30 (1) a says "4% ... dibayar oleh Pemberi Kerja" and Pasal 32 (1) caps monthly
PPU wages at "Rp12.000.000,00". JKK/JKM and health are calculated per month, then summed for the year. -/
def employerPaid (b : Bpjs) (w : Int) (jkkRate : Option Int) : Int :=
  match b.employerRate with
  | some r => divR .down (r * pos w) BP
  | none =>
      perPeriod 12 (fun m => divR .down (jkkRate.getD 0 * pos m) BP + divR .down (30 * pos m) BP) (pos w) +
      perPeriod 12 (fun m => divR .down
        (b.employerHealthRate * min (pos m) b.employerHealthCapMonthly) BP) (pos w)
/-- Employee JHT + JP for wages `w` paid evenly over 12 months. -/
def employeeRetirement (b : Bpjs) (w : Int) : Int :=
  match b.override with
  | some r => divR .down (r * pos w) BP
  | none => perPeriod 12 (fun m => divR .down (b.jhtRate * pos m) BP + divR .down (b.jpRate * min (pos m) b.jpCapMonthly) BP) w +
      -- 2 Dec 2026: PP 45/2015 Pasal 29 (2)-(4): the JP wage cap is adjusted every year from
      -- March; the ten later months take the later cap.
      (if b.jpCapLateMonthly > 0 then
        10 * (divR .down (b.jpRate * min (pos (w / 12)) b.jpCapLateMonthly) BP - divR .down (b.jpRate * min (pos (w / 12)) b.jpCapMonthly) BP)
       else 0)

/- Net employment income: gross (cash wages + employer-paid insurance + taxable noncash benefits),
less biaya jabatan on gross and the employee's own pension / JHT contributions on cash wages. -/
/-- PMK 168/2023 Pasal 10(2): "biaya jabatan ... 5% ... dari penghasilan bruto".
PP 44/2015 Pasal 1(9) defines Upah as "dinyatakan dalam bentuk uang"; a noncash
employment benefit enters taxable gross, but not the cash wage base for BPJS. -/
def empNetoWithBenefit (b : Bpjs) (w : Int) (jkkRate : Option Int) (benefit : Int) : Int :=
  if w ≤ 0 && benefit ≤ 0 then 0 else
  let g := pos w + employerPaid b w jkkRate + pos benefit
  pos (g - jabatan g - employeeRetirement b w)

def empNeto (b : Bpjs) (w : Int) (jkkRate : Option Int) : Int :=
  empNetoWithBenefit b w jkkRate 0

/-- Net income of one person (employment + pension + business net). -/
def neto (b : Bpjs) (a : Adult) (jkkRate : Option Int) : Int :=
  empNeto b a.wages jkkRate + pos (a.pension - pensiun a.pension) + a.selfEmployment

def bpjsFor (c : HouseholdLine) : Bpjs :=
  let employerOverride := c.int? "idEmployerInsuranceRate"
  let standardPayrollYear := c.year == 2025 || c.year == 2026
  { employerRate := match employerOverride with
      | some r => some r
      | none => if standardPayrollYear then none else some 0,
    employerHealthRate := if standardPayrollYear && employerOverride.isNone then 400 else 0,
    override := c.int? "idEmployeeRetirementRate",
    -- 2026: BPJS Ketenagakerjaan letter B/1226/022026 (the source of the model's own 2026 employer JP line, yearly cap
    -- 131,957,800): Rp 10,547,400 a month in January-February, Rp 11,086,300 from March.
    jpCapMonthly := (c.int? "idJpWageCapMonthly").getD (if c.year == 2025 || c.year == 2026 then 10547400 else 7000000),
    jpCapLateMonthly := if c.year == 2026 && (c.int? "idJpWageCapMonthly").isNone then 11086300 else 0 }

def employerRiskClassNotes (c : HouseholdLine) : List String :=
  c.adults.zipIdx.flatMap fun (a, k) =>
    if a.wages ≤ 0 then [] else
      match employerRiskClassInput c k with
      | none =>
          match c.raw.getObjVal? TaxKernel.K.«idJkkRiskLevel».name with
          | .ok (.str level) => [s!"BPJS JKK: adult {k + 1}: household risk level {level} used under PP 44/2015 Pasal 16(1); no adult class stated"]
          | .ok _ => [s!"BPJS JKK: adult {k + 1}: household risk level unread; JKK not computed"]
          | .error _ => [s!"BPJS JKK: adult {k + 1}: employerRiskClass absent; PP 44/2015 sets no absent-class default; very low risk/class I (0.24%) assumed"]
      | some cls => if (employerJkkRateForClass cls).isSome then [] else
          [s!"BPJS JKK: adult {k + 1}: employerRiskClass {cls} is not one of I-V; JKK not computed"]

/-- The stored household input has no employerRiskClass on these wage rows. -/
private def employerProbe (year : Nat) (cls : String) : HouseholdLine :=
  match Lean.Json.parse ("{\"id\":\"t\",\"year\":" ++ toString year ++ ",\"adults\":[{\"wages\":120000000" ++ (if cls == "" then "" else ",\"employerRiskClass\":\"" ++ cls ++ "\"") ++ "}]}") with
  | .ok j => (match parseCanon j with | .ok c => c | .error _ => default)
  | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerJkkRateForClass "I" == some 24
#guard employerJkkRateForClass "II" == some 54
#guard employerJkkRateForClass "III" == some 89
#guard employerJkkRateForClass "IV" == some 127
#guard employerJkkRateForClass "V" == some 174
#guard employerJkkRateForAdult (employerProbe 2025 "") 0 == some 24
#guard employerJkkRateForAdult (employerProbe 2025 "5") 0 == some 174
#guard employerJkkRateForAdult (employerProbe 2025 "unknown") 0 == none
#guard employerPaid (bpjsFor (employerProbe 2025 "")) 120000000 (employerJkkRateForAdult (employerProbe 2025 "") 0) == 5448000
#guard employerPaid (bpjsFor (employerProbe 2026 "")) 120000000 (employerJkkRateForAdult (employerProbe 2026 "") 0) == 5448000
#guard employerPaid (bpjsFor (employerProbe 2025 "")) 240000000 (employerJkkRateForAdult (employerProbe 2025 "") 0) == 7056000
#guard employerPaid (bpjsFor (employerProbe 2026 "")) 240000000 (employerJkkRateForAdult (employerProbe 2026 "") 0) == 7056000
#guard employerJkkRateForAdult (employerProbe 2026 "V") 0 == some 174
#guard employerPaid (bpjsFor (employerProbe 2026 "V")) 120000000 (employerJkkRateForAdult (employerProbe 2026 "V") 0) == 7248000
#guard employerPaid (bpjsFor (employerProbe 2025 "V")) 120000000 (employerJkkRateForAdult (employerProbe 2025 "V") 0) == 7248000
#guard empNeto ({ jhtRate := 0, jpRate := 0, employerHealthRate := 400 }) 120000000 (some 24) == 119448000
#guard empNeto ({ employerRate := some 454, override := some 300 }) 120000000 (some 24) == 115848000
/- Default: 10 million a month: JHT 200,000 + JP 1 % of the capped 7,000,000 = 70,000 a month. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employeeRetirement {} 120000000 = 12 * (200000 + 70000)

/-- W5 pattern A (2026-11-20): BPJS Kesehatan employee share. Perpres 82/2018 as amended by Perpres 64/2020
(peraturan.go.id/files/ps64-2020.pdf, `id/law/w5/`), Pasal 30 (1) "Iuran bagi Peserta PPU yaitu sebesar 5% (lima persen)
dari Gaji atau Upah per bulan ... b. 1% (satu persen) dibayar oleh Peserta"; Pasal 32 (1) "Batas paling tinggi Gaji atau
Upah per bulan ... Rp12.000.000,00"; (2) the lowest base is the regional minimum wage (not applied: region-specific).
Perpres 59/2024 (third amendment) leaves Pasal 30 and 32. Not deductible: PMK 168/2023 Pasal 10 (1) b deducts only the
pension / JHT contributions. Reported as employeeSocial only; input `"w5Contrib": false` drops it. -/
def kesehatanMonth (m : Int) : Int := divR .down (100 * min (pos m) 12000000) BP
def kesehatan (w : Int) : Int := perPeriod 12 kesehatanMonth (pos w)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kesehatan 120000000 = 1200000 ∧ kesehatan 600000000 = 12 * 120000

def taxOn (pkp : Int) : Int := sched.tax Rule.unitDown (toMultiple .down 1000 (pos pkp))

/-- Cover layer passes a taxable noncash benefit separately from cash wages (PMK 168/2023 Pasal 5(1), 10(2)). -/
def coverBenefitForAdult (c : HouseholdLine) (i : Nat) : Int :=
  match (TaxKernel.K.«adults».arr c.raw)[i]? with
  | none => 0
  | some a =>
    match a.getObjVal? TaxKernel.K.«idCoverBenefitsInKind».name with
    | .ok (.num n) => pos (numToInt n)
    | _ => 0

/-- PP 44/2015 arts. 11 (1), 20 (1)-(3) and Lampiran II (not amended on these points by PP 82/2019 or PP 49/2023;
the JKK relief of PP 7/2025 and PP 36/2025 is for labour-intensive employers only): a non-wage-earner participant
(Peserta bukan penerima Upah) pays JKK at the nominal amount of the Lampiran II band of the monthly income (1 % of the
band's set income, Rp 10,000 up to Rp 207,000) and JKM of Rp 6,800 a month. Monthly JKK of income `m`. -/
def bpuJkk (m : Int) : Int :=
  if m < 1100000 then 10000
  else if m < 2700000 then (1200000 + 200000 * ((m - 1100000) / 200000)) / 100
  else if m < 8200000 then (2950000 + 500000 * ((m - 2700000) / 500000)) / 100
  else if m < 20200000 then (8700000 + 1000000 * ((m - 8200000) / 1000000)) / 100
  else 207000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bpuJkk 1000000 == 10000 && bpuJkk 2500000 == 26000 && bpuJkk 6900000 == 69500 && bpuJkk 31250000 == 207000

def out (c : HouseholdLine) : Out :=
  let kids := c.nChildren
  let b := bpjsFor c
  let netoAdult0 := fun (i : Nat) (a : Adult) =>
    empNetoWithBenefit b a.wages (employerJkkRateForAdult c i) (coverBenefitForAdult c i) +
      pos (a.pension - pensiun a.pension) + a.selfEmployment -
      -- 2 Dec 2026: PMK 168/2023 Pasal 10 (1) b: "iuran terkait program pensiun dan hari tua"
      -- paid to an approved pension fund reduce the gross employment income; the household's pensionContributions are
      -- the first adult's (one contributor), at most the wages.
      (if i = 0 then min (pos c.pensionContributions) (pos a.wages) else 0)
  -- 3 Dec 2026: PP 60/2010 Pasal 1 (1): "Zakat atau sumbangan keagamaan yang sifatnya wajib yang dapat dikurangkan dari
  -- penghasilan bruto" (zakat paid to a badan or lembaga amil zakat formed or approved by the Government, or an obligatory
  -- religious donation to an approved religious body; Pasal 2: not when paid elsewhere); PMK 168/2023 Pasal 10 (1) c for a
  -- permanent employee paying through the employer. Household key idZakatPaid (rupiah): the first adult's such payments.
  let netoAdult := fun (i : Nat) (a : Adult) =>
    netoAdult0 i a - (if i = 0 then min (pos ((c.int? "idZakatPaid").getD 0)) (pos (netoAdult0 i a)) else 0)
  let a1 := c.adult1
  let (t, ti) : Int × Int := match c.adult2? with
    | none => let ti := pos (netoAdult 0 a1 - ptkp c.married kids); (taxOn ti, ti) -- PMK 101/PMK.010/2016 Pasal 1(b): "tambahan untuk Wajib Pajak yang kawin"
    | some a2 =>
      let a1NoIncome := a1.wages <= 0 && a1.selfEmployment <= 0 && a1.pension <= 0 && coverBenefitForAdult c 0 <= 0
      if c.married && c.year >= 2024 && a1NoIncome then
        -- UU No. 7 Tahun 2021 (HPP) amending UU PPh Pasal 7 ayat (1) huruf a, b, d (effective tax year 2022)
        -- and PMK No. 168 Tahun 2023 Pasal 9 ayat (3) (effective 1 January 2024, Pasal 25):
        -- "Dalam hal karyawati kawin dapat menunjukkan keterangan tertulis dari pemerintah daerah setempat
        -- serendah-rendahnya kecamatan yang menyatakan bahwa suaminya tidak menerima atau memperoleh penghasilan,
        -- besarnya Penghasilan Tidak Kena Pajak merupakan Penghasilan Tidak Kena Pajak untuk dirinya sendiri ditambah
        -- Penghasilan Tidak Kena Pajak untuk status kawin dan Penghasilan Tidak Kena Pajak untuk anggota keluarga
        -- sedarah dan/ atau keluarga semenda dalam garis keturunan lurus serta anak angkat yang menjadi tanggungan
        -- sepenuhnya."
        -- When the first adult has no income, the earning spouse receives the married and dependant PTKP (K/x)
        -- regardless of adult order (the local-government certificate condition is not a schema input and is
        -- treated as satisfied when the other spouse has zero income; UU PPh Pasal 7(1)(c) Rp54,000,000 joined-spouse
        -- addition applies only when both spouses have income joined).
        let ti := pos (netoAdult 1 a2 - ptkp true kids)
        (taxOn ti, ti)
      else if c.married && (pos (a2.pension - pensiun a2.pension) + a2.selfEmployment > 0) then
        -- 2 Dec 2026: UU PPh Pasal 8 (1): the wife's employment income is left out of the
        -- joint assessment only when her income is "semata-mata diterima atau diperoleh dari satu pemberi kerja";
        -- with any other income all of it is joined to the husband's, with the Rp 54,000,000 addition for a wife
        -- whose income is joined (PMK 101/PMK.010/2016 Pasal 1 c).
        let ti := pos (netoAdult 0 a1 + netoAdult 1 a2 - ptkp true kids - ptkpSelf)
        (taxOn ti, ti)
      else if c.married then
        -- wife (second adult) taxed apart on her employment income with her own PTKP; any other income joined
        let wifeEmp := empNetoWithBenefit b a2.wages (employerJkkRateForAdult c 1) (coverBenefitForAdult c 1)
        let wifeOther := pos (a2.pension - pensiun a2.pension) + a2.selfEmployment
        let ti1 := pos (netoAdult 0 a1 + wifeOther - ptkp true kids - (if wifeOther > 0 && a2.wages = 0 then ptkpSelf else 0))
        let ti2 := pos (wifeEmp - ptkpSelf)
        (taxOn ti1 + taxOn ti2, ti1 + ti2)
      else
        let ti1 := pos (netoAdult 0 a1 - ptkp false kids)
        let ti2 := pos (netoAdult 1 a2 - ptkp false 0)
        (taxOn ti1 + taxOn ti2, ti1 + ti2)
  Out.make c "ID" "IDR" t
    (employeeSocial := sumInts (c.adults.map fun a => employeeRetirement b a.wages) +
      (if (c.bool? "w5Contrib").getD true then sumInts (c.adults.map fun a => kesehatan a.wages) else 0) +
      -- BPU JKK + JKM for adults with idBpuParticipant true and selfEmployment, 2026
      (let rawAs := (TaxKernel.K.«adults».arr c.raw).toList
       if c.year != 2026 then 0 else sumInts (c.adults.zipIdx.map fun (a, i) =>
         if a.selfEmployment > 0 && TaxKernel.K.«idBpuParticipant».bool (rawAs.getD i Lean.Json.null) then
           12 * (bpuJkk (a.selfEmployment / 12) + 6800) else 0)))
    (detail := [Out.d "taxableIncome" ti,
      Out.d "bpjsEmployerTaxableInsurance" (sumInts (c.adults.zipIdx.map fun (a, i) => employerPaid b a.wages (employerJkkRateForAdult c i))),
      Out.d "bpjsKesehatanEmployee" (if (c.bool? "w5Contrib").getD true then sumInts (c.adults.map fun a => kesehatan a.wages) else 0)])
    (unsupported := (if c.interest + c.dividends + c.capitalGains + c.rentalIncome ≠ 0 then
        ["1.x PIT line excludes interest, dividends, rent and aggregate capitalGains; global families may assess them separately"] else []) ++
      (if c.year == 2025 || c.year == 2026 then
        (if b.employerRate.isNone then employerRiskClassNotes c else []) ++
        ["BPJS employer-paid JKK/JKM and health premiums are included in gross under PMK 168/2023 Pasal 5 (3) d-e; positive wage rows are treated as private-sector Pegawai Tetap / PPU; default assumes no PP 49/2023 JKP recomposition or arrears status and no PP 7/2025 / PP 36/2025 labor-intensive JKK relief because registration, arrears, industry, employer size and relief months are not household inputs; health base floor at the regional UMK is not modelled"] else []) ++
      ["BPJS: employee JHT 2 % (PP 46/2015 Pasal 16) and JP 1 % (PP 45/2015 Pasal 28) deducted (PMK 168/2023 Pasal 10 (1) b) and reported as employeeSocial; JP base capped at idJpWageCapMonthly, 2025 default Rp10,547,400 from official BPJS contributor table uniformly applied across 12 months; within-year ceiling dates not established; other-year legacy default Rp7,000,000 remains unverified; wages taken as Upah (basic + fixed allowances); `idEmployerInsuranceRate` explicitly overrides all employer premiums as one uncapped combined rate; employee health contribution 1 % up to Rp12,000,000 monthly reported, not deducted; regional-minimum-wage floor not applied",
       "the wife's PTKP when her employment income must be joined with the husband's (Pasal 8 (2)-(3)) not modelled"])

def country : Country := { code := "ID", name := "Indonesia (PPh orang pribadi)", currency := "IDR", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

private def marriedPairProbe (year : Nat) (w1 w2 : Int) (nKids : Nat) : HouseholdLine :=
  let kidsJson := String.intercalate "," (List.replicate nKids "{\"age\":10}")
  let js := "{\"id\":\"t\",\"year\":" ++ toString year ++ ",\"married\":true,\"adults\":[{\"age\":45,\"wages\":" ++ toString w1 ++ "},{\"age\":45,\"wages\":" ++ toString w2 ++ "}],\"children\":[" ++ kidsJson ++ "]}"
  match Lean.Json.parse js with
  | .ok j => (match parseCanon j with | .ok c => c | .error _ => default)
  | .error _ => default

-- PMK 168/2023 Pasal 9 ayat (3): married one-earner couple receives K/x PTKP regardless of adult order (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out (marriedPairProbe 2025 0 80000000 0)).incomeTax == (out (marriedPairProbe 2025 80000000 0 0)).incomeTax
#guard (out (marriedPairProbe 2026 0 80000000 0)).incomeTax == (out (marriedPairProbe 2026 80000000 0 0)).incomeTax
#guard (out (marriedPairProbe 2025 0 80000000 0)).incomeTax == 927500
#guard (out (marriedPairProbe 2026 0 80000000 0)).incomeTax == 927500
#guard (out (marriedPairProbe 2025 0 80000000 2)).incomeTax == (out (marriedPairProbe 2025 80000000 0 2)).incomeTax
#guard (out (marriedPairProbe 2026 0 80000000 2)).incomeTax == (out (marriedPairProbe 2026 80000000 0 2)).incomeTax
-- Ordinary two-earner married household unchanged (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out (marriedPairProbe 2025 80000000 40000000 0)).incomeTax == 927500
#guard (out (marriedPairProbe 2026 80000000 40000000 0)).incomeTax == 927500

end IdTax
