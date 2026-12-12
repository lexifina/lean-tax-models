import GrGlobal.Pit
import TaxKernel.Global2.TransferX
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# GR 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (ν. 2961/2001 (φόρος κληρονομιών, δωρεών)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)


## 4300 Φόρος κληρονομιών και δωρεών (pass 6)
Source: PwC Worldwide Tax Summaries, Greece, Individual - Other taxes, accessed 2025-06-17 (an archived copy; `law/pwc_indother_wb2025.txt`).
* category Α' (spouse, children, grandchildren, parents): the first EUR 150 000 free, then 1 % up to 300 000, 5 % up to 600 000 and 10 % above
* category Β' (siblings, nephews and nieces, uncles, grandparents, great-grandchildren, step-children, in-laws): EUR 30 000 free, then 5 % up to 100 000, 10 % up to 300 000 and 20 % above
* category Γ' (all other relatives and non-relatives): EUR 6 000 free, then 20 % up to 72 000, 30 % up to 267 000 and 40 % above
* each heir is taxed on the share received, by the heir's category; immovables abroad are outside the tax
* donations are taxed on the donee by the same scales; a parental grant has EUR 800 000 free (not computed: see the unsupported line)
* Hand check: a child inheriting EUR 1 000 000: 1 % x 150 000 + 5 % x 300 000 + 10 % x 400 000 = 1 500 + 15 000 + 40 000 = 56 500

* **4200 not levied (cited, gap pass, grade B)**: European Commission TEDB, GR: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 838, 210, 3561, 216, 6961, 215, 222, 223, 961, 1141, 6960): the TEDB lists Greece's taxes in force on 1.7.2025 (road tax, inheritance and gift tax, ΕΝ.Φ.Ι.Α., registration tax, digital transaction fee, insurance premium tax, stamp duties, real estate transfer tax, mobile services tax, luxury tax, climate crisis resilience fee); ΕΝ.Φ.Ι.Α. is a tax on immovable property (4100), and none is levied on net wealth (OECD Interpretative Guide § 51: 4200 covers taxes levied regularly on net wealth, i.e. on a wide range of assets net of debt) (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))

* **4200: absence withdrawn (gap pass 2)**: gap pass 2: the cited absence of the gap pass (TEDB list read against the guide) is withdrawn: OECD Revenue Statistics detailed table (sdmx.oecd.org, OECD.CTP.TPS DSD_REV_OECD@DF_REVGRC v2.0, fetched 2026-11-22 with a plain research user-agent, copy `tools/in_gap2/oecd/GRC.csv`, SHA256SUMS; general government S13; 2025 not yet published) books revenue under heading 4200: heading 4200 total 1 157, 1 295, 1 308 million EUR in 2021-2023 (unnamed); the national taxes behind it not read
-/

namespace GrGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- ν. 2961/2001 (Κώδικας φορολογίας κληρονομιών, δωρεών, γονικών παροχών), scales of categories Α', Β', Γ' (art. 29 and 44, as stated by PwC; the act itself not read) -/
def p6grKlirClass : Relation → Nat
  | .spouse => 0
  | .child => 0
  | .grandchild => 0
  | .parent => 0
  | .sibling => 1
  | .nieceNephew => 1
  | .otherRelative => 1  -- ν. 2961/2001 art. 29 par. 1(β): Category Β' as the conservative unknown-degree mapping
  | _ => 2
/-- ν. 5219/2025 (ΦΕΚ Α' 130/18.07.2025) arts. 78(1), 79(1), 79(4), 75(3) (codifying ν. 2961/2001 arts. 29, 44):
`otherRelative` is treated as Category Β' (ν. 2961/2001 art. 29 par. 1(β); allowance 30,000 €, rates 5%/10%/20%) —
the more conservative of the two unknown-degree categories, and the one the referee tool consistently applies.
`charity` needs art. 75(3) qualification for art. 79(4) 0.5 % autonomous tax; unmodelled classes get no charge (0). -/
def p6grKlir : InheritanceTax :=
  { name := "Φόρος κληρονομιών και δωρεών", classOf := p6grKlirClass,   classes := [{ allowance := 150000, sched := Schedule.ofList [(0, 100), (150000, 500), (450000, 1000)] },   { allowance := 30000, sched := Schedule.ofList [(0, 500), (70000, 1000), (270000, 2000)] },   { allowance := 6000, sched := Schedule.ofList [(0, 2000), (66000, 3000), (261000, 4000)] }],   exemptRelations := [], lookbackYears := 0,   exemptValue := fun t => if (t.kind == .gift && t.relation == .child) || t.relation == .charity then pos t.statutoryValue else 0 }

-- provenance: property (well-formedness of the parameter record)
theorem p6grKlir_valid : TaxKernel.Global.InheritanceTax.wf p6grKlir = true := by decide

/-- Law5219/2025, Articles78(1),98(1): categoryA ordinary property gifts,
10% after the one-time800000EUR exemption. OfficialGazetteA130/18July2025:
https://ia37rg02wpsa01.blob.core.windows.net/fek/01/2025/20250100130.pdf .
Known residential property is distinct from monetary gifts with payment conditions. -/
def groupAHomeGift : InheritanceTax :=
  { p6grKlir with
    classes := [{ allowance := 800000, sched := Schedule.flat 1000 }]
    classOf := fun _ => 0
    exemptValue := fun _ => 0
    -- Ν. 5219/2025 art. 91 (ΦΕΚ Α' 130/18.07.2025): «Στην κτήση αιτία δωρεάς ή γονικής παροχής ... συνυπολογίζονται οι
    -- προγενέστερες δωρεές εν ζωή ή αιτία θανάτου και οι γονικές παροχές του ίδιου δωρητή προς τον ίδιο δωρεοδόχο ή
    -- του ίδιου γονέα προς το ίδιο τέκνο, εφόσον η φορολογική υποχρέωση γι' αυτές γεννήθηκε σε χρόνο που το δικαίωμα
    -- της Φορολογικής Διοίκησης δεν έχει παραγραφεί»: the earlier gifts stated on the record (transfers[].prior, the
    -- contract's prior-gift list) are added, so the 800 000 is used once; every prior gift stated is taken as not
    -- time-barred (art. 115 par. 3).
    lookbackYears := 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem groupAHomeGift_valid : TaxKernel.Global.InheritanceTax.wf groupAHomeGift = true := by decide

/-- Ν. 5219/2025 art. 98(2): «με συντελεστή σαράντα τοις εκατό (40%), για δικαιούχους που υπάγονται στη Γ’ κατηγορία». -/
def categoryCCashGift : InheritanceTax :=
  { p6grKlir with
    classes := [{ allowance := 0, sched := Schedule.flat 4000 }]
    classOf := fun _ => 0
    exemptValue := fun _ => 0 }

-- provenance: property (well-formedness of the parameter record)
theorem categoryCCashGift_valid : TaxKernel.Global.InheritanceTax.wf categoryCCashGift = true := by decide

/-- Ν.5219/2025 art.98(2), Gazette A130/18.07.2025 p.3270:
«με συντελεστή είκοσι τοις εκατό (20%), για δικαιούχους που υπάγονται στη Β’ κατηγορία».
Art.78(1): «οι αδελφοί, αμφιθαλείς ή ετεροθαλείς» and «οι συγγενείς εξ αίματος τρίτου βαθμού εκ πλαγίου».
Official https://ia37rg02wpsa01.blob.core.windows.net/fek/01/2025/20250100130.pdf,
SHA256 a7440f27be0a2f5ed0ebbebd6edfac360c30da6d5132e27c2fa089d729f7bcfc.
Same non-indexed monetary-gift rate for the 2025 and 2026 rule keys. -/
def categoryBCashGift : InheritanceTax :=
  { categoryCCashGift with classes := [{ allowance := 0, sched := Schedule.flat 2000 }] }

-- provenance: property (well-formedness of the parameter record)
theorem categoryBCashGift_valid : TaxKernel.Global.InheritanceTax.wf categoryBCashGift = true := by decide

/-- The canonical transfer's asset kind retains only generic `other` for cash; use the stated transfer field. -/
def transferIsCash (g : CanonGlobal) (i : Nat) : Bool :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  match (js.getD i Lean.Json.null).getObjVal? TaxKernel.K.«assetKind».name with
  | .ok (.str s) => s == "cash"
  | _ => false

def acquisitionCharges (g : CanonGlobal) : List Charge :=
  ((transfersX g).zipIdx).flatMap fun ((t, x), i) =>
    if t.kind == .gift && t.relation == .unrelated && transferIsCash g i then
      categoryCCashGift.charges [{ t with assessed := -1 }] "Ν. 5219/2025 arts. 78(1), 98(2): Category C monetary gift, 40% of the amount received"
    else if t.kind == .gift && (t.relation == .sibling || t.relation == .nieceNephew) && transferIsCash g i then
      categoryBCashGift.charges [{ t with assessed := -1 }] "Ν.5219/2025 arts.78(1),98(2): Category B monetary gift, 20% of the amount received"
    -- OWN2 2026-11-29: ν. 5219/2025 art. 98 (1) (ΦΕΚ Α' 130/18.07.2025, held in LH13/law/GR/kfp5219.txt): «Ειδικά η γονική παροχή ή η δωρεά
    -- προς τα πρόσωπα που υπάγονται στην Α’ κατηγορία της παρ. 1 του άρθρου 78 οποιουδήποτε περιουσιακού στοιχείου, καθώς και η γονική
    -- παροχή ή η δωρεά χρηματικών ποσών προς τα ως άνω πρόσωπα, η οποία διενεργείται με μεταφορά χρημάτων μέσω χρηματοπιστωτικών ιδρυμάτων,
    -- υπόκεινται σε φόρο, ο οποίος υπολογίζεται με συντελεστή δέκα τοις εκατό (10%), μετά την αφαίρεση εφάπαξ αφορολογήτου ποσού
    -- οκτακοσίων χιλιάδων (800.000) ευρώ». Any asset given to a Category A person, not only a home; deposits pass through a bank. A gift
    -- stated as `cash` keeps its former treatment (whether it went through a bank is not in the input; art. 98 (2) otherwise). 2025 and 2026.
    else if t.kind == .gift && p6grKlirClass t.relation == 0 && !transferIsCash g i then
      groupAHomeGift.charges [t] "Law5219/2025Arts78(1),98(1); categoryAordinarypropertygift10%above800000EUR; art.91: earlier gifts of the same donor stated in transfers[].prior are added; no additional relief applied; https://ia37rg02wpsa01.blob.core.windows.net/fek/01/2025/20250100130.pdf"
    else
      p6grKlir.charges [t] "Law2961/2001 historical inheritance classes; other gift-property and lifetime facts remain incomplete"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Φόρος κληρονομιών και δωρεών", covers := [.estate],
     run := fun args g prev =>
       acquisitionCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["GR 4300 Φόρος κληρονομιών και δωρεών: PwC Worldwide Tax Summaries, Greece, Individual - Other taxes, last reviewed 4 March 2025 (Internet Archive 2025-06-17) (grade B, pass 14)", "GR 4200 gap pass 2: cited absence withdrawn (OECD Revenue Statistics book revenue under 4200)"]

def transferUnsupported (g : CanonGlobal) : List String :=
  (if ((transfersX g).zipIdx).any (fun (tx, i) => tx.1.kind == .gift && tx.1.relation == .child && transferIsCash g i) then ["4300 parental grant (γονική παροχή, parent to child): EUR 800 000 tax-free with the category A' rates above it; the scale above the 800 000 is not stated clearly enough to compute, so a gift to a child is charged 0 here (grade C)"] else [])
  ++ (if g.transfers.any (fun t => t.relation == .charity) then ["4300 ν. 5219/2025 arts. 75(3), 79(4): 'charity' lacks art. 75(3) qualification for the 0.5 % autonomous rate: not charged"] else [])
  ++ (if g.transfers.any (fun t => t.relation == .otherRelative) then ["4300 ν. 2961/2001 art. 29 par. 1(β): 'otherRelative' modelled as Category Β' (allowance EUR 30,000; rates 5/10/20 %); actual degree (Category Β' vs Γ') is not in the input"] else [])
  ++ (if !g.transfers.isEmpty then ["4300 earlier gifts and parental grants from the same person, which the act adds to the later acquisition, are not looked back on; real estate at its objective value is not in the input (the value given stands in); disability reliefs not applied"] else [])

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  transferUnsupported g
  ++ (if true then ["4200 Taxes on net wealth (4200): not modelled (grade C: gap pass 2, OECD Revenue Statistics book revenue under 4200)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6grKlir.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6grKlir.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 56500
#guard p6grKlir.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6grKlir.tax { kind := .inheritance, value := 1000000, relation := .child } == 56500
#guard p6grKlir.tax { kind := .inheritance, value := 100000, relation := .sibling } == 3500
#guard p6grKlir.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 163500
#guard p6grKlir.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 21600
#guard p6grKlir.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 364900
#guard p6grKlir.tax { kind := .inheritance, value := 300000, relation := .child } == 1500
#guard p6grKlir.tax { kind := .inheritance, value := 600000, relation := .parent } == 16500
#guard p6grKlir.tax { kind := .inheritance, value := 300000, relation := .nieceNephew } == 23500
#guard p6grKlir.tax { kind := .inheritance, value := 267000, relation := .unrelated } == 71700
#guard p6grKlir.tax { kind := .inheritance, value := 267000, relation := .otherRelative } == 20200
#guard p6grKlir.tax { kind := .gift, value := 500000, relation := .child } == 0
#guard p6grKlir.tax { kind := .gift, value := 100000, relation := .sibling } == 3500
#guard categoryBCashGift.tax { kind := .gift, value := 50000, relation := .sibling } == 10000

end GrGlobal.Wealth
