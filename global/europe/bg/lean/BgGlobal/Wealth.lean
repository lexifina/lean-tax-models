import BgGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BG 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (ЗМДТ чл. 36-37 (данък върху наследствата, 0,4-6,6 %), чл. 44 (дарения)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4200 not levied (cited, pass 6, grade B)**: PwC Worldwide Tax Summaries, Bulgaria, Individual - Other taxes, accessed 2025-05-31 (an archived copy; `law/pwc_indother_wb2025.txt`): net wealth tax: none (PwC WWTS Individual - Other taxes, 2025-05-31 (an archived copy))

* **4300 Данък върху наследствата и даренията (pass 6 note, grade C)**: Закон за местните данъци и такси (ЗМДТ) чл. 29-38 (данък върху наследствата) and чл. 44-48 (данък при придобиване на имущества по дарение): ЗМДТ read in the Ministry of Finance's English text (minfin.bg, as amended to SG 8/2022; Internet Archive 2024-09-12): the surviving spouse and lineal heirs pay no inheritance tax (чл. 31 ал. 2); siblings and their children pay 0,4 to 0,8 % and all others 3,3 to 6,6 % of each share above BGN 250 000 (чл. 36); gifts: 0,4 to 0,8 % between siblings and their children and 3,3 to 6,6 % otherwise, on the assessed value (чл. 47 ал. 1), none between spouses or lineal relatives (чл. 44 ал. 6). The rate inside each range is fixed by the municipal council's ordinance (чл. 1 ал. 2): the Sofia ordinance (Наредба за определянето и администрирането на местните данъци на територията на Столична община) was not reached: sofia.bg and council.sofia.bg answer 403 to a non-browser client and no Internet Archive copy was found. Amendments after SG 8/2022 to чл. 31, 36, 44 and 47 not checked (minfin.bg English text of the ЗМДТ, upload 51250 (Internet Archive 2024-09-12, `bg/law/zmdt_en_minfin_wb20240912.pdf`))
-/

namespace BgGlobal.Wealth
open TaxKernel TaxKernel.Global

def giftName := "4300 Данък при придобиване по дарение"

def transferRecords (g : CanonGlobal) (kind : String) : List (Lean.Json × Nat) :=
  (TaxKernel.K.«transfers».arr g.raw).toList.zipIdx.filter fun (record, _) => TaxKernel.K.«kind».str record == kind

def directRelation (relation : String) : Bool :=
  ["spouse", "child", "grandchild", "parent", "grandparent", "lineal"].contains relation

/-- ЗМДТ чл. 47(1) т. 1 „от 0,4 до 0,8 на сто“ (basis points). -/
def giftRateNear : Int × Int := (40, 80)

/-- ЗМДТ чл. 47(1) т. 2 „от 3,3 до 6,6 на сто“ (basis points). -/
def giftRateOther : Int × Int := (330, 660)

def rateFor (record : Lean.Json) : Option Int := do
  let relation := TaxKernel.K.«relation».str record
  let near := ["sibling", "nieceNephew"].contains relation
  guard (near || ["unrelated", "cousin", "otherTaxable"].contains relation)
  guard (!(TaxKernel.K.«region».str record).isEmpty)
  let rate ← (record.getObjVal? TaxKernel.K.«municipalRateBp».name >>= Lean.Json.getInt?).toOption
  -- Q49-BG-MRRB-local-taxes.pdf, чл. 47(1): „в размер, определен от общинския съвет“;
  -- т. 1 „от 0,4 до 0,8 на сто - при дарение между братя и сестри и техните деца“;
  -- т. 2 „от 3,3 до 6,6 на сто - при дарение между лица извън посочените в т. 1“.
  guard (if near then giftRateNear.1 ≤ rate && rate ≤ giftRateNear.2 else giftRateOther.1 ≤ rate && rate ≤ giftRateOther.2)
  pure rate

def giftCharge (g : CanonGlobal) (record : Lean.Json) (index : Nat) : Option Charge := do
  let line := fun (base due : Int) => flatCharge .estate giftName due (base := base) (level := .local)
    (event := s!"gift {index + 1} {TaxKernel.K.«region».str record}") (statute := "ЗМДТ чл. 44–49")
  -- Чл. 44(6) „между роднини по права линия и между съпрузи“; 48(1) т. 5 „обичайните подаръци“.
  -- Other 48 claims require the statutory status, purpose and evidence under (2)–(4); input is the established exemption.
  if (g.entity == .household && directRelation (TaxKernel.K.«relation».str record)) ||
      TaxKernel.K.«customaryGift».bool record || TaxKernel.K.«art48Exempt».bool record then return line 0 0
  -- Чл. 45(2) „Когато приобретателят на имуществото е в чужбина, данъчно задължен е прехвърлителят.“
  let country := TaxKernel.K.«recipientCountry».str record
  guard (country.length == 2 && country.toList.all (fun letter => 'A' ≤ letter && letter ≤ 'Z'))
  if country != "BG" || TaxKernel.K.«agreedPayer».str record == "donor" then return line 0 0
  guard (["", "recipient"].contains (TaxKernel.K.«agreedPayer».str record))
  let kind := TaxKernel.K.«assetKind».str record
  guard (["cash", "securities", "realEstate", "movable"].contains kind)
  let rate ← rateFor record
  guard (g.entity != .company || rate ≥ giftRateOther.1)
  -- Чл. 46(1) „оценката на имуществото в евро към момента на прехвърлянето“ (MRRB, ДВ 70/2024 [*],
  -- euro introduction 1.1.2026); pre-euro “assessed value of the property in lev terms” (zmdt_en_minfin_wb20240912.pdf).
  -- 46(2) „ако тя е по-ниска от данъчната им оценка - по последната“; input art46Value is the statutory valuation,
  -- not necessarily the market value. Чл. 49(1) „общината по местонахождението на недвижимия имот ... по постоянния адрес“.
  let field := if kind == "cash" then "value" else "art46Value"
  let base ← (record.getObjVal? field >>= Lean.Json.getInt?).toOption
  guard (0 ≤ base)
  return line base ((base * rate + 5000) / 10000)

def giftFamily : Family :=
  { name := giftName, covers := [.estate], run := fun _ g _ => (transferRecords g "gift").filterMap fun (record, index) => giftCharge g record index }

def giftNotes (g : CanonGlobal) : List String :=
  (transferRecords g "gift").filterMap fun (record, index) =>
    if (giftCharge g record index).isNone then some s!"4300 gift {index + 1}: unassessed; need liable recipient, relationship, competent municipality and applicable rate, and cash or statutory art. 46 valuation; joint liability, vehicles and unclassified assets not assessed"
    else if TaxKernel.K.«agreedPayer».str record == "donor" || (!["", "BG"].contains (TaxKernel.K.«recipientCountry».str record)) then
      some s!"4300 gift {index + 1}: recipient view only; any donor liability or guarantee under art. 45 is not assessed here"
    else none

def families : List Family := [giftFamily]

def absent : List Absent :=
  [{ oecd := .wealth, why := "net wealth tax: none" }]

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  giftNotes g ++ (if (transferRecords g "inheritance").isEmpty then [] else ["4300 ЗМДТ чл. 29–43: inheritance not assessed"])


end BgGlobal.Wealth
