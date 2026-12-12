import TaxKernel.Global2
import IqTax.Legacy
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IQ: Capital income, non-bank/foreign interest, and gains of individuals (1100), 2025 & 2026

Primary official statutes:
* Income Tax Law No. 113 of 1982 as amended (`law/itl113.html`, `owners/IQ/law/iq_itl113_1982_gct.pdf`):
  - art. 2(1): «أرباح الأعمال التجارية أو التي لها صبغة تجارية والصنائع أو المهن بما فيها التعهدات والالتزامات» (business, profession, contracting/services);
  - art. 2(2): «كل مصدر آخر غير معفى بقانون وغير خاضع لأية ضريبة في العراق بشرط أن لا تكون حصة الربح بالرغم مما جاء في هذه المادة دخلا خاضعا للضريبة إذا كانت أية شركة قد نزلت أو يحق لها تنزيل الضريبة منها بموجب المادة الخامسة عشرة من هذا القانون» (every other source not exempted by law and not subject to another tax in Iraq; excludes dividends of Iraqi-registered companies taxed under art. 15(1));
  - art. 2(3): «الفوائد والعمولة والقطع وكذلك الأرباح الناجمة من احتراف المتاجرة بالأسهم والسندات» (interest, commission, discount, professional securities trading);
  - art. 2(4) as added by Law No. 48 of 2015 (`owners/IQ/law/iq_law48_2015_itl_amend.pdf`): real-estate transfers bear the standalone 3-6 % schedule modelled in `IqGlobal/Transfers.lean` (4400), so `.realEstate`, `.land` and `.home` are not stacked a second time here;
  - art. 5(1)-(4): resident Iraqi individuals are taxed on worldwide income («في العراق أو خارجه»); non-residents and non-Iraqi residents are not taxed on foreign-source income (art. 5(2)-(3)); foreign income tax paid is credited up to the Iraqi tax on that foreign income (art. 5(4));
  - art. 7(2): real-estate rental income subject to Real Estate Tax Law 162/1959 (4100) is exempt from income tax;
  - art. 7(6): retirement pensions and end-of-service gratuities are exempt;
  - art. 7(15): «دخل الأشخاص الطبيعيين من الفوائد عن ودائعهم وحساباتهم في المصارف وصناديق التوفير العراقية» (natural persons' interest on deposits in Iraqi banks and savings funds is exempt; loan interest from a company or other non-bank payer and foreign-bank interest remain taxable under arts. 2(3), 5(1)).
* Federal General Budget Law No. 13 of 2023 (`othertax/ot1/sources/iq_gazette4726.pdf`) and GCT 2026 Guidelines (`owners/IQ/law/gct_guidelines_2026.pdf`): arts. 2, 5, 7, 12, 13, 15 unchanged in 2025 and 2026.
-/

namespace IqGlobal.F3Stack0
open TaxKernel TaxKernel.Global

def name : String := "1100 Capital income and gains of individuals (detail) (reviewer F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def tax : String := "Capital income and gains of individuals (detail)"

def jsonBool? (j : Lean.Json) (k : String) : Option Bool :=
  match j.getObjValAs? Bool k with | .ok b => some b | .error _ => none

def jsonStr (j : Lean.Json) (k : String) : String :=
  match j.getObjValAs? String k with | .ok s => s | .error _ => ""

def adultJson (g : CanonGlobal) (p : Nat) : Lean.Json :=
  let h := match g.raw.getObjVal? TaxKernel.K.«household».name with | .ok o@(.obj _) => o | _ => g.raw
  (TaxKernel.K.«adults».arr h).toList.getD p Lean.Json.null

/-- ITL 113/1982 art. 5(1)-(3): foreign-source income is taxed only for resident Iraqi nationals. -/
def foreignTaxablePerson (g : CanonGlobal) (p : Nat) : Bool :=
  let aj := adultJson g p
  let s := jsonStr aj "nationality"
  let nat := if s != "" then s else (g.str? "nationality").getD ((g.household.str? "nationality").getD "national")
  let isNat := (jsonBool? aj "national").getD (nat != "foreign")
  let isRes := (jsonBool? aj "resident").getD true && (jsonBool? aj "taxResident").getD true
  isNat && isRes

/-- ITL 113/1982 art. 2(3) vs art. 7(15): interest is taxable when paid by a non-bank payer or by a non-resident bank. -/
def nonIraqiBankFacts (f : Lean.Json) : Bool :=
  let payer := jsonStr f "payer"
  let payerRes := (jsonBool? f "payerResident").getD true
  !payerRes || (payer != "" && payer != "bank")

def domRuleName : String := "ضريبة الدخل: مدخولات الأفراد الأخرى والفوائد غير المصرفية (بالسلم)"
def forRuleName : String := "ضريبة الدخل: الدخل الأجنبي للأفراد المقيمين العراقيين (بالسلم)"
def gainKindsList : List AssetKind := [.listedShares, .unlistedShares, .bonds, .business, .vehicle, .other]
def domIncKinds : List IncomeKind := [.interest, .royalty, .services, .other]
def forIncKinds : List IncomeKind := [.interest, .dividend, .royalty, .services, .other]

def rules25 : List StackRule :=
  [{ name := "ضريبة الدخل: أرباح رأس المال للأفراد (بالسلم)",
     statute := "Income Tax Law 113/1982 arts. 2(2)-(3), 13(1)(a): individual gains outside real estate (taxed under art. 2(4)) stacked on the art. 13(1)(a) scale",
     gainKinds := gainKindsList, into := .selfEmployment },
   { name := domRuleName,
     statute := "Income Tax Law 113/1982 arts. 2(1)-(3), 7(15), 13(1)(a): services, royalties, other non-exempt income and non-Iraqi-bank interest stacked on the art. 13(1)(a) scale (Iraqi bank deposit interest exempt under art. 7(15); domestic taxed-profit dividends excluded under arts. 2(2), 15(1))",
     incomeKinds := domIncKinds, foreign := some false, into := .selfEmployment },
   { name := forRuleName,
     statute := "Income Tax Law 113/1982 arts. 2(1)-(3), 5(1), 5(4), 13(1)(a), 15(1): worldwide interest, foreign dividends (not taxed under art. 15), royalties, services and other income of resident Iraqi individuals stacked on the art. 13(1)(a) scale, with art. 5(4) foreign tax credit",
     incomeKinds := forIncKinds, foreign := some true, into := .selfEmployment }]

def rules26 : List StackRule := rules25

/-- Filter `incomes` by art. 5(1)-(3) & art. 7(15) and promote `household.interest` when `incomePayers.interest` names a non-Iraqi-bank payer. -/
def prepGlobal (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company then g else
  let rawIncs := (TaxKernel.K.«incomes».arr g.raw).toList
  let kept : List (Income × Lean.Json) := g.incomes.zipIdx.filterMap fun (x, i) =>
    let rj := rawIncs.getD i Lean.Json.null
    let isFor := x.foreign || !((jsonBool? rj "payerResident").getD true)
    if isFor && !foreignTaxablePerson g x.person then none
    else if x.kind == .interest && !isFor && !nonIraqiBankFacts rj then none
    else some ({ x with foreign := isFor }, rj)
  let ipInt : Lean.Json := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
    | .ok o@(.obj _) => o.getObjValD TaxKernel.K.«interest».name
    | _ => Lean.Json.null
  let extra : List (Income × Lean.Json) :=
    if g.household.interest > 0 && nonIraqiBankFacts ipInt then
      let isFor := !((jsonBool? ipInt "payerResident").getD true)
      if isFor && !foreignTaxablePerson g 0 then []
      else [({ kind := .interest, amount := g.household.interest, person := 0, foreign := isFor, withheld := 0 }, ipInt)]
    else []
  let all := kept ++ extra
  if all.isEmpty && g.incomes.isEmpty then g else
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! TaxKernel.K.«incomes».name (Lean.Json.arr (all.map (·.2)).toArray)
    | _ => g.raw
  { g with incomes := all.map (·.1), raw := raw' }

/-- Apply ITL 113/1982 art. 5(4) foreign tax credit (`withheld` on foreign `incomes`, capped at Iraqi tax on the foreign slice). -/
def applyForeignCredit (g1 : CanonGlobal) (cs : List Charge) : List Charge :=
  let w := isum ((g1.incomes.filter fun x => x.foreign && forIncKinds.contains x.kind).map fun x => pos x.withheld)
  if w <= 0 then cs else
  cs.map fun ch =>
    if ch.tax != forRuleName then ch else
    let cr := min (pos ch.due) w
    { ch with credit := cr, due := pos ch.due - cr }

/-- The 1.x income tax with `amt` added to the household field `f`, less without it. -/
def pitDiff (m : GlobalModel) (g : CanonGlobal) (f : StackField) (amt : Int) : Int :=
  jsonIncomeTax (m.pit [] (f.addTo (m.route g) 0 amt)) - jsonIncomeTax (m.pit [] (m.route g))

def famOf (m : GlobalModel) (rs : List StackRule) : Family :=
  let baseFam := stackRuleFamily m.pit m.route rs name
  { baseFam with run := fun args g prev =>
      let g1 := prepGlobal g
      applyForeignCredit g1 (baseFam.run args g1 prev) }

def family25 (m : GlobalModel) : Family := famOf m rules25
def family26 (m : GlobalModel) : Family := famOf m rules26

def reasonOf (k : AssetKind) : String :=
  match k with
  | .deposits => "a deposit is not a transmission with a gain"
  | .pensionFund => "pension payouts and end-of-service gratuities are exempt under ITL 113/1982 art. 7(6) and Law 18/2023 art. 45"
  | _ => "no rule of this family takes this kind of asset"

/-- Disposals outside real estate (covered by `Transfers.lean` under ITL art. 2(4)) and outside `gainKinds`: listed, never charged 0. -/
def kindNotes (rs : List StackRule) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.disposals.zipIdx.filter fun (d, _) => !d.kind.isRealEstate && !(rs.any fun r => r.gainKinds.contains d.kind)).map fun (d, i) =>
    "1100 " ++ tax ++ ": disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): " ++ reasonOf d.kind ++ " (not computed, grade C)"

/-- Domestic `incomes` interest items without a stated payer cannot be classified between art. 7(15) (Iraqi bank, exempt) and art. 2(3) (loan, taxable). -/
def interestNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let rawIncs := (TaxKernel.K.«incomes».arr g.raw).toList
  g.incomes.zipIdx.filterMap fun (x, i) =>
    let rj := rawIncs.getD i Lean.Json.null
    let isFor := x.foreign || !((jsonBool? rj "payerResident").getD true)
    if x.kind == .interest && x.amount > 0 && !isFor && jsonStr rj "payer" == "" then
      some s!"1100 interest (income {i + 1}): domestic payer not stated (ITL 113/1982 art. 2(3) taxes non-bank loan interest; art. 7(15) exempts deposits in Iraqi banks and savings funds): not computed (grade C)"
    else none

def notes25 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  stackUnknown m.pit m.route rules25 args (prepGlobal g) ++ kindNotes rules25 g ++ interestNotes g
def notes26 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  stackUnknown m.pit m.route rules26 args (prepGlobal g) ++ kindNotes rules26 g ++ interestNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isum (dues (famOf (GlobalModel.ofCountry IqTax.country) rules25) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")) == pitDiff (GlobalModel.ofCountry IqTax.country) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}") .selfEmployment 60000
#guard dues (family25 (GlobalModel.ofCountry IqTax.country)) (gl "{\"id\":\"f3re\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3re\",\"adults\":[{\"age\":40,\"wages\":3000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000000,\"cost\":20000000,\"heldMonths\":12}]}") == []
#guard isum (dues (family25 (GlobalModel.ofCountry IqTax.country)) (gl "{\"id\":\"f3co\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3co\",\"adults\":[{\"age\":40,\"wages\":4000000}],\"interest\":1000000},\"incomePayers\":{\"interest\":{\"payer\":\"company\",\"payerResident\":true}}}")) == 150000
#guard dues (family25 (GlobalModel.ofCountry IqTax.country)) (gl "{\"id\":\"f3bk\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3bk\",\"adults\":[{\"age\":40,\"wages\":4000000}],\"interest\":1000000},\"incomePayers\":{\"interest\":{\"payer\":\"bank\",\"payerResident\":true}}}") == []
#guard isum (dues (family25 (GlobalModel.ofCountry IqTax.country)) (gl "{\"id\":\"f3ftc\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3ftc\",\"adults\":[{\"age\":40,\"wages\":4000000}]},\"incomes\":[{\"kind\":\"dividend\",\"amount\":1000000,\"foreign\":true,\"withheld\":60000}]}")) == 90000
#guard dues (family25 (GlobalModel.ofCountry IqTax.country)) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (family25 (GlobalModel.ofCountry IqTax.country)).name == name
#guard (notes25 (GlobalModel.ofCountry IqTax.country) [] (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end IqGlobal.F3Stack0
