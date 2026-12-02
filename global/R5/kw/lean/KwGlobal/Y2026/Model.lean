import KwGlobal.Model

/-!
# Kuwait: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)


with formatting restored.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete) |
| 1200 NLST (Law 19/2000) | same: MoF rules served unchanged 22.11.2026 |
| all other families | unknown (incomplete): research/kw.json read nothing for 2026 |
-/

namespace KwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((KwGlobal.model.families.filter fun f => ["1200 ضريبة دعم العمالة الوطنية"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["الزكاة ومساهمة الشركات (القانون 46 لسنة 2006)", "ضريبة الدخل", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 ضريبة دعم العمالة الوطنية" => .replace ((KwGlobal.model.families.filter (·.name == "1200 ضريبة دعم العمالة الوطنية")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["الزكاة ومساهمة الشركات (القانون 46 لسنة 2006)", "ضريبة الدخل", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: MoF executive rules of Law 19/2000 served unchanged on 22.11.2026 (sha256 identical to the 25.6.2025 copy), no amending act found; DL 157/2024 DMTT carve-out unchanged (entry 3)" } })
  | "1200 الزكاة ومساهمة الشركات المساهمة" =>
    .same "PwC Kuwait (Last reviewed 22.7.2026) taxes on corporate income: zakat on all publicly traded and closed Kuwaiti shareholding companies at 1 % of net profits (Law 46/2006)."
  | "1200 ضريبة الدخل على الهيئات المؤسسة" =>
    .same "Law 2/2008 art. 1 and Executive Regulations art. 2: corporate activity and income in Kuwait, irrespective of legal form, partners or place of establishment. MoF held 2008 scope carried to 2026; later scope amendments and nationality exemptions unread. Existing 15 % rate and DL 157/2024 group exception retained; no current-year rate change is certified by this scope reading."
  | "2200 PIFSS employer contributions" =>
    .same "PwC Kuwait other taxes (last reviewed 22.7.2026) and Deloitte Kuwait 2026: employer 11.5 % of the monthly salary up to KWD 2,750, the same text as for 2025; no 2026 change listed (secondary; B)"
  | "5123 customs import duty (WTO IDB 2025)" => .replace ((KwGlobal.model.families.filter (·.name == "5123 customs import duty (WTO IDB 2025)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "No personal income tax; the employee PIFSS components of the 1.x model (5 + 2.5 % to KD 1 500, another 2.5 % reward to KD 1 500, 5 % supplementary plus the 2.5 % pension-increase share on the next KD 1 250, and 0.5 % unemployment to KD 2 750) match PwC Kuwait other taxes (last reviewed 22.7.2026, secondary), which lists no 2025-26 change; the official 2026 text was not read (kw pit, B)",
    families := familyYear,
    absent := [],
    notes := ["Kuwait 2026: kernel 2.10.0 dated model; family statuses in KwGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    -- DL 157/2024 issuing art. 1: "واعتبارا من هذه الفترات الضريبية، لا يسري عليها" ordinary tax laws.
    -- Retain corporate scope, self-employment, and employer-insurance modelling limits.
    -- PIFSS official guide (2021-09-16), SIL 61/1976 art. 11(b), DL 128/1992 art. 4(b),
    -- Law 25/2001 art. 8, DL 101/2013 art. 3: later amendment history remains unread.
    -- socialUnsupported already includes selfEmploymentUnsupported.
    unsupported := fun args g =>
      KwGlobal.socialUnsupported g ++ KwGlobal.corporateUnsupported g ++ droppedNotes args g }

/-- Real estate registration fee on a sale (2 Dec 2026; the statute read 3 Dec 2026 in the Ministry of Justice's
compilation of legislation, moj.gov.kw). Decree No. 5 of 1959 promulgating the Real Estate Registration Law,
art. 58 as amended by Law No. 30 of 1982, table of fees: sale (البيع): «%٢/١ من قيمة العقار», one half of one per
cent of the value of the property; a sale of bare ownership or of the usufruct alone one quarter of one per cent.
The Ministry's current procedure page states the same («Sales fee 0.5%»). Civil Code (Decree-Law No. 67 of 1980)
art. 507 puts the registration fees of a sale on the buyer unless agreement or custom says otherwise (that article
was read in a copy whose font does not extract cleanly). The base here is the price. Not applied: the quarter
rate for bare ownership or usufruct, the fixed KD 10 of art. 58 bis for government housing plots, the exemptions
of art. 61. The official gazette after 2011 was not reachable; the Ministry's list of laws shows no later change
of the table. -/
def registrationFee26 : Family :=
  { name := "4400 Real estate registration fee", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let fee := divR .down (5 * p.price) 1000
        if fee ≤ 0 then none else
        some (flatCharge .transactions "Real estate registration fee (0.5 %)" fee (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "Decree No. 5 of 1959 (Real Estate Registration Law) art. 58 as amended by Law No. 30 of 1982: 0.5 % of the value of the property on a sale; Civil Code art. 507: on the buyer")) }

#guard ((registrationFee26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 200000 }] } []).map (·.due)) == [1000]

def model : GlobalModel :=
  { KwGlobal.model.forYear plan with
    families := (KwGlobal.model.forYear plan).families ++ [registrationFee26] }

#guard (KwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end KwGlobal.Y2026

namespace KwGlobal
open TaxKernel TaxKernel.Global

/-- Kuwait with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end KwGlobal
