import TjGlobal.Model
import TjGlobal.Y2026.Budget
import TaxKernel.Global2

/-!
# Tajikistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| every 2025 family and the PIT | unknown: not researched for 2026 |
| 3000, 4200, 4300 | not levied (citations, A) |
-/

namespace TjGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((TjGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on dividends (12 %, final)", "Withholding tax on interest (12 %, final)", "Tax on real estate (residential)", "Андози арзиши иловашуда (НДС)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

def corporate26 : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let bp := if g.company.flags.contains "financial" || g.company.flags.contains "mobile" then 2000 else 1800
      let regime : CorpRegime := { TjGlobal.Corporate.cit g.company with sched := Schedule.flat bp }
      TjGlobal.Corporate.incomeCharges g regime "TaxCode183(4),397(13), officialTaxCommittee edition17June2026 read: production13% expires31Dec2025,18% from1Jan2026; financial/mobile20%, other18%; loss mechanics retain2025 model, full2026 coverage unverified"
      ++ TjGlobal.Corporate.withholdingCharges g }

#guard ((corporate26.run [] { id := "production-check", entity := .company, household := { id := "production-check" }, company := { profit := 1000000, flags := ["production"] } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "finance-check", entity := .company, household := { id := "finance-check" }, company := { profit := 1000000, flags := ["financial"] } } []).map (·.due)) == [200000]

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 tax on real estate (Tax Code art. 348)" => .replace [TjGlobal.Property.realFamily Budget.indicator26 "Budget Law 2026 art. 24 (1)"]
  | "1100 annual private share sales" => .same "TC 183(3),189(1)(12)(в),197(2)-(3),213-217,366(8); June 2026 edition: individual annual private share gains and losses"
  | "1100 ordinary personal home sale" => .same "TC 183(3),189(1)(11),213-215; 17 June 2026 official edition: ordinary short-held home gain 15%, two-year private-property test"
  | "1200 corporate income tax and withholding" => .replace [corporate26]
  | "1100 annual foreign portfolio income" => .same "TC 181,183(3),187,219-221; official June 2026 edition: single-rate ordinary foreign portfolio income, no credit claimed"
  | "1100 capital income (final/schedular)" => .same "TaxCode237(1)-(2),238(1)-(3), officialTaxCommittee edition17June2026 read: individual dividends/interest12% final; domestic ordinary recipients as in2025 model"
  | "2200 employer social contributions" => .same "Tax Code arts. 328, 330, 332(1), edition of 17 June 2026: барои муассисаҳои буҷетӣ - 25 фоиз; барои ташкилотҳои дигар - 20 фоиз"
  | "5111 VAT" => .same "Tax Committee edition 17 June 2026, TC 264(1)(2),397(4): ordinary standard supplies 14%, ordinary domestic hotel and catering services 7%; not a verification of all exemptions, reduced-rate supplies or input credits"
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ canon => (Budget.out canon).toJson) Budget.evidence,
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (copy of 2025-06-13), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; A, 2026)" },
               { oecd := .wealth, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (copy of 2025-06-13), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; A, 2026)" },
               { oecd := .estate, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (copy of 2025-06-13), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; A, 2026)" }],
    notes := ["Tajikistan 2026: kernel 2.10.0 dated model; family statuses in TjGlobal/Y2026/Model.lean", "TJ 4400: securities transaction tax not levied in 2026 (Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24, closed list of taxes); the 4400 state duty on notarised transfers of property is levied and not modelled"],
    keepUnsupported := false,
    unsupported := fun args g =>
      TjGlobal.Consumption.vatCoverage g ++
      TjGlobal.Corporate.unsupported args g ++
      (if TjGlobal.Capital.giftReview g Budget.indicator26 then ["1100 personal income tax on gifts not determined: one person's reported gifts of unclassified donor type exceed 100 annual calculation indicators. The exemption for gifts from individuals differs from that for gifts from legal entities (Tax Code art. 189(1)(2),(3)(a)); no tax on those transfers is included here."] else []) ++
      (if TjGlobal.Capital.homeSaleReview g then ["1100: tax on the detailed home sale is not determined. Check the seller, acquisition and sale dates, adjusted basis, use, loss offsets and separate aggregate gains (Tax Code arts. 183, 189, 197, 213-217)."] else []) ++
      (if TjGlobal.Capital.portfolioReview g then ["1100: foreign portfolio tax is not determined for this return. Check the recipient, source, other income, exempt distributions, foreign deductions or losses and evidence of foreign tax paid (Tax Code arts. 181, 183, 187, 219-221). No foreign portfolio assessment or credit is included for these detailed records."] else []) ++
      (if TjGlobal.Capital.shareReview g then ["1100: private share sale tax is not determined for these records. Check the seller, purchase basis, attributable consideration, any special transaction, other taxable property and loss balances (TC arts. 189, 197, 213-217, 366)."] else []) ++
      (if TjGlobal.Capital.shareLoss g then ["1100: a seller has an unabsorbed private property loss. No current relief against another taxpayer or general income; a future offset against eligible gains within three years is not computed (TC art. 197(2)-(3))."] else []) ++
      (if g.assets.any (fun asset => asset.kind == .home || asset.kind == .realEstate || asset.kind == .land) || TjGlobal.Property.hasFlatProfile g
       then TjGlobal.Property.unsupported args g
       else if g.vehicles.isEmpty then [] else ["5200 motor vehicle tax (Tax Code arts. 357-362) is not computed; no vehicle tax amount is reported"]) ++ droppedNotes args g }

def model : GlobalModel := TjGlobal.model.forYear plan

#guard (TjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TjGlobal.Y2026

namespace TjGlobal
open TaxKernel TaxKernel.Global

/-- Tajikistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end TjGlobal
