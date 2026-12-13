import InGlobal.Model
import InGlobal.Y2026.Consumption
import InGlobal.Y2026.Social
import InGlobal.Y2026.Req94TgProfTax
import TaxKernel.Keys
import TaxKernel.KeyRead
import InGlobal.FamilyIds

/-!
# India: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/in.json` (Finance Bill 2026 as gazetted). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/in_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (ITA 2025, errata C2) |
| 4400 securities transaction tax | unchanged (equity delivery; B) |
| 1200 corporate income tax and withholding | unchanged (B, ITA 2025 ss. 200, 207; reviewer H2; builder 6) |
| 4400 transfer duties on property | unchanged (B, Sch. I art. 25 (b); reviewer H2; builder 6) |
| 5111 GST | changed: tobacco 40 % from 1.2.2026 (Y2026/Consumption.lean; reviewer H2; builder 6) |
| 5121 central excise | changed: SAED cut from 27.3.2026 (Y2026/Consumption.lean; reviewer H2; builder 6) |
| all other families | unknown |
| 1100 listed-equity gains | unchanged (B, Income-tax Act 2025 ss. 196, 198; reviewer D) |
-/

namespace InGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- 2026-11-30: Income-tax Act 2025 (in force 1.4.2026; india-law tag income-tax-act/2026-04-01) s. 196 (2) and
s. 198 (3): a resident's short-term (s. 196, 20 %) and long-term (s. 198, 12.5 % above 1,25,000) listed-equity gains are
reduced by the part of the basic exemption (s. 202 (1) new regime: 4,00,000) that the other total income leaves unused;
s. 156: the rebate is tested on the total income including these gains and limited to the tax on the other income
(s. 156 (3), the 1.x `personListedNew2026` reading). The 2025 typed-disposal family charged 20 % / 12.5 % on the whole
gain and left the PIT line's rebate, tested on the other income alone, in place; here the rebate it no longer allows is
added to the gains charge. Applied to a one-adult resident household on the new regime (the PIT line's `regime`) without
the household `capitalGains` route; other lines keep the 2025 family. -/
def cgF26 : Family :=
  { InGlobal.Capital.cgF with
    run := fun args g prev =>
      let base := InGlobal.Capital.cgF.run args g prev
      if g.entity == .company || base.isEmpty || g.household.adults.length != 1 || g.household.capitalGains != 0 ||
         !(TaxKernel.K.«resident».bool g.raw true) then base else
      let d := (InGlobal.model.pit (args.filter (fun a => a != "--sd-literal")) g.household).getObjValD TaxKernel.K.«detail».name
      if TaxKernel.K.«regime».str d != "new(115BAC)" then base else
      let ds := g.disposals.filter (·.kind == .listedShares)
      let st := pos (isum ((ds.filter fun x => x.heldMonths ≤ 12).map (·.gain)))
      let lt := pos (isum ((ds.filter fun x => x.heldMonths > 12).map (·.gain)))
      let tio := TaxKernel.K.«taxableIncome».int d
      let short := pos (400000 - tio)
      let st' := pos (st - short)
      let lt' := pos (lt - 125000 - pos (short - st))
      let gainTax := divR .down (2000 * st') BP + divR .down (1250 * lt') BP
      let taxO := InTax.sched.tax Rule.unitDown tio
      let without := InTax.rebateNew tio taxO
      let withG := min taxO (InTax.rebateNew (tio + st + lt) (taxO + gainTax))
      let t := gainTax + pos (without - withG)
      [charge .pit "Tax on listed-equity gains (s. 111A 20 %, s. 112A 12.5 %, cess 4 %)" (st + lt) id (fun _ => t + t * 4 / 100)
        (statute := "Income-tax Act 2025 ss. 196 (1)-(2), 198 (2)-(3) (gains less the unused 4,00,000 basic exemption of s. 202 (1)), s. 156 (rebate tested on the total income including the gains, at most the tax on the other income; the rebate the PIT line gave on the other income alone is withdrawn here); cess 4 % (Finance Act 2026 s. 3 (15))")] }

/- O3C (wrong-number detection), Income-tax Act 2025 (law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
s. 196 (1) (i) "income-tax calculated on such short-term capital gains at the rate of 20%", s. 198 (2) (a) "long-term
capital gains exceeding ₹ 125000 at the rate of 12.5%", s. 202 (1) table row 1 "Upto ₹400000 Nil", s. 2 (101) (short-term
when held not more than twelve months); cess 4 % (Finance Act 2026 s. 3 (15)).
Case 1, no other income: listed shares held 12 months, gain 523457 (short-term); held 13 months, gain 1234567.
Unused basic exemption 400000 set against the short-term gain: 123457 x 20 % = 24691 (down);
(1234567 - 125000) x 12.5 % = 1109567 x 0.125 = 138695 (down); 163386 + cess 6535 = 169921.
Case 2, wages 1075000 (s. 19 standard deduction 75000 -> other income 1000000, tax 20000 + 20000 = 40000, rebated to 0):
short-term gain 100000 x 20 % = 20000; rebate under s. 156 at most the tax on the other income, so no rebate on the
gains tax: 20000 + cess 800 = 20800. -/
-- provenance: statute (Income-tax Act 2025 ss. 2 (101), 196 (1), 198 (2), 202 (1); Finance Act 2026 s. 3 (15))
#guard (cgF26.run [] { id := "c", year := 2026, household := { id := "c", adults := [{ age := 40 }] }, disposals := [{ kind := .listedShares, listed := true, heldMonths := 12, proceeds := 1523457, cost := 1000000 }, { kind := .listedShares, listed := true, heldMonths := 13, proceeds := 2234567, cost := 1000000 }] } []).map (·.due) == [169921]
-- provenance: statute (Income-tax Act 2025 ss. 19, 156, 196 (1), 202 (1); Finance Act 2026 s. 3 (15))
#guard (cgF26.run [] { id := "c", year := 2026, household := { id := "c", adults := [{ age := 40, wages := 1075000 }] }, disposals := [{ kind := .listedShares, listed := true, heldMonths := 6, proceeds := 1100000, cost := 1000000 }] } []).map (·.due) == [20800]

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4400 securities transaction tax" =>
    .same "STT on the sale of equity shares in delivery (0.1 %) not touched by the Finance Bill 2026 (cl. 143 raises only the derivative rates from 2026-04-01); enacted Act not read (grade B; y2026/research/in.json)"
  | "1100 capital gains on listed equity (s. 111A, 112A)" => .replace [cgF26]
  | "1200 corporate income tax and withholding" =>
    .same "Income-tax Act 2025 s. 207 (20 % on non-residents) and s. 200 (22 % domestic companies) as in force 1.4.2026, equal to the 2025 rules (reviewer H2, A for the sections); surcharge and cess from the Finance Bill 2026, enacted text not read: grade B"
  | "4400 transfer duties on property" =>
    .same "Maharashtra Stamp Act Sch. I art. 25 (b) not touched by the Maharashtra Stamp amending acts 13, 16, 29, 42 of 2026 (reviewer H2; india-law mirror incomplete): grade B"
  | "5111 GST (two periods)" => .replace InGlobal.Y2026.Consumption.gstFamilies
  | "5121 central excise on petrol and diesel" => .replace InGlobal.Y2026.Consumption.exciseFamilies
  | "2200 employer social contributions" => .replace [InGlobal.Y2026.eps26]
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "Finance Act 2026 tariff schedules, Budget 2026 customs notifications (G.S.R. 82-84(E)) and the 2026 customs notifications on IA touch none of the 22 modelled subheadings (reviewer H7, B); imported cigarettes also bear the central excise from 1.2.2026 as additional duty, outside the IDB rate (not modelled)"
  | "2200 ESI (employer 3.25 %)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    -- Income-tax Act 2025 s. 19(1), Table 2(a), effective 2026-04-01:
    -- "₹ 75000 or the salary, whichever is less, where income-tax is computed under section 202(1)".
    -- Official Gazette 2025-08-21: https://egazette.gov.in/WriteReadData/2025/265620.pdf
    -- SHA256 7acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
    pit := .line (fun args c => InGlobal.model.pit (args.filter (fun a => a != "--sd-literal")) c) "tax year 2026-27 (key 2026; 2025 = FY 2025-26): Income-tax Act 2025 as enacted (india-law tag income-tax-act/2026-04-01): s. 202 new-regime table, s. 156 rebates 60,000 (to 12 lakh, marginal relief) / 12,500, s. 19 standard deduction 75,000 / 50,000, s. 123 cap 150,000, all equal to the 1.x (A); old-regime tables unchanged and cess 4 % per Finance Bill 2026 Part I (B, enacted Act not in the repo); surcharge not re-read; s. 19 settles the 1.x --sd-literal doubt at 75,000",
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC Worldwide Tax Summaries india, last reviewed 12 May 2026 (research/src/in/r14/pwc_*.html), individual other taxes: \"There is no inheritance tax in India.\" and no gift tax on the donor (gifts a ... (builder B13)" }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries india, last reviewed 12 May 2026 (research/src/in/r14/pwc_*.html), individual other taxes: \"There are no wealth taxes in India.\" Grade B. (builder B13)" }],
    notes := ["India 2026: kernel 2.10.0 dated model; family statuses in InGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    -- India-Albania Article 12(2)-(6): keep the conditional eligibility diagnostic on this year key.
    unsupported := fun args g => InGlobal.Y2026.Consumption.unsupported args g ++ (if g.entity == .company || g.household.adults.any (fun a => a.wages > 0) then ["2026employer pension: representativeuniformmonthlywages, readrate/date andmonthlyceiling; June/September dayallocation, membership androunding carried forward, 2026 unverified. PrincipalG.S.R.527(E) notread; companypayrollcontributionsnotcomputed."] else []) ++ InGlobal.Corporate.albaniaArticle12MissingFacts g ++ InGlobal.Corporate.chileArticle10MissingFacts g ++ InGlobal.Corporate.chileArticle11MissingFacts g ++ InGlobal.Corporate.chileArticle12MissingFacts g ++ InGlobal.Corporate.chileArticle12AMissingFacts g }

/-- Stamp duty on transfers of securities (2 Dec 2026). Indian Stamp Act, 1899 (India Code consolidation), Part AA
inserted by the Finance Act 2019 (in force 1 July 2020). S. 9A (1) (a): on a sale made through a stock exchange the
duty is collected «from its buyer on the market value of such securities»; (b): on a transfer made by a depository
otherwise «from the transferor of such securities on the consideration amount»; s. 9B (b): a transfer made otherwise
than through a stock exchange or depository is «payable by the seller or transferor»; s. 9A (2): «at the rate
specified in Schedule I». Schedule I art. 56A (security other than debentures): (b) transfer on delivery basis
0.015%, (c) on non-delivery basis 0.003%; art. 27 (b) transfer of a debenture 0.0001%. A `securitiesTrades` record
is a purchase on the exchange unless `side` is sell; the household bears the duty as buyer of a listed trade, or as
seller when the record says `listed` false (off-market). `delivery` false marks a non-delivery trade; kind bond is a
debenture. Issues (art. 56A (a), on the issuer), derivatives and government securities are not charged here. -/
def stampTrades26 : Family :=
  { name := "4400 Stamp duty on transfers of securities (Indian Stamp Act arts. 27, 56A)", covers := [.transactions],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (TaxKernel.K.«securitiesTrades».arr g.raw).toList.zipIdx.filterMap fun (r, i) =>
        let v := TaxKernel.K.«value».int r
        let sell := TaxKernel.K.«side».str r == "sell"
        let offMarket := match r.getObjVal? TaxKernel.K.«listed».name with | .ok (.bool false) => true | _ => false
        let nonDelivery := match r.getObjVal? TaxKernel.K.«delivery».name with | .ok (.bool false) => true | _ => false
        let bond := TaxKernel.K.«kind».str r == "bond"
        if v ≤ 0 || sell != offMarket then none else
        let rate : Int × Int := if bond then (1, 1000000) else if nonDelivery then (3, 100000) else (15, 100000)
        some (charge .transactions
          (if bond then "Stamp duty on transfer of debentures (0.0001 %)" else if nonDelivery then "Stamp duty on transfer of securities, non-delivery (0.003 %)" else "Stamp duty on transfer of securities, delivery (0.015 %)")
          v pos (fun x => divR .halfUp (rate.1 * x) rate.2) (event := s!"trade {i + 1}") (level := .local)
          (statute := "Indian Stamp Act, 1899 ss. 9A (1) (a)-(b), (2), 9B (b); Schedule I art. 56A (b), (c), art. 27 (b) (Finance Act 2019, in force 1 July 2020)")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((stampTrades26.run [] { id := "h", household := { id := "h" }, raw := Lean.Json.mkObj [("securitiesTrades", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "share"), ("value", Lean.toJson (1000000 : Int))]])] } []).map (·.due)) == [150]

/-- Gains on bonds and debentures (Income-tax Act 2025). S. 76 (1)-(2) (b): the gain on an unlisted bond or
debenture transferred, redeemed or maturing on or after 23 July 2024 «shall be treated as short-term capital gains»
whatever the holding period; s. 2 (101): a security listed on a recognised stock exchange in India is short-term
when held for not more than twelve months. S. 196 gives the 20 % rate to equity only, so a short-term bond gain is
taxed in the total income at the rates of s. 202 (1): here the income tax, surcharge and cess of the household with
the gain added to its other income, less those without it. S. 197 (1) (b): a long-term gain (a listed bond held over
twelve months) bears 12.5 %, with the cess of 4 % (Finance Act 2026 s. 3 (15)). A `disposals[]` record of kind bonds
is listed only when it says `listed` true. Not applied: the reduction of s. 197 (2) where the other income is below
the basic exemption, the surcharge on a long-term gain, market linked debentures stated as listed. -/
def bondsF26 : Family :=
  { name := "1100 capital gains on bonds and debentures (ss. 76, 197)", covers := [.pit],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let ds := g.disposals.filter (·.kind == .bonds)
      if ds.isEmpty then [] else
      let isLong := fun (d : Disposal) => d.listed && d.heldMonths > 12
      let lt := pos (isum ((ds.filter isLong).map (·.gain)))
      let st := pos (isum ((ds.filter (fun d => !isLong d)).map (·.gain)))
      let a := args.filter (fun x => x != "--sd-literal")
      let stTax := if st <= 0 then 0 else stackedTax (InGlobal.pitOf a) g.household { interest := st }
      let ltTax := divR .down (1250 * lt) BP
      (if st > 0 then [charge .pit "Tax on short-term gains on bonds and debentures (slab rates, s. 76)" st id (fun _ => stTax)
        (event := "bond disposals") (statute := "Income-tax Act 2025 ss. 2 (101), 76 (1)-(3), 202 (1)")] else []) ++
      (if lt > 0 then [charge .pit "Tax on long-term gains on listed bonds (s. 197: 12.5 %, cess 4 %)" lt id (fun _ => ltTax + ltTax * 4 / 100)
        (event := "bond disposals") (statute := "Income-tax Act 2025 ss. 2 (101), 197 (1) (b); Finance Act 2026 s. 3 (15)")] else []) }

def model : GlobalModel :=
  { InGlobal.model.forYear plan with
    families := (InGlobal.model.forYear plan).families ++ [stampTrades26, bondsF26, Req94TgProfTax.family] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (InGlobal.model.families.filter plan.isUnknown).map (fun f => f.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard InGlobal.model.families.all fun f => (f.name == "1100 capital gains on listed equity (s. 111A, 112A)") == (f.id == some InGlobal.FamilyIds.fam1100CapitalGainsOnListedEquityS111A11)
#guard model.families.all fun f => (f.name == "1100 capital gains on listed equity (s. 111A, 112A)") == (f.id == some InGlobal.FamilyIds.fam1100CapitalGainsOnListedEquityS111A11)
#guard InGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some InGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some InGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
end InGlobal.Y2026

namespace InGlobal
open TaxKernel TaxKernel.Global

/-- India with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end InGlobal

-- B8 statute tests: begin
/- B8 (wrong-number detection): Income-tax Act 2025 s. 197 (1) (b) (law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt:
"income-tax calculated on such long-term capital gains at the rate of 12.5%") on a listed bond held 13 months, sold for
2000000 after costing 1000000 (gain 1000000): 125000, plus Finance Act 2026 s. 3 (15) cess 4 % = 5000 -> 130000. -/
-- provenance: statute (Income-tax Act 2025 s. 197 (1) (b); Finance Act 2026 s. 3 (15), law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
#guard (InGlobal.Y2026.bondsF26.run [] { id := "b", year := 2026, household := { id := "b", adults := [{ age := 40 }] }, disposals := [{ kind := .bonds, listed := true, heldMonths := 13, proceeds := 2000000, cost := 1000000 }] } []).map (·.due) == [130000]
-- B8 statute tests: end
