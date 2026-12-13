import FrGlobal.ParticipationExpense
import FrGlobal.Model
import FrGlobal.CxxConcepts
import FrGlobal.Y2026.Model
import FrGlobal.Cover
import FrGlobal.HouseholdConcepts
import FrGlobal.CxeConcepts
import FrGlobal.MF
import FrGlobal.IncomeCharacterConcepts
import FrGlobal.ParticipationLoss
import FrGlobal.OwnerLoans
import TaxKernel.Keys
import TaxKernel.KeyRead
import FrGlobal.FamilyIds

open TaxKernel TaxKernel.Global Lean

-- statutory corrections (cover/MF6): FrGlobal.MF.dated wraps FrGlobal.Cover.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => legacyMain ("fr" :: a)) FrGlobal.model args

/-- CGI arts. 150-0 A I1 and 200 A 1 A2/B1: ordinary listed-share gains
enter the existing 2024 household income tax. The increment preserves the
shared collection threshold and existing household tax calculation.
Held sources: law/y2024/150-0-A.md (2024-07-01) and law/2024/200-A.md
(2020-12-31); full hashes and conditions in the owner's source log.
Nominal price/cost inputs supply the adjusted statutory acquisition basis;
special accounts, business holdings and prior carried losses are outside this
assessment. Additional disposal social levies and surtaxes remain unassessed. -/
def frListedDisposals2024 : Family :=
  { name := "1100 ordinary listed-share disposal income tax (2024)"
    covers := [.pit]
    run := fun args g _ =>
      if g.year != 2024 || g.entity != .household ||
          !(g.household.adults.length == 1 || g.household.married) ||
          !(g.household.adults.all (fun a => a.selfEmployment == 0)) ||
          TaxKernel.K.«frCapitalScaleOption».bool g.household.raw ||
          TaxKernel.K.«frTaxFavouredSecuritiesAccount».bool g.household.raw ||
          TaxKernel.K.«frCapitalLossCarryForward».int g.household.raw != 0 then [] else
      let ds := g.disposals.filter (fun d => d.kind == .listedShares && d.listed)
      if ds.isEmpty then [] else
      let c := FrGlobal.MF.foldRecords [.interest, .dividend, .rent] g g.household
      let gain := isum (ds.map (·.gain))
      let withGain := c.raw.setObjVal! TaxKernel.K.«capitalGains».name (toJson (c.capitalGains + gain))
      let before := FrGlobal.pitLine args c.raw
      let after := FrGlobal.pitLine args withGain
      [flatCharge .pit "Income tax arising on ordinary listed-share disposals"
        (TaxKernel.K.«incomeTax».int after - TaxKernel.K.«incomeTax».int before)
        (event := "disposals") (onDisposal := true)
        (statute := "CGI arts. 150-0 A I1 and 200 A 1 A2/B1; income 2024; incremental existing household income tax only; other disposal levies unassessed")] }

/-- CGI art. 200 A 1 A2/B1: report the nominal ordinary-share income tax
separately from the existing combined capital levies. No levy rate is changed.
CGI art. 1657 collection adjustments remain separate signed charges. -/
def frWithListedShareComponents (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map fun f =>
      if (f.id != some FrGlobal.FamilyIds.fam1100PlusValuesMobilieresPfuPrelevemen) then f else
      { f with run := fun args g prev =>
          let original := f.run args g prev
          if !(g.year == 2025 || g.year == 2026) || g.entity != .household ||
              g.disposals.isEmpty || !g.incomes.isEmpty || !g.transfers.isEmpty ||
              !(g.disposals.all (fun d => d.kind == .listedShares && d.listed)) then original else
          let c := m.route g
          if c.gross != 0 || c.capitalGains != 0 || c.interest != 0 || c.dividends != 0 ||
              c.rentalIncome != 0 || c.charitable != 0 || c.pensionContributions != 0 ||
              !c.children.isEmpty || TaxKernel.K.«frCapitalScaleOption».bool c.raw ||
              TaxKernel.K.«frTaxFavouredSecuritiesAccount».bool c.raw ||
              TaxKernel.K.«frCapitalLossCarryForward».int c.raw != 0 then original else
          let gain := isum (g.disposals.map (·.gain))
          if gain <= 0 then original else
          let withGain := { c with capitalGains := gain, raw := c.raw.setObjVal! TaxKernel.K.«capitalGains».name (toJson gain) }
          let before := m.pit args c
          let after := m.pit args withGain
          let nominal := TaxKernel.K.«flatTax».int (after.getObjValD TaxKernel.K.«detail».name) - TaxKernel.K.«flatTax».int (before.getObjValD TaxKernel.K.«detail».name)
          match original with
          | [old] =>
            if old.credit != 0 || nominal < 0 || nominal > old.due then original else
            [{ old with tax := "Nominal income tax on ordinary listed-share disposals", gross := nominal, due := nominal, statute := "CGI art. 200 A 1 A2/B1; native year-specific nominal income tax before CGI1657 collection; ordinary household listed shares" },
             { old with tax := "Other capital levies on ordinary listed-share disposals", gross := old.gross - nominal, due := old.due - nominal, statute := old.statute ++ "; existing combined amount less separately reported nominal income tax; rate and rounding preserved" }]
          | _ => original } }

/-- CGI art. 1657, 1 bis: "ne sont pas mises en recouvrement ... inférieur à 61 €",
version 2025-02-16, the current non-indexed collection rule for 2025/2026.
On an ordinary share-only household without credits, use the year's native PIT
collection result to remove its uncollected nominal PFU from the existing
combined disposal levy. Other combined-levy calculations are unchanged. -/
def frWithListedShareCollection (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [{
      name := "1100 listed-share income-tax collection adjustment"
      covers := []
      run := fun args g _ =>
        if !(g.year == 2025 || g.year == 2026) || g.entity != .household ||
            g.disposals.isEmpty || !g.incomes.isEmpty || !g.transfers.isEmpty ||
            !(g.disposals.all (fun d => d.kind == .listedShares && d.listed)) then [] else
        let c := m.route g
        if c.gross != 0 || c.charitable != 0 || c.pensionContributions != 0 ||
            !c.children.isEmpty || TaxKernel.K.«frCapitalScaleOption».bool c.raw ||
            TaxKernel.K.«frTaxFavouredSecuritiesAccount».bool c.raw ||
            TaxKernel.K.«frCapitalLossCarryForward».int c.raw != 0 then [] else
        let netGain := isum (g.disposals.map (·.gain))
        if netGain <= 0 then [] else
        let withGain := { c with capitalGains := c.capitalGains + netGain, raw := c.raw.setObjVal! TaxKernel.K.«capitalGains».name (toJson (c.capitalGains + netGain)) }
        let before := m.pit args c
        let after := m.pit args withGain
        let nominal := TaxKernel.K.«flatTax».int (after.getObjValD TaxKernel.K.«detail».name) -
          TaxKernel.K.«flatTax».int (before.getObjValD TaxKernel.K.«detail».name)
        if TaxKernel.K.«incomeTax».int before != 0 || TaxKernel.K.«incomeTax».int after != 0 ||
            TaxKernel.K.«rni».int (after.getObjValD TaxKernel.K.«detail».name) != 0 || nominal <= 0 then [] else
        [flatCharge .pit "Income-tax collection adjustment on listed-share disposals" (-nominal)
          (event := "disposals") (onDisposal := true)
          (statute := "CGI art. 1657 1 bis; 2025/2026 native household collection result; ordinary share-only inputs without credits; uncollected nominal income tax removed, other existing combined levies unchanged")] }] }

/-- CGI art. 200 A, income 2024: expose the existing year-aware legacy PIT.
Held official text: fr/law/2024/200-A.md, version 2020-12-31,
SHA256 c227d7c05dc46bf01b2bb614429c3769a1ebb4c68c497bee17324ec4eff4e7f4.
No annual parameter is copied from 2025. Other global families remain
unassessed for 2024; the 2025 and 2026 correction layers are not applied here. -/
def frLegacy2024 : TaxKernel.Global.GlobalModel :=
  let legacy := FrGlobal.model.forYear {
    year := 2024
    pit := .same "CGI art. 200 A, income 2024; existing legacy PIT reads the input year and selects FrTax.p2024; held official version 2020-12-31"
    extra := [frListedDisposals2024]
    keepUnsupported := false
    unsupported := fun _ g => if g.disposals.isEmpty then [] else
      ["2024 disposal assessment covers only ordinary listed shares of a household without a scale election, special account or prior carried losses; social levies and additional surtaxes on these records are not assessed. Other disposal classes remain unassessed."]
    notes := ["2024: existing native household PIT plus ordinary listed-share disposal income tax; additional disposal social levies/surtaxes and other global tax families are unassessed."] }
  { legacy with
    -- CGI arts. 200 A, 1 A and 28: income records enter the same statutory household bases.
    route := fun g => FrGlobal.MF.foldRecords [.interest, .dividend, .rent] g g.household
    -- CGI art. 200 A dates ordinary income tax; other native charges retain their markers.
    -- The named capital-income allocation remains unchanged.
    pitCharges := fun j => (FrGlobal.pitCharges j).map fun c =>
      if c.isId legacyIncomeTaxId then c.citeYear 2024 "CGI art. 200 A; existing year-aware legacy PIT"
      else c }

/-- `frglobal`: native legacy mode; dated global mode for 2024, 2025 and 2026. -/
def main (args : List String) : IO UInt32 :=
  let dated := FrGlobal.ParticipationExpense.dated (FrGlobal.OwnerLoans.wrapDated FrGlobal.OwnerLoans.params FrGlobal.OwnerLoans.params26 (FrGlobal.ParticipationLoss.dated (FrGlobal.IncomeCharacterConcepts.dated (FrGlobal.HouseholdConcepts.dated (FrGlobal.CxxConcepts.wrap (FrGlobal.CxeConcepts.wrapD FrGlobal.MF.dated))))))
  let dated := { dated with base := frWithListedShareCollection (frWithListedShareComponents dated.base), years := dated.years.map (fun m => frWithListedShareCollection (frWithListedShareComponents m)) }
  TaxKernel.Global.datedMain (fun a => legacyMain ("fr" :: a))
    { dated with years := frLegacy2024 :: dated.years } args
