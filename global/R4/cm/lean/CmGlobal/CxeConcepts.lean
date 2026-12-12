import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Cameroon: registered parent-company capital participation, CGI article 13.
The missing country module is restored with the one statutory participation rule
that the prior compiled parameters contained; no other concept regime was set.
Official source: https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20SITE%20DGI%20VERSION%20FRANCAISE.pdf
Actual held primary: XQ1/sources/cm_cgi2026_primary396.pdf, article 13.

`article13RegisteredCapitalParticipation` asserts that the parent and subsidiary
have the legal forms specified in article 13, both seats are in CEMAC, and all
reported net dividend products concern registered shares held continuously from
issue or covered by the required two-year registered-holding undertaking.
It also asserts that the financial-enterprise exclusion for IRCM-exempt products
does not apply. A holding period or cost alone does not establish these facts.
The explicit ownership threshold remains 25 % of the subsidiary's capital.
-/
namespace CmGlobal.CxeConcepts
open TaxKernel TaxKernel.Global Lean

def qualified (g : CanonGlobal) : Bool :=
  g.entity == .company &&
  g.company.flags.contains "article13RegisteredCapitalParticipation" &&
  decide (2500 ≤ g.company.participationBp)

def adjust (g : CanonGlobal) : CanonGlobal :=
  if !qualified g then g else
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let products := pos (TaxKernel.K.«dividendsReceived».int j)
  let deduction := divR .down (9000 * products) BP
  if products == 0 then g else
  let j' := (j.setObjVal! TaxKernel.K.«exemptIncome».name
    (toJson (TaxKernel.K.«exemptIncome».int j + deduction))).setObjVal! TaxKernel.K.«dividendsReceived».name (toJson (0 : Int))
  { g with company := parseCompany j', raw := g.raw.setObjVal! TaxKernel.K.«company».name j' }

/-- Income and disposal items are not priced by the CM families. -/
def incomeRecordNotes (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  (if g.incomes.any (fun i => i.kind == .services && i.amount != 0) then
    ["household service income records are not computed"] else []) ++
  (if g.incomes.any (fun i => i.kind == .selfEmployment && i.amount != 0) then
    ["household self-employment income records are not computed"] else []) ++
  (if g.incomes.any (fun i => i.kind == .royalty && i.amount != 0) then
    ["household royalty income records are not computed"] else []) ++
  (if g.disposals.any (fun d =>
    (d.kind == .listedShares || d.kind == .unlistedShares || d.kind == .bonds) &&
      (d.proceeds != 0 || d.cost != 0 || d.costs != 0)) then
    ["household securities disposal gains are not computed"] else []) ++
  (if g.disposals.any (fun d =>
    (d.kind == .home || d.kind == .realEstate || d.kind == .land) &&
      (d.proceeds != 0 || d.cost != 0 || d.costs != 0)) then
    ["household real-property disposal gains are not computed"] else [])

def wrap (m : GlobalModel) : GlobalModel :=
  let fs := m.families.map fun f =>
    { f with run := fun args g prev => f.run args (adjust g) prev }
  { m with families := fs, unsupported := fun args g => m.unsupported args g ++ incomeRecordNotes g }

def wrapD (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end CmGlobal.CxeConcepts
