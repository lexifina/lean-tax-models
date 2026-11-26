import TaxKernel.Global
import TaxKernel.Global2.MultiYear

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
  let j := g.raw.getObjValD "company"
  let products := pos (intField j "dividendsReceived")
  let deduction := divR .down (9000 * products) BP
  if products == 0 then g else
  let j' := (j.setObjVal! "exemptIncome"
    (toJson (intField j "exemptIncome" + deduction))).setObjVal! "dividendsReceived" (toJson (0 : Int))
  { g with company := parseCompany j', raw := g.raw.setObjVal! "company" j' }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map fun f =>
      { f with run := fun args g prev => f.run args (adjust g) prev } }

def wrapD (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end CmGlobal.CxeConcepts
