import PeGlobal.Y2026.Model

/-!
Peru national individual income tax, 2025 and 2026: source classification of
additional rent, interest and dividends. SUNAT TUO LIR, official current copies read26November2026:
* Art6, https://www.sunat.gob.pe/legislacion/renta/ley/capii.pdf:
  "el impuesto recae solo sobre las rentas gravadas de fuente peruana" for
  non-domiciled taxpayers; domiciled taxpayers have worldwide income scope.
* Art51, https://www.sunat.gob.pe/legislacion/renta/ley/capvi.pdf:
  "únicamente si de dichas operaciones resultara una renta neta, la misma se
  sumará a la renta neta del trabajo o a la renta neta empresarial".
* Art51-A, same official chapter:
  "se deducirá de la renta bruta los gastos necesarios para producirla y
  mantener su fuente".

Explicit foreign rent, interest and dividends cannot use the domestic capital
income schedule. The
foreign net result, taxpayer classification and settlement remain uncomputed.
No gross-to-net assumption or exemption follows from this exclusion. Dates
are not interpreted as receipts: art57(b), Law32430 from1January2026, needs
receipt/accrual facts. Full original-language clauses, version dates, hashes
and both-year conditions: owners/PE/rental_review/LAW.json and
owners/PE/foreign_financial/LAW.json.
-/

namespace PeGlobal.RentalSource
open TaxKernel TaxKernel.Global

def excluded (i : Income) : Bool :=
  (i.kind == .rent || ((i.kind == .interest || i.kind == .dividend) && i.amount != 0)) && i.foreign

def readYear (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026)

def domesticInputs (g : CanonGlobal) : CanonGlobal :=
  if readYear g then { g with incomes := g.incomes.filter (fun i => !excluded i) }
  else g

def unresolved (g : CanonGlobal) : Bool :=
  readYear g && g.incomes.any (fun i => excluded i && i.amount != 0)

def unresolvedRent (g : CanonGlobal) : Bool :=
  readYear g && g.incomes.any (fun i => i.kind == .rent && i.foreign && i.amount != 0)

def unresolvedFinancial (g : CanonGlobal) : Bool :=
  readYear g && g.incomes.any (fun i =>
    (i.kind == .interest || i.kind == .dividend) && i.foreign && i.amount != 0)

def financialNote : String :=
  "Foreign-source interest/dividend income unresolved: excluded from the domestic capital-income schedule. LIR arts6,51,51-A,53 require taxpayer/source classification, net foreign results, expenses and work-or-business annual aggregation. No foreign tax or exemption computed; withheld-credit settlement, instrument/beneficiary classification and timing remain unresolved. The foreign-securities disposal exception is not inferred. Current official SUNAT chapters read for2025/2026."

def sourceNote : String :=
  "Foreign-source rental income unresolved: excluded from the domestic capital-income schedule. LIR arts6,51,51-A,53 require the applicable taxpayer/source classification and net foreign results, expenses and annual aggregation. No foreign tax or exemption computed here; withheld-credit settlement is unresolved. Official SUNAT chapters read26November2026 for2025/2026."

def legacyRouteNote : String :=
  "additional capital income is routed into the 1.x household totals and taxed as the 1.x model taxes them (its conventions: split between adults, long-held listed shares)"

def withSource (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if (f.id == some AmerCommon.capitalStackId) then
        { f with run := fun args g prior => f.run args (domesticInputs g) prior }
      else f,
    unsupported := fun args g =>
      let notes := m.unsupported args g
      if !unresolved g then notes else
      notes.map (fun s => if s == legacyRouteNote then
        (if unresolvedFinancial g then
          "Additional domestic capital income retains the household route; explicit foreign-source capital income is excluded from that schedule and remains unresolved."
         else "Additional domestic capital income retains the household route; foreign-source rent is excluded from that schedule and remains unresolved.")
        else s) ++ (if unresolvedRent g then [sourceNote] else []) ++
          (if unresolvedFinancial g then [financialNote] else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withSource d.base, years := d.years.map withSource }

end PeGlobal.RentalSource
