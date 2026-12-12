import ByGlobal.Corporate
import TaxKernel.Global2

/-! # Belarus 2026: income tax withheld on services of non-resident individuals (1200, entry 6) (builder B4)

Reviewer L3 by 6 and reviewer R3 by pit (A): Закон № 127-З (30.12.2025) ст. 2 п. 98 (НК ст. 214 п. 1.2, 1.3, from 1.1.2026):
for a foreign individual not permanently resident in Belarus the tax agent itself computes 25 % on the aggregate of
ст. 199 п. 8² incomes (they include remuneration under civil-law contracts for work and services) above 350 000 BYN to
600 000 BYN and 30 % above 600 000 BYN in the tax period, 13 % below (ст. 214 п. 1.1). Each payment is taken as the
recipient's whole such income for the year (listed). The 2025 charges are kept; their statute gets the 2026 citation.
-/

namespace ByGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global ByGlobal.Corporate

def st26 : String := "2026: НК ст. 214 п. 1.1-1.3 as amended by Закон № 127-З (30.12.2025) ст. 2 п. 98, from 1.1.2026: 13 %; the tax agent applies 25 % above 350 000 BYN to 600 000 BYN and 30 % above 600 000 BYN of a non-resident foreign individual's ст. 199 п. 8² income for the tax period (one payment taken as the year's income)"

/-- ст. 214 п. 1.1-1.3 on one payment (bp ticks, as `Wht.amount`). -/
def bandTicks (a : Int) : Int := 1300 * min a 350000 + 2500 * pos (min a 600000 - 350000) + 3000 * pos (a - 600000)

def bandAmount (a : Int) : Int := p10whti.round.ofTicks (bandTicks (pos a))

def p10F26 : Family :=
  { name := "1200 Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам) (pass 10)", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
        let ch := p10whti.chargeOf p i
        if p.kind == .services && !p.toCompany then
          { ch with gross := bandAmount p.amount, due := bandAmount p.amount, statute := ch.statute ++ "; " ++ st26 }
        else ch }

def notes26 (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && !p.toCompany) then
    ["1200 withholding (individuals): each services payment to a non-resident individual is taken as the recipient's whole ст. 199 п. 8² income for 2026 (25 % above 350 000 BYN, 30 % above 600 000 BYN)",
     "1200 withholding: a non-resident individual is taken as acting outside an individual-entrepreneur registration in Belarus (13 %, not the 20 % of ст. 214 п. 3)"]
  else []

def co (ps : List Payment) : CanonGlobal :=
  { id := "c", year := 2026, entity := .company, household := { id := "c", year := 2026 }, company := { profit := 100000, paymentsAbroad := ps } }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p10F26.name == "1200 Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам) (pass 10)"
-- 100 000: 13 % as in 2025; 500 000: 45 500 + 25 % x 150 000 = 83 000 (2025: 65 000); 1 000 000: 45 500 + 62 500
-- + 30 % x 400 000 = 228 000 (2025: 130 000); the limits 350 000 / 600 000
#guard [100000, 500000, 1000000, 350000, 350100, 600000, 600100].map bandAmount == [13000, 83000, 228000, 45500, 45525, 108000, 108030]
#guard [100000, 500000, 1000000].map (fun a => p10whti.amount { kind := .services, amount := a, toCompany := false }) == [13000, 65000, 130000]
#guard ((p10F26.run [] (co [{ kind := .services, amount := 500000, toCompany := false }, { kind := .services, amount := 500000, toCompany := true }, { kind := .dividend, amount := 500000, toCompany := false }]) []).map (·.due)) == [83000, 0, 0]
-- a payment no rule matches stays the 2025 placeholder (statute `noWhtRule`, listed grade C by the kernel)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((p10F26.run [] (co [{ kind := .dividend, amount := 500000, toCompany := false }]) []).map (·.statute)) == [noWhtRule]

end ByGlobal.Y2026.Corporate
