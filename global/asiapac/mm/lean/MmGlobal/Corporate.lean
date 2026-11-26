import MmGlobal.Pit

/-!
# Myanmar 2025-26: income tax on companies (1200)

Union Tax Law 2025 and the Income Tax Law 1974: not(B from the IRD tables).
* Companies 22 %. Withholding on non-residents: `wht` below (22.11.2026).
-/

namespace MmGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 2200 }

def citStatute : String := "Income Tax Law 1974 s. 14; Union Tax Law 2025"

/-! ## Withholding on payments to non-residents (OECD 1200/1100; 2025 fix, mm 3)
IRD pamphlet "Withholding Tax - WHT" (ird.gov.mm, dated 20.6.2024; the
same file in copy of 19.5.2025, 19.12.2025, 9.1.2026 and served on 22.11.2026), rate table items (က)-(ဃ),
column non-resident foreigners: interest 15 %; royalties (licences, trademarks, patents) 15 %; procurement of works and
services under contract, by state bodies (ဂ) or private / JV companies (ဃ), 2.5 %; final for non-residents unless they
file. Income Tax Law s. 15 and MOPF Notification 47/2017 as amended (the notification, in legacy-font Burmese, not read:
). Model: every `paymentsAbroad` of a company is a payment to a non-resident; the table has no dividend rate
(such payments are listed incomplete by the kernel); double tax agreement rates not applied. -/
def whtSt : String :=
  "Income Tax Law s. 15; MOPF Notification 47/2017 as amended, per IRD pamphlet 'Withholding Tax - WHT' (20.6.2024), items (က)-(ဃ), non-resident column"
def wht : Wht :=
  { name := "Withholding on non-residents",
    rules := [{ kind := .interest, rateBp := 1500, statute := whtSt ++ ": interest 15 %" },
              { kind := .royalty, rateBp := 1500, statute := whtSt ++ ": royalties 15 %" },
              { kind := .services, rateBp := 250, statute := whtSt ++ ": works and services under contract 2.5 %" }] }

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit.citCharge g.company citStatute] },
   wht.family]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.company.paymentsAbroad.isEmpty then
    ["withholding on non-residents: rates of the IRD pamphlet (20.6.2024), the notification not read; interest paid to a payee registered and filing in Myanmar and double tax agreement rates not modelled"]
  else []

#guard cit.citTax { profit := 1000000 } == 220000
-- withholding on non-residents: 15 % interest and royalties, 2.5 % services, no dividend rate
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 25000
#guard (wht.ruleFor { kind := .dividend, amount := 1000000 }).isNone
def whtT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { paymentsAbroad := [{ kind := .interest, amount := 2000000 }, { kind := .services, amount := 4000000, toCompany := false }] } }
#guard (wht.family.run [] whtT0 []).map (·.due) == [300000, 100000]
#guard (wht.family.run [] { whtT0 with entity := .household } []).isEmpty

end MmGlobal.Corporate
