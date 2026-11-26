#!/usr/bin/env python3
"""CX2 item 3: AU genuine redundancy and ETP caps (terminationPayment), FR company car (companyCarListPrice).
Writes CX2/specs/<CC>.lean from CXH/specs/<CC>.lean."""
import os, sys
C = os.path.expanduser("global/loopholes/cover")
os.makedirs(f"{C}/CX2/specs", exist_ok=True)


def rep(s, a, b, what):
    if s.count(a) != 1:
        sys.exit(f"{what}: pattern {s.count(a)}x: {a[:70]!r}")
    return s.replace(a, b)


au = open(f"{C}/CXH/specs/AU.lean", encoding="utf-8").read()
au = rep(au, "def auRules (lct : Int) : List Rule := [\n", '''/-- ITAA 1997 s. 83-170: tax-free part of a genuine redundancy (or early retirement scheme) payment: base amount plus
service amount for each completed year of service (indexed); the rest of the payment is an employment termination
payment (ETP) -/
def auEtp (a : Json) (grBase grPer : Int) : Int :=
  let t := pos (num a "terminationPayment")
  if flag a "genuineRedundancy" then pos (t - (grBase + grPer * pos (num a "serviceYears"))) else t
/-- the cap that limits the concessional rate: the ETP cap for an excluded ETP (a genuine redundancy payment above
its tax-free part, s. 82-10 (4)), else the smaller of the ETP cap and the whole-of-income cap of 180,000 AUD less
the other taxable income of the year -/
def auEtpCap (a : Json) (etpCap : Int) : Int :=
  if flag a "genuineRedundancy" then etpCap
  else min etpCap (pos (180000 - num a "wages" - num a "selfEmployment" - num a "pension"))

def auRules (lct grBase grPer etpCap : Int) : List Rule := [
  { key := "terminationPayment", who := .adult, name := "ETP taxable component within the cap (preservation age or over)",
    statute := "ITAA 1997 s. 82-130 (life benefit ETP), s. 82-10 (2) and (4) (taxable component taxed at no more than 15 % within the ETP cap at or above preservation age; 30 % below it), s. 83-170 (tax-free part of a genuine redundancy payment); Medicare levy 2 %",
    taxable := fun a _ => if num a "age" ≥ 60 then min (auEtp a grBase grPer) (auEtpCap a etpCap) else 0,
    acts := [.flat "Tax on employment termination payment (within cap)" 1700] },
  { key := "terminationPayment", who := .adult, name := "ETP taxable component within the cap (below preservation age)",
    statute := "ITAA 1997 s. 82-10 (3) (taxable component taxed at no more than 30 % within the ETP cap below preservation age); Medicare levy 2 %",
    taxable := fun a _ => if num a "age" < 60 then min (auEtp a grBase grPer) (auEtpCap a etpCap) else 0,
    acts := [.flat "Tax on employment termination payment (within cap)" 3200] },
  { key := "terminationPayment", who := .adult, name := "ETP taxable component above the cap",
    statute := "ITAA 1997 s. 82-10 (top marginal rate 45 % on the taxable component above the applicable cap: ETP cap 245,000 AUD in 2024-25 and 260,000 AUD in 2025-26, whole-of-income cap 180,000 AUD for non-excluded ETPs); Medicare levy 2 %",
    taxable := fun a _ => pos (auEtp a grBase grPer - auEtpCap a etpCap),
    acts := [.flat "Tax on employment termination payment (above cap)" 4700] },
''', "AU")
au = rep(au, "def rules25 : List Rule := auRules 89332\ndef rules26 : List Rule := auRules 91387",
         "/-- genuine redundancy tax-free amounts and ETP cap: 2024-25 12,524 AUD + 6,264 AUD a year, ETP cap 245,000 AUD; 2025-26\n13,100 AUD + 6,552 AUD a year, ETP cap 260,000 AUD (indexed, ITAA 1997 s. 83-170 (3), s. 82-160) -/\n"
         "def rules25 : List Rule := auRules 89332 12524 6264 245000\ndef rules26 : List Rule := auRules 91387 13100 6552 260000", "AU2")
open(f"{C}/CX2/specs/AU.lean", "w", encoding="utf-8").write(au)

fr = open(f"{C}/CXH/specs/FR.lean", encoding="utf-8").read()
fr = rep(fr, "def rules25 : List Rule := (frRules 47100 2460)", '''/-- company car made available from 1 February 2025 (purchased, five years old or less) -/
def frCar (evCap : Int) : Rule :=
  { key := "companyCarListPrice", who := .adult, name := "Avantage en nature véhicule (évaluation forfaitaire)",
    statute := "CGI art. 82; CSS art. L242-1; arrêté du 10 décembre 2002 art. 3 as amended by the arrêté du 25 février 2025 (véhicule acheté mis à disposition depuis le 1er février 2025: 15 % du coût d'achat par an, 20 % lorsque l'employeur prend en charge le carburant; véhicule électrique respectant l'éco-score: abattement de 70 % dans la limite de 4 582 EUR en 2025 et 4 641,60 EUR en 2026); vehicles over five years (10 %), leased vehicles (50 % of the annual cost) and vehicles made available before 1 February 2025 not modelled",
    taxable := fun a _ =>
      let v := bp (num a "companyCarListPrice") (if flag a "carFuelProvided" then 2000 else 1500)
      if str a "carFuelType" == "electric" then v - min (bp v 7000) evCap else v,
    acts := [.add "wages" .income] }

def rules25 : List Rule := (frRules 47100 2460)''', "FR1")
fr = rep(fr, "++ [frMicroSocial 47100 2460]", "++ [frMicroSocial 47100 2460, frCar 4582]", "FR2")
fr = rep(fr, "++ [frMicroSocial 48060 2610]", "++ [frMicroSocial 48060 2610, frCar 4641]", "FR3")
open(f"{C}/CX2/specs/FR.lean", "w", encoding="utf-8").write(fr)
print("specs written: AU FR")
