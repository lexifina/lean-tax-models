import R4Common

/-! # CI 2025: Capital (P3-P7; generated from specs/pkgs/ci.json)

IRVM on dividends received by individuals (17 %) (CGI (cgici.com V2025) art. 182 as amended by loi n° 2024-1109 (annexe fiscale 2025) art. 37-1): art. 182: 15 % for 'les produits et toutes les sommes imposables à l'impôt sur le revenu des valeurs mobilières non visés par le présent article'; 'Ce taux est porté à 17 % en ce qui concerne les revenus ci-dessus dont le bénéficiaire est une personne physique. Ce taux s'applique aux distributions effectuées à partir de l'année 2025.'

Impôt sur le revenu des créances on individuals' bank deposit interest (13,5 %) (CGI (cgici.com V2025) art. 192-193 [text version: CGI, DGI edition 2025 ('V2025' on cgici.com, incorporating the LF 2025 annex)]): art. 193 1°: 'Le taux de l'impôt sur le revenu des créances est fixé à 18 %'; 2° a): deposits with banks, term up to 1 year, individuals ('Particuliers') 13,5 %; b) current accounts, individuals 13,5 %. -/

namespace CiGlobal
open TaxKernel TaxKernel.Global

def irvmDiv : Family :=
  R4.finalWhtFamily .dividend "IRVM on dividends received by individuals (17 %)" 1700 "CGI (cgici.com V2025) art. 182 as amended by loi n° 2024-1109 (annexe fiscale 2025) art. 37-1"

def irvmDivT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((irvmDiv.run [] irvmDivT []).map (·.due)) == [170000]

/-- CGI 2025/2026 arts. 192(4), 193(2)(b), 214: « Compte courant - Particuliers : 13,5 % »;
art. 214 exempts savings passbooks. A household aggregate needs the payer and account kind because
bank term deposits over one year have different rates under art. 193(2)(a).
Official DGI-linked CGI V2025/V2026 pages 56, 57, 63: https://cgici.com/V2025/page-57.html
and https://cgici.com/V2026/page-57.html; page 57 SHA-256
2db366c70fad9501d1e2a236a6456913821ca36abe3843888d847c5da6591cd7 in both years.
Held art. 214 pages: V2025 SHA-256 e479f9415e1979be152318ef9b7d92b18bf1030dfb0847816e30bc430a5618bc;
V2026 SHA-256 3101987774131895eb4b87350b3b20b954758578f69eae19e6599919ebac3429. -/
private def aggregateInterestIsCurrentBank (g : CanonGlobal) : Bool :=
  let facts : Lean.Json :=
    match g.raw.getObjVal? "incomePayers" with
    | .ok payers =>
      match payers.getObjVal? "interest" with
      | .ok interestFacts => interestFacts
      | _ => .null
    | _ => .null
  let payer : String :=
    match facts.getObjVal? "payer" with
    | .ok (.str s) => s
    | _ => ""
  let resident : Bool :=
    match facts.getObjVal? "payerResident" with
    | .ok (.bool b) => b
    | _ => false
  let accountType : String :=
    match facts.getObjVal? "accountType" with
    | .ok (.str s) => s
    | _ => ""
  payer == "bank" && resident && accountType == "current"

def ircInt : Family :=
  let items := R4.finalWhtFamily .interest "Impôt sur le revenu des créances on individuals' bank deposit interest (13,5 %)" 1350 "CGI (cgici.com V2025) art. 192-193 [text version: CGI, DGI edition 2025 ('V2025' on cgici.com, incorporating the LF 2025 annex)]"
  { items with
    run := fun args g p =>
      let existing := items.run args g p
      if g.entity == .company || g.household.interest <= 0 || !(aggregateInterestIsCurrentBank g) then existing
      else existing ++
        [charge .pit "Impôt sur le revenu des créances on individuals' bank deposit interest (13,5 %)"
          g.household.interest id (fun y => divR .down (1350 * pos y) BP)
          (event := "household interest (current account)")
          (statute := "CGI 2025/2026 arts. 192(4), 193(2)(b), 214: individual domestic-bank current account, 13,5 %")] }

def ircIntT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1000000 }] }
#guard ((ircInt.run [] ircIntT []).map (·.due)) == [135000]

def capitalNotes (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.interest > 0 && !(aggregateInterestIsCurrentBank g) then
    ["1100 aggregate interest: IRC account type, domestic bank payer and residency are not all supplied; current-account rate requires incomePayers.interest {payer: bank, payerResident: true, accountType: current} (CGI arts. 192(4), 193(2)(b), 214)"]
  else []

end CiGlobal
