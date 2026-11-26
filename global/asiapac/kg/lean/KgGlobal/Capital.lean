import KgGlobal.Pit
import TaxKernel.Global2.Lease

/-!
# Kyrgyzstan 2025: income tax on dividends (1100)

(B.) Tax Code 2022: dividends 10 %.

2025 fix (FINDINGS KG 2025-FIX-2): art. 191 ч. 7 п. 4 in every 2025 edition read (cbd 34825, 36891 to
Law 185 of 31.07.2025) does not tax "дивиденд, полученный
физическим лицом - резидентом, гражданином Кыргызской Республики, за исключением дивиденда, полученного от участия в
иностранной организации". Law No. 243 of 29.10.2025 replaced it by п. 4-1 (citizens whatever their residence and
resident non-citizens). So a domestic dividend is a cited zero for a resident citizen (an adult with no nationality
or residence given is taken as a resident KG citizen); a non-citizen or non-resident recipient pays 10 % unless the
line is dated from 29.10.2025 and п. 4-1 covers the recipient.
-/

namespace KgGlobal.Capital
open TaxKernel TaxKernel.Global

/-- art. 191 ч. 7 п. 4 (to 28.10.2025) and п. 4-1 (from 29.10.2025): is adult `p`'s domestic dividend exempt? -/
def exempt25 (g : CanonGlobal) (p : Nat) : Bool :=
  let f := adultNationality g p
  let cit := (f.national? "KG").getD true
  let res := f.resident.getD true
  let late := match lineDate? g with
    | some d => if d < "2025-10-29" then false else true
    | none => false
  if late then cit || res else cit && res

def stat25 (g : CanonGlobal) : String :=
  match lineDate? g with
  | some d => if d < "2025-10-29" then statItem4 else statItem41
  | none => statItem4
where
  statItem4 : String := "Tax Code 2022 art. 191 ч. 7 п. 4 (2025 text): dividends of a resident KG citizen, other than from a foreign organisation, not taxed"
  statItem41 : String := "Tax Code 2022 art. 191 ч. 7 п. 4-1 (Law No. 243 of 29.10.2025): domestic dividends of KG citizens and resident non-citizens not taxed"

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        if exempt25 g i.person then
          charge .pit "Подоходный налог с дивидендов (освобождены)" i.amount pos (fun _ => 0) (event := s!"income {k + 1}") (level := .central) (statute := stat25 g)
        else
          charge .pit "Подоходный налог с дивидендов (10 %)" i.amount pos (fun b => divR .down (1000 * b) BP) (event := s!"income {k + 1}") (level := .central)
            (statute := "Tax Code 2022 (10 %); art. 191 ч. 7 п. 4 / 4-1 do not cover this recipient (not a KG citizen, or not resident before 29.10.2025)")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- 2025 fix: a resident citizen's domestic dividend is a cited zero (art. 191 ч. 7 п. 4)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [0]
private def hh (adult extra : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0"
      ++ adult ++ "}]}, \"incomes\": [{\"kind\": \"dividend\", \"amount\": 100000}, {\"kind\": \"dividend\", \"amount\": 50000, \"foreign\": true}]" ++ extra ++ "}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- citizen (given or by default): exempt; the foreign dividend is not in this family
#guard (fam0.run [] (hh ", \"nationality\": \"KG\"" "") []).map (·.due) == [0]
#guard (fam0.run [] (hh "" "") []).map (·.due) == [0]
-- resident non-citizen: 10 % before 29.10.2025, exempt from that day (п. 4-1)
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\"" "") []).map (·.due) == [10000]
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\"" ", \"date\": \"2025-10-28\"") []).map (·.due) == [10000]
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\"" ", \"date\": \"2025-10-29\"") []).map (·.due) == [0]
-- non-resident citizen: 10 % before 29.10.2025, exempt from that day; non-resident non-citizen: 10 % throughout
#guard (fam0.run [] (hh ", \"nationality\": \"KG\", \"resident\": false" "") []).map (·.due) == [10000]
#guard (fam0.run [] (hh ", \"nationality\": \"KG\", \"resident\": false" ", \"date\": \"2025-11-01\"") []).map (·.due) == [0]
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\", \"resident\": false" ", \"date\": \"2025-11-01\"") []).map (·.due) == [10000]

end KgGlobal.Capital
