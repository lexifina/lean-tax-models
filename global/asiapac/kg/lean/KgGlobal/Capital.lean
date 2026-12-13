import KgGlobal.Pit
import TaxKernel.Global2.Lease
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kyrgyzstan 2025: income tax on dividends (1100)

(B.) Tax Code 2022: dividends 10 %.

2025 correction (ownkg, 2026-11-26): Law 243 of 29 October 2025 art. 6(60)(г), third paragraph,
adds art. 191(7)(4-1). Its commencement is 1 January 2025 by Law 243 art. 17, not the enactment date:
"абзаца третьего подпункта \"г\" пункта 60 статьи 6, который вступает в силу с 1 января 2025 года".
Thus a domestic dividend is exempt for a KG citizen (any residence) or resident non-citizen throughout 2025.
The old item 4 separately exempts a non-resident's dividend from profit taxed under art. 240(5): stated by
`profitTaxedUnderArticle240_5` on the income record. The payer's qualification is not calculated here.
Official tax-authority Law 243 version 471 and held Tax Code edition 36891: owners/KG/FIXES.md and
sources/cycle2_sources.json. Missing nationality/residence retains the resident-citizen convention.
-/

namespace KgGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Art. 191(7)(4-1), effective throughout 2025 by Law 243 art. 17. -/
def exempt25 (g : CanonGlobal) (p : Nat) : Bool :=
  let f := adultNationality g p
  let cit := (f.national? (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.KG)).getD true
  let res := f.resident.getD true
  cit || res

def stat25 (_ : CanonGlobal) : String :=
  "Tax Code 2022 art. 191(7)(4-1); Law 243 art. 6(60)(г), paragraph 3, and art. 17: domestic dividends of KG citizens and resident non-citizens exempt from 2025-01-01"

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        let record := (TaxKernel.K.«incomes».arr g.raw)[k]?.getD Lean.Json.null
        let specialProfit := !((adultNationality g i.person).resident.getD true) && TaxKernel.K.«profitTaxedUnderArticle240_5».bool record
        if exempt25 g i.person || specialProfit then
          charge .pit "Подоходный налог с дивидендов (освобождены)" i.amount pos (fun _ => 0) (event := s!"income {k + 1}") (level := .central) (statute := if specialProfit && !(exempt25 g i.person) then
            "Tax Code 2022 art. 191(7)(4): non-resident dividend from profit taxed under art. 240(5) (2025)"
          else stat25 g)
        else
          charge .pit "Подоходный налог с дивидендов (10 %)" i.amount pos (fun b => divR .down (1000 * b) BP) (event := s!"income {k + 1}") (level := .central)
            (statute := "Tax Code 2022 arts. 197(1), 191(7)(4), (4-1): ordinary domestic dividend of a non-resident non-citizen (2025)")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- 2025 fix (builder 6): a resident citizen's domestic dividend is a cited zero (art. 191 ч. 7 п. 4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [0]
private def hh (adult extra : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0"
      ++ adult ++ "}]}, \"incomes\": [{\"kind\": \"dividend\", \"amount\": 100000}, {\"kind\": \"dividend\", \"amount\": 50000, \"foreign\": true}]" ++ extra ++ "}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- citizen (given or by default): exempt; the foreign dividend is not in this family
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (hh ", \"nationality\": \"KG\"" "") []).map (·.due) == [0]
#guard (fam0.run [] (hh "" "") []).map (·.due) == [0]
-- Resident non-citizen: item 4-1 applies from 1 January 2025, including dates before enactment.
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\"" "") []).map (·.due) == [0]
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\"" ", \"date\": \"2025-10-28\"") []).map (·.due) == [0]
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\"" ", \"date\": \"2025-10-29\"") []).map (·.due) == [0]
-- Non-resident citizen exempt throughout 2025; non-resident non-citizen remains taxable unless special profit.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (hh ", \"nationality\": \"KG\", \"resident\": false" "") []).map (·.due) == [0]
#guard (fam0.run [] (hh ", \"nationality\": \"KG\", \"resident\": false" ", \"date\": \"2025-11-01\"") []).map (·.due) == [0]
#guard (fam0.run [] (hh ", \"nationality\": \"KZ\", \"resident\": false" ", \"date\": \"2025-11-01\"") []).map (·.due) == [10000]

end KgGlobal.Capital
