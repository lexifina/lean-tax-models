import R4Common
import TaxKernel.Global2

/-! # ZM 2025: Capital (P3-P7; generated from specs/pkgs/zm.json; gambling WHT added by ownzm)

* Withholding tax on dividends received by resident individuals (15 %, final): Income Tax Act Cap. 323 s. 81 and Charging Schedule (rate), per ZRA leaflet 'Withholding Taxes' (2023, copy of 2023-08-04, 'The rate of WHT on dividends is 15% for residents and 20% for non-residents and it is the final tax').
* Withholding tax on winnings from gaming, lotteries and betting (2025: 15 %; abolished effective 1 Jan 2026):
  - ITA Cap. 323 s. 82A (1) (g), (1C), (12) as substituted by Income Tax (Amendment) Act No. 43 of 2021 s. 10 (sha256 `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`):
    `"(g) winnings from gaming, lotteries and betting other than winnings received by an individual by virtue of employment or office;"`;
    `"(1C) Subsection (1)(g) shall not apply to a payment of winnings from a brick and mortar casino."`;
    `"(12) For the purposes of this section 'winnings' means anything won— (a) for lotteries, whether in money or in money's worth; or (b) from gaming or betting in money or money's worth less the total amount staked by the person;"`.
  - Charging Schedule para 7 item (viii) as amended by Income Tax (Amendment) Act No. 22 of 2024 s. 15 (c) (in operation 1 Jan 2025; sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`):
    `"(viii) tax required to be deducted from the payment of winnings from gaming, lotteries and betting shall be at the rate of fifteen percent;"`.
  - Abolished for 2026 by Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 12 (in operation 1 Jan 2026; sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`): `"12. Section 82A (1) of the principal Act is amended by the deletion of paragraph (g)."` -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global Lean

/-- Whether `incomes[i]` is paid by a non-resident (`foreign = true` or `payerResident = false`; kernel 2.17.0).
ITA Cap. 323 s. 14 (1) (b), s. 63 (1) (i), s. 81 (1) & s. 82A (1) (b) (sha256 `ee9fc06f...`):
domestic s. 81/s. 82A WHT applies only to Zambian-incorporated/resident payers; foreign-source dividends and interest received by
an ordinarily resident individual are assessable to progressive PIT under s. 14 (1) (b). -/
def recIsForeign (g : CanonGlobal) (i : Nat) (x : Income) : Bool :=
  if x.foreign then true else
  let rawIncs := arrField g.raw "incomes"
  if h : i < rawIncs.size then
    match rawIncs[i].getObjVal? "payerResident" with
    | .ok (.bool false) => true
    | _ => false
  else false

/-- Whether the 1.x household aggregate (`incomePayers.<k>.payerResident = false`; kernel 2.17.0) is foreign-source. -/
def aggIsForeign (g : CanonGlobal) (k : String) : Bool :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payerResident" with | .ok (.bool false) => true | _ => false)
      | _ => false)
  | _ => false

/-- Whether adult `idx` is tax-resident (ordinarily resident) in Zambia (default `true` when omitted).
Reads canonical `household.adults[idx].taxResident` (or alias `resident`), falling back to `household.taxResident`.
ITA Cap. 323 ss. 4, 14 (1) (a)-(b), 81, 82A & Charging Schedule paras 6 (1) (b) (i), 7 (ix) (
Act No. 17 of 2018 s. 17 (c), Act No. 15 of 2019 s. 11, Act No. 43 of 2021 s. 13 (g), Act No. 10 of 2025 s. 4 (a) (i); unchanged 2026). -/
def adultIsResident (g : CanonGlobal) (idx : Nat) : Bool :=
  let as := arrField g.household.raw "adults"
  let adultFlag : Option Bool :=
    if h : idx < as.size then
      match as[idx].getObjVal? "taxResident" with
      | .ok (.bool b) => some b
      | _ =>
        match as[idx].getObjVal? "resident" with
        | .ok (.bool b) => some b
        | _ => none
    else none
  match adultFlag with
  | some b => b
  | none =>
    match g.household.raw.getObjVal? "taxResident" with
    | .ok (.bool b) => b
    | _ => true

/-- Whether a domestic dividend record is paid by a person carrying on mining operations (0 % WHT under ITA Cap. 323
Charging Schedule para 6 (1) (c), as substituted by Income Tax (Amendment) Act No. 1 of 2009 s. 17 (e), held
sha256 `2564a498f774c20a2466c103ee8c03c4ed2540d7eafc00445fe75440ed0652d0`,
p. 11: `"(c) at the rate of zero per centum per annum for any dividends paid by any person carrying on mining operations."`;
unchanged 2025 & 2026; corroborated by ZRA WHT leaflet 2023 p. 2). Mineral processing alone does not qualify. -/
def isMiningDividendJson (j : Json) : Bool :=
  let p := strField j "payer" ""
  let ps := strField j "payerSector" ""
  p == "mining" || p == "miningOperations" || ps == "mining" || ps == "miningOperations" || boolField j "miningCompany" false

def divWht : Family :=
  { name := "1100 Withholding tax on dividends received by resident individuals (15 %, final)",
    covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let nAdults := g.household.adults.length
      let rawIncs := arrField g.raw "incomes"
      -- ITA Cap. 323 s. 81 (1) (domestic companies only; excludes foreign / payerResident = false) & Charging Schedule para 6 (1) (a)-(c) (Act 1/2009 s. 17 (e): 0 % mining operations; Act 17/2018 s. 17 (c): 20 % non-residents; 15 % residents, final)
      (g.incomes.zipIdx.filter (fun (x, i) => x.kind == .dividend && !recIsForeign g i x)).map fun (x, i) =>
        let rj := if hi : i < rawIncs.size then rawIncs[i] else Json.null
        let idx := if x.person < nAdults then x.person else 0
        if isMiningDividendJson rj then
          charge .pit "Withholding tax on dividends paid by mining operations (0 %, final)" x.amount id
            (fun _ => 0) (event := s!"income {i + 1} (dividend)")
            (statute := "Income Tax Act Cap. 323 s. 81 (1) & Charging Schedule para 6 (1) (c) (Act No. 1 of 2009 s. 17 (e), unchanged 2025 & 2026; corroborated by ZRA WHT leaflet 2023 p. 2): 0 % WHT on dividends paid by any person carrying on mining operations")
        else if adultIsResident g idx then
          charge .pit "Withholding tax on dividends received by resident individuals (15 %, final)" x.amount id
            (fun y => divR .down (1500 * pos y) 10000) (event := s!"income {i + 1} (dividend)")
            (statute := "Income Tax Act Cap. 323 s. 81 (1) (companies incorporated in the Republic) & Charging Schedule (15 % final for residents; foreign-payer dividends taxed under s. 14 (1) (b) progressive PIT; & ZRA WHT leaflet 2023)")
        else
          charge .pit "Withholding tax on dividends received by non-resident individuals (20 %, final)" x.amount id
            (fun y => divR .down (2000 * pos y) 10000) (event := s!"income {i + 1} (dividend)")
            (statute := "Income Tax Act Cap. 323 s. 81 (1) & Charging Schedule para 6 (1) (b) (i) (Act No. 17 of 2018 s. 17 (c), unchanged 2025 & 2026): 20 % final WHT on dividends payable to non-residents") }

def divWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((divWht.run [] divWhtT []).map (·.due)) == [150000]
#guard ((divWht.run [] { id := "dnr", household := { id := "dnr", adults := [{ age := 40 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool false)]])] }, incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) == [200000]
#guard ((divWht.run [] { id := "df", household := { id := "df" }, incomes := [{ kind := .dividend, amount := 1000000, foreign := true }] } []).map (·.due)) == []
#guard ((divWht.run [] { id := "dpr", household := { id := "dpr" }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "dividend"), ("amount", Lean.Json.num 1000000), ("payerResident", Lean.Json.bool false)]])], incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) == []
#guard ((divWht.run [] { id := "dprt", household := { id := "dprt" }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "dividend"), ("amount", Lean.Json.num 1000000), ("payerResident", Lean.Json.bool true)]])], incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) == [150000]
#guard ((divWht.run [] { id := "dmin_r", household := { id := "dmin_r" }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "dividend"), ("amount", Lean.Json.num 1000000), ("payer", Lean.Json.str "mining")]])], incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) == [0]
#guard ((divWht.run [] { id := "dmin_nr", household := { id := "dmin_nr", adults := [{ age := 40 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool false)]])] }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "dividend"), ("amount", Lean.Json.num 1000000), ("miningCompany", Lean.Json.bool true)]])], incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) == [0]

/-- Final 20 % WHT on Zambian-source royalties and services (management/consultancy fees, non-resident contractor
payments, public entertainment fees) received by non-resident individuals (`taxResident = false`), 2025 & 2026:
* ITA Cap. 323 s. 63 (1) proviso (iv) (sha256 `ee9fc06f...`): non-resident
  royalties from which s. 82A tax is deducted are excluded from progressive PIT assessment.
* ITA Cap. 323 s. 82A (1) (a), (b), (e) as substituted by Act No. 43 of 2021 s. 10 (
  sha256 `63634f44...`): management/consultancy fees, royalties, and non-resident public entertainment fees.
* Charging Schedule para 6 (1) (b) (ii) (Act No. 17 of 2018 s. 17 (c), sha256
  `cb11fb10...`: non-resident contractors 20 %) & para 7 items (iv)-(v) (Act No. 10 of 2012 p. 7, held
  sha256 `0b4beba7...`; corroborated verbatim by ZRA WHT Leaflet 2023
  royalties, management/consultancy & public entertainment fees to non-residents
  20 % final; unchanged 2025 & 2026 across Acts 24/2022, 22/2023, 22/2024, 10/2025, 17/2025).
* Resident individuals (`taxResident` omitted or `true`) are unaffected here (routed to progressive PIT in `Model.lean`).
* Foreign-source records (`foreign = true` or `payerResident = false`) are excluded under territorial s. 14 (1) (a). -/
def nonResIncomeWht : Family :=
  { name := "1100 Final withholding tax on Zambian-source royalties and services received by non-resident individuals (20 %)",
    covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let nAdults := g.household.adults.length
      (g.incomes.zipIdx).filterMap fun (x, i) =>
        if x.amount ≤ 0 || recIsForeign g i x then none else
        let idx := if x.person < nAdults then x.person else 0
        if adultIsResident g idx then none else
        match x.kind with
        | .royalty =>
          some (charge .pit "Withholding tax on royalties received by non-resident individuals (20 %, final)" x.amount id
            (fun y => divR .down (2000 * pos y) 10000) (event := s!"income {i + 1} (royalty)") (bearer := .withheld)
            (statute := "Income Tax Act Cap. 323 ss. 63 (1) proviso (iv), 82A (1) (b) (Act 43/2021 s. 10) & Charging Schedule para 7 (v) (Act 10/2012 p. 7; unchanged 2025 & 2026): 20 % final WHT on royalties to non-residents"))
        | .services =>
          some (charge .pit "Withholding tax on management, consultancy, contractor and public entertainment fees received by non-resident individuals (20 %, final)" x.amount id
            (fun y => divR .down (2000 * pos y) 10000) (event := s!"income {i + 1} (services)") (bearer := .withheld)
            (statute := "Income Tax Act Cap. 323 ss. 81A, 82A (1) (a), (e) (Act 43/2021 s. 10) & Charging Schedule para 6 (1) (b) (ii) (Act 17/2018 s. 17 (c)), para 7 (iv) (Act 10/2012 p. 7; unchanged 2025 & 2026): 20 % final WHT on services/management/contractor/public entertainment fees to non-residents"))
        | _ => none }

#guard ((nonResIncomeWht.run [] { id := "nr_roy", household := { id := "nr_roy", adults := [{ age := 40 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool false)]])] }, incomes := [{ kind := .royalty, amount := 100000 }] } []).map (·.due)) == [20000]
#guard ((nonResIncomeWht.run [] { id := "nr_svc", household := { id := "nr_svc", adults := [{ age := 40 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool false)]])] }, incomes := [{ kind := .services, amount := 100000 }] } []).map (·.due)) == [20000]
#guard ((nonResIncomeWht.run [] { id := "res_roy", household := { id := "res_roy", adults := [{ age := 40 }] }, incomes := [{ kind := .royalty, amount := 100000 }] } []).map (·.due)) == []
#guard ((nonResIncomeWht.run [] { id := "nr_froy", household := { id := "nr_froy", adults := [{ age := 40 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool false)]])] }, incomes := [{ kind := .royalty, amount := 100000, foreign := true }] } []).map (·.due)) == []
#guard ((nonResIncomeWht.run [] { id := "nr_prroy", household := { id := "nr_prroy", adults := [{ age := 40 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool false)]])] }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "royalty"), ("amount", Lean.Json.num 100000), ("payerResident", Lean.Json.bool false)]])], incomes := [{ kind := .royalty, amount := 100000 }] } []).map (·.due)) == []
#guard ((nonResIncomeWht.run [] { id := "nr_mix", household := { id := "nr_mix", adults := [{ age := 40 }, { age := 38 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool true)], Lean.Json.mkObj [("age", Lean.Json.num 38), ("taxResident", Lean.Json.bool false)]])] }, incomes := [{ kind := .royalty, amount := 100000, person := 0 }, { kind := .services, amount := 50000, person := 1 }] } []).map (·.due)) == [10000]

/-- 2025 WHT (15 %) on player winnings from lotteries (gross winnings) and betting/gaming/online (winnings less stakes),
excluding brick-and-mortar casinos (ITA Cap. 323 s. 82A (1) (g), (1C), (12) & Charging Schedule para 7 (viii), Act 22/2024 s. 15 (c)).
Absent by default (`gambling` absent => `[]`). Replaced by `[]` on 2026 key (abolished by Act 17/2025 s. 12). -/
def gamblingWhtCharges25 (g : CanonGlobal) : List Charge :=
  match propVal g.raw "gambling" with
  | some (.arr rs) =>
    (rs.toList.zipIdx).filterMap fun (r, i) =>
      let role := strField r "role" "player"
      let kind := strField r "kind" ""
      if role != "player" || kind == "casino" || kind == "" then none
      else if !["lottery", "betting", "gamingMachine", "online", "bingo", "raffle"].contains kind then none
      else
        let win := intField r "winnings" 0
        let stk := intField r "stakes" 0
        let base := if kind == "lottery" then pos win else pos (win - stk)
        let due := divR .down (1500 * base) 10000
        if due ≤ 0 then none else
        some (flatCharge .pit "Withholding tax on gaming, lottery and betting winnings (15 %, 2025)" due
          (base := base) (event := s!"gambling {i + 1}") (bearer := .withheld)
          (statute := "Income Tax Act Cap. 323 s. 82A (1) (g), (1C), (12) (Act 43/2021 s. 10) & Charging Schedule para 7 (viii) (Act 22/2024 s. 15 (c)): 15 % in 2025 (brick-and-mortar casinos excluded; abolished 1 Jan 2026 by Act 17/2025 s. 12)"))
  | _ => []

def gamblingWht25 : Family :=
  { name := "1100 Withholding tax on winnings from gaming, lotteries and betting (15 %, 2025)",
    covers := [.pit],
    run := fun _ g _ => gamblingWhtCharges25 g }

def gamT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

#guard ((gamblingWht25.run [] (gamT "{\"id\":\"g1\",\"household\":{\"id\":\"g1\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"lottery\",\"winnings\":100000,\"stakes\":5000}]}") []).map (·.due)) == [15000]
#guard ((gamblingWht25.run [] (gamT "{\"id\":\"g2\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"betting\",\"winnings\":100000,\"stakes\":20000}]}") []).map (·.due)) == [12000]
#guard ((gamblingWht25.run [] (gamT "{\"id\":\"g3\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"casino\",\"winnings\":100000,\"stakes\":10000}]}") []).map (·.due)) == []
#guard ((gamblingWht25.run [] divWhtT []).map (·.due)) == []

/-- Betting services excise duty (10 % on amount wagered/staked, OECD 5121 `excise`):
* Customs and Excise (Amendment) Act No. 11 of 2025 ss. 2, 7, 8 (assent 8 Aug 2025, published & in operation 19 Aug 2025;
):
  - s. 2 (s. 139A): `"betting" means wagering or staking any money or valuable thing ... and includes online casino live games,
    online casino machine games, casino games brick and mortar, online lottery, lottery brick and mortar, online betting,
    betting brick and mortar and gaming machines`;
  - s. 7 (Seventh Schedule para 3 (1)): `"The value of a bet for the purposes of section 76B shall be— (a) exclusive of excise
    duty; and (b) the amount wagered or staked."`;
  - s. 8 (Eighth Schedule heading 2): `"2 | Betting services | 0000.20.00 | Count | 10%"`.
* Unchanged in 2026: confirmed verbatim on p. 542 of ZRA 2026 Customs Tariff Book (PDF sha256 `4e625caf...`); not amended by Act No. 18 of 2025.
* 2025 date window: 0 % before 19 Aug 2025; 10 % from 19 Aug 2025; undated 2025 line split pro-rata `135/365` (same window convention as Act 11/2025 excises).
* 2026: 10 % full year. Zero-key clean when `gambling` is absent. -/
def bettingExciseCharges (is2026 : Bool) (g : CanonGlobal) : List Charge :=
  match propVal g.raw "gambling" with
  | some (.arr rs) =>
    let topDt := strField g.raw "date" ""
    (rs.toList.zipIdx).filterMap fun (r, i) =>
      let role := strField r "role" "player"
      let kind := strField r "kind" ""
      let stk := pos (intField r "stakes" 0)
      if role != "player" || stk ≤ 0 || !["lottery", "betting", "gamingMachine", "online", "bingo", "raffle", "casino"].contains kind then none
      else if is2026 then
        let due := divR .down (1000 * stk) 10000
        if due ≤ 0 then none else
        some (flatCharge .excise "Betting services excise duty (10 % on stakes)" due
          (base := stk) (event := s!"gambling {i + 1}") (bearer := .consumer)
          (statute := "Customs and Excise Act Cap. 322 s. 76B, Seventh Schedule para 3 & Eighth Schedule heading 2 (Act No. 11 of 2025 ss. 2, 7, 8; confirmed in ZRA 2026 Customs Tariff Book p. 542): 10 % on amount wagered/staked"))
      else
        let dt := let rd := strField r "date" ""; if rd != "" then rd else topDt
        if dt != "" && dt < "2025-08-19" then none
        else if dt != "" then
          let due := divR .down (1000 * stk) 10000
          if due ≤ 0 then none else
          some (flatCharge .excise "Betting services excise duty (10 % on stakes, from 19 Aug 2025)" due
            (base := stk) (event := s!"gambling {i + 1}") (bearer := .consumer)
            (statute := "Customs and Excise Act Cap. 322 s. 76B, Seventh Schedule para 3 & Eighth Schedule heading 2 (Act No. 11 of 2025 ss. 2, 7, 8, from 19 Aug 2025): 10 % on amount wagered/staked"))
        else
          let due := divR .down (135 * 1000 * stk) (365 * 10000)
          if due ≤ 0 then none else
          some (flatCharge .excise "Betting services excise duty (2025 pro-rata 135/365 at 10 % on stakes)" due
            (base := stk) (event := s!"gambling {i + 1}") (bearer := .consumer)
            (statute := "Customs and Excise Act Cap. 322 s. 76B, Seventh Schedule para 3 & Eighth Schedule heading 2 (Act No. 11 of 2025, from 19 Aug 2025): 10 % on stakes (undated 2025 pro-rata 135/365)"))
  | _ => []

def bettingExcise25 : Family :=
  { name := "5121 Betting services excise duty (10 % on stakes, from 19 Aug 2025)",
    covers := [.excise],
    run := fun _ g _ => bettingExciseCharges false g }

def bettingExcise26 : Family :=
  { name := bettingExcise25.name,
    covers := [.excise],
    run := fun _ g _ => bettingExciseCharges true g }

#guard ((bettingExcise25.run [] (gamT "{\"id\":\"b1\",\"date\":\"2025-08-18\",\"household\":{\"id\":\"b1\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"betting\",\"winnings\":100000,\"stakes\":20000}]}") []).map (·.due)) == []
#guard ((bettingExcise25.run [] (gamT "{\"id\":\"b2\",\"date\":\"2025-08-19\",\"household\":{\"id\":\"b2\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"betting\",\"winnings\":100000,\"stakes\":20000}]}") []).map (·.due)) == [2000]
#guard ((bettingExcise25.run [] (gamT "{\"id\":\"b3\",\"household\":{\"id\":\"b3\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"betting\",\"winnings\":100000,\"stakes\":36500}]}") []).map (·.due)) == [1350]
#guard ((bettingExcise26.run [] (gamT "{\"id\":\"b4\",\"household\":{\"id\":\"b4\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"casino\",\"winnings\":100000,\"stakes\":20000}]}") []).map (·.due)) == [2000]
#guard ((bettingExcise26.run [] divWhtT []).map (·.due)) == []

/-- Gambling and betting operator tax (OECD 5126 `goodsOther`, kernel 2.16.0 `gambling` record `role = "operator"`):
* 2025 (`is2026 = false`): Income Tax (Amendment) Act No. 22 of 2024 s. 14 (c) (assent 20 Dec 2024, in operation 1 Jan 2025;
  sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, p. 367,
  substituting Ninth Schedule Part III):
  - Item 1: `"Online Casino Live Games: 20 percent of gross takings"` (`kind = "casino", class = "onlineLive"` or `kind = "online", class = "casinoLive"`);
  - Item 2: `"Online Casino Machine Games: 35 percent of gross takings"` (`kind = "casino", class = "onlineMachine"` or `kind = "online", class = "casinoMachine"`);
  - Item 4: `"Online Lottery Winnings: 35 percent of net proceeds"` (`kind = "lottery", class = "online"` or `kind = "online", class = "lottery"`);
  - Item 5: `"Lottery Winnings (Brick and Mortar): 15 percent of net proceeds"` (`kind = "lottery"`, brick-and-mortar; Note 1: `"gross proceeds less sums paid out for the prizes"`);
  - Item 6: `"Online Betting: 25 percent of gross takings"` (`kind = "betting", class = "online"` or `kind = "online", class = "betting"`);
  - Item 7: `"Betting: 15 percent of gross takings"` (`kind = "betting"`, brick-and-mortar; Note 2: `"total amount staked by players less the winnings payable and redemptions"`).
* 2026 (`is2026 = true`): Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 16 (c) (assent 23 Dec 2025, in operation 1 Jan 2026;
  sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, p. 274,
  substituting Ninth Schedule Part III): keeps brick-and-mortar Lottery (Item 2, 15 % of net proceeds) and Betting (Item 3, 15 %
  of gross takings); removes Online Casino Live/Machine Games, Online Lottery Winnings, and Online Betting from Ninth Schedule Part III (0 %).
* Brick-and-mortar casino (K5,000/table/month) and gaming machines (K500/machine/month) require table/machine counts absent from
  the canonical `gambling` record (not charged, noted in `unsupported` when present). Zero-key clean when `gambling` is absent. -/
def gamblingOpSpec (is2026 : Bool) (kind cls : String) : Option (Int × String × String) :=
  -- ITA Cap. 323 Ninth Schedule Part III (Act No. 22 of 2024 s. 14 (c) [2025] & Act No. 17 of 2025 s. 16 (c) [2026])
  let isOnlineBet := (kind == "betting" && cls == "online") || (kind == "online" && cls == "betting")
  let isOnlineLot := (kind == "lottery" && cls == "online") || (kind == "online" && cls == "lottery")
  let isOnlineCasLive := (kind == "casino" && cls == "onlineLive") || (kind == "online" && cls == "casinoLive")
  let isOnlineCasMach := (kind == "casino" && cls == "onlineMachine") || (kind == "online" && cls == "casinoMachine")
  if isOnlineBet then
    if is2026 then none
    else some (2500, "Online betting operator tax (25 % of gross takings, 2025)",
      "Income Tax Act Cap. 323 Ninth Schedule Part III item 6 (Act No. 22 of 2024 s. 14 (c), in operation 1 Jan 2025): Online Betting 25 % of gross takings (removed for 2026 by Act No. 17 of 2025 s. 16 (c))")
  else if isOnlineLot then
    if is2026 then none
    else some (3500, "Online lottery operator tax (35 % of net proceeds, 2025)",
      "Income Tax Act Cap. 323 Ninth Schedule Part III item 4 (Act No. 22 of 2024 s. 14 (c), in operation 1 Jan 2025): Online Lottery Winnings 35 % of net proceeds (removed for 2026 by Act No. 17 of 2025 s. 16 (c))")
  else if isOnlineCasLive then
    if is2026 then none
    else some (2000, "Online casino live games operator tax (20 % of gross takings, 2025)",
      "Income Tax Act Cap. 323 Ninth Schedule Part III item 1 (Act No. 22 of 2024 s. 14 (c), in operation 1 Jan 2025): Online Casino Live Games 20 % of gross takings (removed for 2026 by Act No. 17 of 2025 s. 16 (c))")
  else if isOnlineCasMach then
    if is2026 then none
    else some (3500, "Online casino machine games operator tax (35 % of gross takings, 2025)",
      "Income Tax Act Cap. 323 Ninth Schedule Part III item 2 (Act No. 22 of 2024 s. 14 (c), in operation 1 Jan 2025): Online Casino Machine Games 35 % of gross takings (removed for 2026 by Act No. 17 of 2025 s. 16 (c))")
  else if kind == "lottery" && cls != "online" then
    some (1500, "Lottery operator tax (15 % of net proceeds)",
      "Income Tax Act Cap. 323 Ninth Schedule Part III (Act No. 22 of 2024 s. 14 (c) item 5 & Act No. 17 of 2025 s. 16 (c) item 2): Lottery Winnings (Brick and Mortar) 15 % of net proceeds (2025 & 2026)")
  else if kind == "betting" && cls != "online" then
    some (1500, "Betting operator tax (15 % of gross takings)",
      "Income Tax Act Cap. 323 Ninth Schedule Part III (Act No. 22 of 2024 s. 14 (c) item 7 & Act No. 17 of 2025 s. 16 (c) item 3): Betting (Brick and Mortar) 15 % of gross takings (2025 & 2026)")
  else none

def gamblingOperatorCharges (is2026 : Bool) (g : CanonGlobal) : List Charge :=
  match propVal g.raw "gambling" with
  | some (.arr rs) =>
    (rs.toList.zipIdx).filterMap fun (r, i) =>
      let role := strField r "role" "player"
      let kind := strField r "kind" ""
      let cls := strField r "class" ""
      if role != "operator" then none
      else match gamblingOpSpec is2026 kind cls with
        | none => none
        | some (rateBp, lbl, st) =>
          let stk := pos (intField r "stakes" 0)
          let win := pos (intField r "winnings" 0)
          let base := pos (stk - win)
          let due := divR .down (rateBp * base) 10000
          if due ≤ 0 then none else
          some (flatCharge .goodsOther lbl due
            (base := base) (event := s!"gambling {i + 1}") (bearer := .entity) (statute := st))
  | _ => []

def gamblingOperator : Family :=
  { name := "5126 Gambling and betting operator tax (Ninth Schedule Part III, 15 %)",
    covers := [.goodsOther],
    run := fun _ g _ => gamblingOperatorCharges false g }

def gamblingOperator26 : Family :=
  { name := gamblingOperator.name,
    covers := [.goodsOther],
    run := fun _ g _ => gamblingOperatorCharges true g }

-- Brick-and-mortar 2025 & 2026 (15 %)
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op1\",\"household\":{\"id\":\"op1\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"betting\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == [9000]
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op2\",\"household\":{\"id\":\"op2\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"lottery\",\"stakes\":200000,\"winnings\":100000}]}") []).map (·.due)) == [15000]
#guard ((gamblingOperator26.run [] (gamT "{\"id\":\"op1_26\",\"household\":{\"id\":\"op1_26\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"betting\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == [9000]
#guard ((gamblingOperator26.run [] (gamT "{\"id\":\"op2_26\",\"household\":{\"id\":\"op2_26\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"lottery\",\"stakes\":200000,\"winnings\":100000}]}") []).map (·.due)) == [15000]
-- Online 2025 (Act 22/2024 s. 14 (c): 25 % betting, 35 % lottery, 20 % casino live, 35 % casino machine) vs 2026 (Act 17/2025 s. 16 (c): removed -> 0)
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op_ob25\",\"household\":{\"id\":\"op_ob25\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"betting\",\"class\":\"online\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == [15000]
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op_ob25b\",\"household\":{\"id\":\"op_ob25b\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"online\",\"class\":\"betting\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == [15000]
#guard ((gamblingOperator26.run [] (gamT "{\"id\":\"op_ob26\",\"household\":{\"id\":\"op_ob26\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"betting\",\"class\":\"online\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == []
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op_ol25\",\"household\":{\"id\":\"op_ol25\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"lottery\",\"class\":\"online\",\"stakes\":200000,\"winnings\":100000}]}") []).map (·.due)) == [35000]
#guard ((gamblingOperator26.run [] (gamT "{\"id\":\"op_ol26\",\"household\":{\"id\":\"op_ol26\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"lottery\",\"class\":\"online\",\"stakes\":200000,\"winnings\":100000}]}") []).map (·.due)) == []
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op_ocl25\",\"household\":{\"id\":\"op_ocl25\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"casino\",\"class\":\"onlineLive\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == [12000]
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op_ocm25\",\"household\":{\"id\":\"op_ocm25\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"online\",\"class\":\"casinoMachine\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == [21000]
#guard ((gamblingOperator26.run [] (gamT "{\"id\":\"op_ocl26\",\"household\":{\"id\":\"op_ocl26\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"casino\",\"class\":\"onlineLive\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == []
-- Player role & absent gambling remain zero
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op3\",\"household\":{\"id\":\"op3\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"player\",\"kind\":\"betting\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == []
#guard ((gamblingOperator.run [] divWhtT []).map (·.due)) == []

def capitalNotes (g : CanonGlobal) : List String :=
  match propVal g.raw "gambling" with
  | some (.arr rs) =>
    (rs.toList.zipIdx).filterMap fun (r, i) =>
      let role := strField r "role" "player"
      let kind := strField r "kind" ""
      let cls := strField r "class" ""
      if role != "operator" then none
      else if kind == "casino" && cls != "onlineLive" && cls != "onlineMachine" then
        some s!"5126 Gambling operator tax (ITA Ninth Schedule Part III): gambling {i + 1} brick-and-mortar casino (K5,000/table/month) requires table count: not charged"
      else if kind == "gamingMachine" then
        some s!"5126 Gambling operator tax (ITA Ninth Schedule Part III): gambling {i + 1} gaming machines (K500/machine/month) requires machine count: not charged"
      else if kind == "online" && !["betting", "lottery", "casinoLive", "casinoMachine"].contains cls then
        some s!"5126 Gambling operator tax (ITA Ninth Schedule Part III): gambling {i + 1} kind 'online' requires class ('betting', 'lottery', 'casinoLive', or 'casinoMachine'): not charged"
      else none
  | _ => []

end ZmGlobal
