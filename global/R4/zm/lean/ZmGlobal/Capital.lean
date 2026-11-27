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

def divWht : Family :=
  { name := "1100 Withholding tax on dividends received by resident individuals (15 %, final)",
    covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      -- ITA Cap. 323 s. 81 (1) (domestic companies only; excludes foreign / payerResident = false) & Charging Schedule 15 % final
      (g.incomes.zipIdx.filter (fun (x, i) => x.kind == .dividend && !recIsForeign g i x)).map fun (x, i) =>
        charge .pit "Withholding tax on dividends received by resident individuals (15 %, final)" x.amount id
          (fun y => divR .down (1500 * pos y) 10000) (event := s!"income {i + 1} (dividend)")
          (statute := "Income Tax Act Cap. 323 s. 81 (1) (companies incorporated in the Republic) & Charging Schedule (15 % final for residents; foreign-payer dividends taxed under s. 14 (1) (b) progressive PIT; & ZRA WHT leaflet 2023)") }

def divWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((divWht.run [] divWhtT []).map (·.due)) == [150000]
#guard ((divWht.run [] { id := "df", household := { id := "df" }, incomes := [{ kind := .dividend, amount := 1000000, foreign := true }] } []).map (·.due)) == []
#guard ((divWht.run [] { id := "dpr", household := { id := "dpr" }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "dividend"), ("amount", Lean.Json.num 1000000), ("payerResident", Lean.Json.bool false)]])], incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) == []
#guard ((divWht.run [] { id := "dprt", household := { id := "dprt" }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "dividend"), ("amount", Lean.Json.num 1000000), ("payerResident", Lean.Json.bool true)]])], incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) == [150000]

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

/-- Gambling and betting operator tax (15 % of gross takings / net proceeds, OECD 5126 `goodsOther`, `gambling` record `role = "operator"`):
* 2025: Income Tax (Amendment) Act No. 22 of 2024 s. 14 (c) (in operation 1 Jan 2025;
  lines 273-290, substituting Ninth Schedule Part III):
  - Item 5: `"Lottery Winnings (Brick and Mortar): 15 percent of net proceeds"` (Note 1: `"gross proceeds less sums paid out for the prizes"`);
  - Item 7: `"Betting: 15 percent of gross takings"` (Note 2: `"total amount staked by players less the winnings payable and redemptions"`).
* 2026: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 16 (c) (in operation 1 Jan 2026;
  lines 233-248): keeps brick-and-mortar Lottery (15 % of net proceeds) and Betting (15 % of gross takings) unchanged; removes
  online casino/lottery/betting from Ninth Schedule Part III.
* Brick-and-mortar casino (K5,000/table/month), gaming machines (K500/machine/month), and 2025 heterogeneous online sub-rates
  (20 %/25 %/35 %) are not modelled. Zero-key clean when `gambling` is absent. -/
def gamblingOperatorCharges (g : CanonGlobal) : List Charge :=
  match propVal g.raw "gambling" with
  | some (.arr rs) =>
    (rs.toList.zipIdx).filterMap fun (r, i) =>
      let role := strField r "role" "player"
      let kind := strField r "kind" ""
      if role != "operator" || !["betting", "lottery"].contains kind then none
      else
        let stk := pos (intField r "stakes" 0)
        let win := pos (intField r "winnings" 0)
        let base := pos (stk - win)
        let due := divR .down (1500 * base) 10000
        if due ≤ 0 then none else
        let lbl := if kind == "lottery"
          then "Lottery operator tax (15 % of net proceeds)"
          else "Betting operator tax (15 % of gross takings)"
        some (flatCharge .goodsOther lbl due
          (base := base) (event := s!"gambling {i + 1}") (bearer := .entity)
          (statute := "Income Tax Act Cap. 323 Ninth Schedule Part III (Act No. 22 of 2024 s. 14 (c) & Act No. 17 of 2025 s. 16 (c)): 15 % of gross takings (betting) / net proceeds (lottery) for brick-and-mortar operators (2025 & 2026)"))
  | _ => []

def gamblingOperator : Family :=
  { name := "5126 Gambling and betting operator tax (Ninth Schedule Part III, 15 %)",
    covers := [.goodsOther],
    run := fun _ g _ => gamblingOperatorCharges g }

#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op1\",\"household\":{\"id\":\"op1\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"betting\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == [9000]
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op2\",\"household\":{\"id\":\"op2\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"lottery\",\"stakes\":200000,\"winnings\":100000}]}") []).map (·.due)) == [15000]
#guard ((gamblingOperator.run [] (gamT "{\"id\":\"op3\",\"household\":{\"id\":\"op3\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"player\",\"kind\":\"betting\",\"stakes\":100000,\"winnings\":40000}]}") []).map (·.due)) == []
#guard ((gamblingOperator.run [] divWhtT []).map (·.due)) == []

def capitalNotes (_ : CanonGlobal) : List String :=
  []

end ZmGlobal
