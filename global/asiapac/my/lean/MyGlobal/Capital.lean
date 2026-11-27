import MyGlobal.Pit

/-!
# Malaysia YA 2025 / YA 2026: dividend tax, LLP profit distribution tax (YA 2026), RPGT, stamp duty on share contracts (1100, 4400)
* **Dividend tax (YA 2025 & YA 2026)**: Income Tax Act 1967 [Act 53] s. 6(1)(r) and Schedule 1 Part XXII
  (official AGC text as at 2026-01-01, `https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3345910_BI/Act%2053%20%28Online%202026%29.pdf`,
  SHA-256 `a5686ae61b81ce55ef36054149b98ccd1b04f73b937f5e44db8926484795416a`):
  "income tax shall be charged upon the income of an individual which consists of dividend paid, credited or distributed...
  deemed by virtue of section 14 to be derived from Malaysia, in excess of one hundred thousand ringgit at the rate of 2 per cent
  on every ringgit of the chargeable income in respect of such dividend" (`divTax`).
  Conditions: modelled — individual entity, Malaysian-sourced dividend (`!foreign`), RM 100,000 threshold, 2 % rate;
  not modelled — Sch. 1 Part XXII para. 2 prescribed apportionment `(A / B) * C` with other income/reliefs.
* **LLP profit distribution tax (YA 2026 only)**: ITA 1967 [Act 53] s. 6(1)(s) and Schedule 1 Part XXIII (inserted by Finance Act 2025
  [Act 874]; same official AGC text as at 2026-01-01, corroborated by MOF Budget 2026 Tax Measures Appendix 11, SHA-256
  `930ace0fa999eff2948ff9a6d7c7230772ae74f3eb20e981f914c91c77efa406`; exempt in YA 2025 under Sch. 6 para. 12C):
  "income tax shall be charged upon the income of an individual, who is a partner of a limited liability partnership, which consists of
  profits derived from Malaysia paid, credited or distributed, whether in cash or in kind, to the individual by the limited liability
  partnership, in excess of one hundred thousand ringgit at the rate of two per cent on every ringgit of the chargeable income in
  respect of such profits" (`llpDistTax26`).
  Conditions: modelled — YA 2026+, individual entity, Malaysian-sourced LLP profit distribution (`!foreign`, raw `kind == "llpDistribution"`
  or `source == "llpDistribution"`), RM 100,000 threshold, 2 % rate; not modelled — Sch. 1 Part XXIII para. 2 prescribed apportionment `(A / B) * C`.
* **RPGT**: Real Property Gains Tax Act 1976 Sch. 5 Part I (citizens): disposal within 3 years 30 %, in the 4th year 20 %,
  5th 15 %, from the 6th 0 % (`rpgtRate`). (Act 169 text not yet held.)
* **Share contract notes (2025 & 2026)**: Stamp Act 1949 [Act 378] First Schedule item 31 (official AGC reprint
  `https://lom.agc.gov.my/ilims/upload/portal/akta/LOM/EN/Act%20378.pdf`, SHA-256
  `08e30d53372c7c0206e009876d0e25f391660499451f89158a289a1531e66a4c`): "For every RM1,000 or fractional part of RM1,000 of the
  value of any shares, stock or marketable securities — RM1.00" (statutory RM 1.50 remitted to RM 1.00 per RM 1,000 or fractional
  part of RM 1,000, capped at RM 1,000 per contract note for notes executed 13 July 2023 to 12 July 2028 under P.U.(A) 208/2023;
  operative remission order text not held). Conditions: modelled — listed shares disposal proceeds, RM 1,000 block ceiling,
  RM 1,000 per-contract cap; not modelled — ETF exemption (P.U.(A) 374/2020 extended 2026-2028) and buy-side structured warrants
  exemption (2026-2028, MOF Budget 2026 Tax Measures App. 18-19). Bank interest of individuals exempt (Sch. 6 para. 35).
-/

namespace MyGlobal.Capital
open TaxKernel TaxKernel.Global

def divTax (d : Int) : Int := divR .down (200 * pos (d - 100000)) BP
def rpgtRate (m : Nat) : Int := if m ≤ 36 then 3000 else if m ≤ 48 then 2000 else if m ≤ 60 then 1500 else 0

/-- Malaysian-sourced LLP profit distributions received by an individual partner
(ITA 1967 s. 6(1)(s), Sch. 1 Part XXIII, effective YA 2026). -/
def llpDistIncome (g : CanonGlobal) : Int :=
  let rawIncs := (arrField g.raw "incomes").toList
  isum ((g.incomes.zipIdx.filter fun (inc, i) =>
    let r := rawIncs.getD i Lean.Json.null
    !inc.foreign && !boolField r "foreign" &&
    (strField r "kind" == "llpDistribution" || strField r "source" == "llpDistribution")).map (fun (inc, _) => pos inc.amount))

def capF : Family :=
  { name := "1100 dividend tax and RPGT", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (let d := isum ((g.incomes.filter fun i => i.kind == .dividend && !i.foreign).map (·.amount))
       if d ≤ 100000 then [] else [charge .pit "Dividend tax (2 % above RM 100,000)" d id divTax (statute := "ITA 1967 s. 6(1)(r), Sch. 1 Part XXII: 2 % on MY-sourced individual dividends above RM 100,000 (AGC text as at 2026-01-01)")])
      ++ ((g.disposals.zipIdx.filter fun (d, _) => d.kind.isRealEstate).map fun (d, i) =>
        charge .pit "Real property gains tax" d.gain pos (fun b => divR .down (rpgtRate d.heldMonths * b) BP) (event := s!"disposal {i + 1}") (statute := "RPGT Act 1976 Sch. 5 Part I")) }

/-- YA 2026 family: retains Part XXII dividend tax and RPGT, and adds ITA 1967 s. 6(1)(s) / Sch. 1 Part XXIII
2 % tax on individual Malaysian-sourced LLP profit distributions exceeding RM 100,000 (Finance Act 2025, Act 874). -/
def capF26 : Family :=
  { capF with
    run := fun args g ts =>
      capF.run args g ts ++
      (if g.entity == .company then [] else
        let d := llpDistIncome g
        if d ≤ 100000 then [] else
          [charge .pit "LLP profit distribution tax (2 % above RM 100,000)" d id divTax
            (statute := "ITA 1967 s. 6(1)(s), Sch. 1 Part XXIII (Finance Act 2025, Act 874): 2 % on MY-sourced LLP profit distributions to an individual partner above RM 100,000 from YA 2026 (AGC text as at 2026-01-01)")]) }
/-- Stamp Act 1949 [Act 378] First Schedule item 31 (remitted under P.U.(A) 208/2023):
RM 1.00 for every RM 1,000 or fractional part of RM 1,000 of the value, capped at RM 1,000 per contract note. -/
def contractNoteDuty (value : Int) : Int :=
  if value ≤ 0 then 0 else min (ceilDiv value 1000) 1000

def sttF : Family :=
  { name := "4400 stamp duty on share contract notes", covers := [.transactions],
    run := fun _ g _ => (g.disposals.zipIdx.filter fun (d, _) => d.kind == .listedShares).map fun (d, i) =>
      charge .transactions "Stamp duty on contract notes (RM 1 per RM 1,000 or part, max RM 1,000)" d.proceeds pos contractNoteDuty
        (event := s!"disposal {i + 1}")
        (statute := "Stamp Act 1949 [Act 378] First Schedule item 31 (remitted under P.U.(A) 208/2023): RM 1.00 per RM 1,000 or fractional part of RM 1,000, max RM 1,000") }

def families : List Family := [capF, sttF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard divTax 150000 == 1000
#guard rpgtRate 40 == 2000
-- Stamp Act 1949 [Act 378] First Schedule item 31: RM 1 per RM 1,000 or fractional part of RM 1,000, capped at RM 1,000
#guard contractNoteDuty 0 == 0
#guard contractNoteDuty 1 == 1
#guard contractNoteDuty 1000 == 1
#guard contractNoteDuty 1001 == 2
#guard contractNoteDuty 1500 == 2
#guard contractNoteDuty 1000000 == 1000
#guard contractNoteDuty 2000000 == 1000
#guard (sttF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 1500, cost := 1000 }] } []).map (·.due) == [2]
#guard (sttF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 2000000, cost := 1 }] } []).map (·.due) == [1000]
-- ITA 1967 s. 6(1)(s), Sch. 1 Part XXIII (YA 2026): 2 % on MY-sourced LLP profit distributions above RM 100,000 (exempt in YA 2025 under Sch. 6 para. 12C)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"household\":{\"adults\":[{\"age\":35,\"wages\":0}]},\"incomes\":[{\"kind\":\"llpDistribution\",\"amount\":250000}]}" with | .ok j => (match parseGlobal j with | .ok g => (capF.run [] g []).isEmpty | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"adults\":[{\"age\":35,\"wages\":0}]},\"incomes\":[{\"kind\":\"llpDistribution\",\"amount\":250000}]}" with | .ok j => (match parseGlobal j with | .ok g => (capF26.run [] g []).map (·.due) == [3000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"adults\":[{\"age\":35,\"wages\":0}]},\"incomes\":[{\"kind\":\"other\",\"source\":\"llpDistribution\",\"amount\":250000}]}" with | .ok j => (match parseGlobal j with | .ok g => (capF26.run [] g []).map (·.due) == [3000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"adults\":[{\"age\":35,\"wages\":0}]},\"incomes\":[{\"kind\":\"llpDistribution\",\"amount\":100000}]}" with | .ok j => (match parseGlobal j with | .ok g => (capF26.run [] g []).isEmpty | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"adults\":[{\"age\":35,\"wages\":0}]},\"incomes\":[{\"kind\":\"llpDistribution\",\"amount\":250000,\"foreign\":true}]}" with | .ok j => (match parseGlobal j with | .ok g => (capF26.run [] g []).isEmpty | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":0},\"incomes\":[{\"kind\":\"llpDistribution\",\"amount\":250000}]}" with | .ok j => (match parseGlobal j with | .ok g => (capF26.run [] g []).isEmpty | .error _ => false) | .error _ => false)

end MyGlobal.Capital
