#!/usr/bin/env python3
"""Writes the MF3 patch files (work/patch_*.json): neutral concept values book nothing."""
import json, os
W = os.path.expanduser("global/loopholes/cover/MF3/work")
cxe = [[
    '      && (decide (t.2.2.1 ≤ 0) || decide (t.2.2.1 ≤ num co "participationHeldDays"))',
    '      && (decide (t.2.2.1 ≤ 0) || !has co "participationHeldDays" || decide (t.2.2.1 ≤ num co "participationHeldDays"))',
    1, "optional"
], [
    '    | some r => if has co "shareholderLoans" && r.chargeBp != 0 then',
    '    | some r => if has co "shareholderLoans" && num co "shareholderLoans" != 0 && r.chargeBp != 0 then',
    1, "optional"
]]
ch = cxe + [[
    'div := some { tiers := [(1000, 1000000, 0, 10000)], statute := "DBG art. 69-70 (Beteiligungsabzug: at least 10 % or a value of at least CHF 1 million; tax reduced in proportion to the net participation income)" }',
    'div := some { tiers := [(1000, 1000000, 0, 9500)], statute := "DBG art. 69-70 (Beteiligungsabzug: at least 10 % or a value of at least CHF 1 million; tax reduced in proportion to the net participation income, i.e. the dividends less 5 % administration costs, art. 70 (1))" }',
    2
]]
cxx = [[
    '      | some fw =>\n        let days := (optInt a ["daysOutsideCountry"]).getD 0',
    '      | some fw => if fw == 0 then none else\n        let days := (optInt a ["daysOutsideCountry"]).getD 0'
]]
cxh = [[
    '  let chr := isum (rs.map (·.2))\n  let g1 := { g with disposals := ys.map parseDisposal, raw := g.raw.setObjVal! "disposals" (Json.arr ys.toArray) }',
    '  let chr := isum (rs.map (·.2))\n'
    '  -- no rule changed a disposal (its keys at their neutral values): nothing to re-run\n'
    '  if chr == 0 && ys == xs then st else\n'
    '  -- a disposal no rule changed keeps the record the model parsed; a changed one is parsed from its new JSON\n'
    '  let ds1 := if g.disposals.length == xs.length then\n'
    '      (xs.zip (rs.zip g.disposals)).filterMap (fun (x, r, o) => r.1.map (fun y => if y == x then o else parseDisposal y))\n'
    '    else ys.map parseDisposal\n'
    '  let g1 := { g with disposals := ds1, raw := g.raw.setObjVal! "disposals" (Json.arr ys.toArray) }'
]]
au = [[
    '(if has c "rdExpenditure" then [flatCharge .cit "Research and development tax offset (net of the deduction it replaces)"',
    '(if has c "rdExpenditure" && intField c "rdExpenditure" 0 != 0 then [flatCharge .cit "Research and development tax offset (net of the deduction it replaces)"'
]]
for n, p in (("cxe", cxe), ("ch", ch), ("cxx", cxx), ("cxh", cxh), ("au", au)):
    json.dump(p, open(f"{W}/patch_{n}.json", "w"), ensure_ascii=False, indent=1)
print("ok")
