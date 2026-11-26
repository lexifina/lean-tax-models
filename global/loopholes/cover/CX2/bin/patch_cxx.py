#!/usr/bin/env python3
"""CX2: CXX template: a newcomer regime may relieve only some 1.x income tax lines (`taxes`); IE SARP: income tax only."""
import os, sys
X = os.path.expanduser("global/loopholes/cover/CXX")


def rep(src, old, new, path):
    if src.count(old) != 1:
        sys.exit(f"{path}: pattern found {src.count(old)} times: {old[:80]!r}")
    return src.replace(old, new)


p = f"{X}/bin/CxxTemplate.lean"
s = open(p, encoding="utf-8").read()
if "pitOf" not in s:
    s = rep(s, '''  kind : Kind := .exempt
  flatBp : Int := 0
  /-- the amount relieved, from the wages and whether a child under 18 lives in the household -/
  part : Int → Bool → Int
  deriving Inhabited''', '''  kind : Kind := .exempt
  flatBp : Int := 0
  /-- the 1.x income tax lines the regime relieves, named as in the 1.x output (`incomeTax`, a surtax key); empty: all
  of them -/
  taxes : List String := []
  /-- the amount relieved, from the wages and whether a child under 18 lives in the household -/
  part : Int → Bool → Int
  deriving Inhabited''', p)
    s = rep(s, '''def isNational (cc : String) (a : Json) : Bool :=''', '''/-- the 1.x income tax, or only its lines named in `only` -/
def pitOf (only : List String) (j : Json) : Int :=
  if only.isEmpty then jsonIncomeTax j
  else isum (((legacyCharges j).filter (fun c => c.oecd == .pit && only.contains c.tax)).map (·.due))

def isNational (cc : String) (a : Json) : Bool :=''', p)
    s = rep(s, '''      let base := jsonIncomeTax (pit args c)
      let d := jsonIncomeTax (pit args (withWages c i (-part))) - base + (if r.kind == .flat then mulBp part r.flatBp else 0)''',
            '''      let base := pitOf r.taxes (pit args c)
      let d := pitOf r.taxes (pit args (withWages c i (-part))) - base + (if r.kind == .flat then mulBp part r.flatBp else 0)''', p)
    open(p, "w", encoding="utf-8").write(s)

r = f"{X}/rules/ie.lean"
s = open(r, encoding="utf-8").read()
if "taxes :=" not in s:
    s = rep(s, '''Finance Act 2025 extends it to arrivals in 2026-2030 with EUR 125,000 as the lower threshold and the minimum base salary (Revenue Tax and Duty Manual Part 34-00-10).''',
            '''Finance Act 2025 extends it to arrivals in 2026-2030 with EUR 125,000 as the lower threshold and the minimum base salary (Revenue Tax and Duty Manual Part 34-00-10). The relief is from income tax only: the income disregarded stays within the charge to USC and PRSI (TDM 34-00-10), so only the 1.x `incomeTax` line is recomputed.''', r)
    s = rep(s, '''        years := 5, minAbsent := 5, arrivalTo := 2025, minWages := 100000, election := true,''',
            '''        years := 5, minAbsent := 5, arrivalTo := 2025, minWages := 100000, election := true, taxes := ["incomeTax"],''', r)
    s = rep(s, '''        years := 5, minAbsent := 5, arrivalFrom := 2026, arrivalTo := 2030, minWages := 125000, election := true,''',
            '''        years := 5, minAbsent := 5, arrivalFrom := 2026, arrivalTo := 2030, minWages := 125000, election := true, taxes := ["incomeTax"],''', r)
    s = s.replace('''employer certificate",''', '''employer certificate; relief from income tax only, USC and PRSI charged on the full income (TDM 34-00-10)",''')
    s = s.replace('''employer certificate (Revenue Tax and Duty Manual Part 34-00-10)",''', '''employer certificate; relief from income tax only, USC and PRSI charged on the full income (Revenue Tax and Duty Manual Part 34-00-10)",''')
    open(r, "w", encoding="utf-8").write(s)
print("patched CxxTemplate.lean and rules/ie.lean")
