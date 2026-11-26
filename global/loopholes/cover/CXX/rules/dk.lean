-- DOC
**Denmark.** Kildeskatteloven § 48 E-F (bekg. 2024-460): a person who becomes liable to tax and was not liable in
Denmark in the 10 years before the employment may choose to be taxed at 27 % of the cash pay, after the 8 %
arbejdsmarkedsbidrag (effective 32.84 %), the pay being left out of the taxable income, for at most 84 months, when the
monthly pay is at least the indexed amount (59,500 kr. at 2010 level: 78,000 kr. in 2025 (Skattestyrelsen, Den juridiske vejledning C.F.6.1.4); 65,400 kr. in 2026 after the
2025 amendment lowering it to 63,000 kr. at 2025 level, not read from an official text). Ligningsloven § 33 A: tax on
pay for work abroad is reduced by the part of the Danish tax that falls on it, when the stay abroad lasts at least six
months (modelled as the tax attributable to that pay, proportional to income).
-- RULES
def monthly (yr : String) : Int := if yr == "2026" then 65400 else 78000
def fw (_yr : String) : ForeignWork :=
  { name := "Ligningsloven § 33 A",
      statute := "Ligningsloven § 33 A, stk. 1: Danish tax on pay for work abroad reduced (stay abroad at least six months); modelled as the pay exempt",
      minDays := 183 }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Forskerskatteordningen (KSL § 48 E-F)",
        statute := s!"Kildeskatteloven § 48 E (not liable to Danish tax in the 10 previous years; pay at least {monthly _yr} kr. a month), § 48 F (27 % A-skat after 8 % AM-bidrag, the pay left out of the taxable income; at most 84 months)",
        years := 7, minAbsent := 10, minWages := 12 * monthly _yr, election := true, kind := .flat, flatBp := 3284,
        part := fun w _ => w }],
    foreignWork := some (fw _yr) }
