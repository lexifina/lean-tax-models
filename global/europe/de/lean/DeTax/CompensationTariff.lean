namespace GermanCompensation

def tax (tariff : Int → Int) (eligibleC taxableC : Int) : Int :=
  if eligibleC ≤ 0 then tariff taxableC else
  let remainingC := taxableC - eligibleC
  -- EStG §34(1) sentences 2–3: use the whole positive base when the remainder is negative.
  if remainingC < 0 then 5 * tariff (max 0 taxableC / 5) else
    let ordinary := tariff remainingC
    ordinary + 5 * (tariff (remainingC + eligibleC / 5) - ordinary)

end GermanCompensation
