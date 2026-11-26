-- DOC
**Sweden.** Inkomstskattelagen (1999:1229) 11 kap. 22 § (Lag 2024:1131): experts, researchers and other key persons
who are not Swedish citizens and were not resident in Sweden in any of the five calendar years before the work began
(stay intended for at most seven years); the conditions are met when the pay exceeds 1.5 times the prisbasbelopp a
month (2025: 58,800 kr; 2026: 59,200 kr), otherwise on Forskarskattenämnden's decision (`inboundRegimeElected`);
23 §: 25 % of the pay is not taxed, for at most seven years. 3 kap. 9 § (six-month rule): pay for employment abroad
is exempt when the stay abroad lasts at least six months (taxed in the state of work: taken as met).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def pbb (yr : String) : Int := if yr == "2026" then 59200 else 58800
def fw (_yr : String) : ForeignWork :=
  { name := "Sexmånadersregeln (IL 3 kap. 9 §)",
      statute := "Inkomstskattelagen 3 kap. 9 §: pay for employment abroad exempt when the stay abroad lasts at least six months (taxation in the state of work taken as met)",
      minDays := 183 }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Skattelättnad för utländska nyckelpersoner (IL 11 kap. 22-23 §§)",
        statute := s!"Inkomstskattelagen 11 kap. 22 § (not a Swedish citizen; not resident in the five previous calendar years; at most seven years; met above 1.5 x prisbasbelopp a month = {pbb _yr * 18} kr a year, else on Forskarskattenämndens decision), 23 § (25 % of the pay not taxed)",
        years := 7, minAbsent := 5, election := true, autoAbove := pbb _yr * 18, foreignersOnly := true,
        part := fun w _ => mulBp w 2500 }],
    foreignWork := some (fw _yr) }
