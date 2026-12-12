import BhGlobal.Social

/-!
# Bahrain 2026: employer social insurance contributions (2200); builder 6 (errata reviewer M3 bh 2)

Law 14/2022 art. 4 (LLOC consolidated text, `law/`): the employer old-age share rises by 1 % each 1 January until the
17 % of art. 33(1): **15 % in 2026** (14 % in 2025). Art. 17 ceiling (BHD 4,000 a month) and art. 47(1) injury 3 %
unchanged: Decree-Law 44/2026 and Law 19/2026 leave arts 17, 33 and 47 (reviewer M3, A).
-/

namespace BhGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def social26 : Family :=
  { BhGlobal.social with
    run := fun _ g _ =>
      (if nationalityBh g == "national" then
        employerOn "اشتراك تأمين الشيخوخة والعجز والوفاة (صاحب العمل)"
          "DL 24/1976 art. 33(1) (Law 14/2022) with Law 14/2022 art. 4: 15 % in 2026; art. 17 ceiling BHD 4,000 a month" (oldAgeEmployer 2026) bhCap g
      else [])
      ++ employerOn "اشتراك تأمين إصابات العمل" "DL 24/1976 art. 47(1): 3 % (employer alone); art. 17 ceiling; 2026: arts 17, 47 not amended (DL 44/2026, Law 19/2026)" 300 bhCap g }

def wageCase (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ age := 35, wages := w }] } }

-- old-age 15 % in 2026, 14 % in 2025; injury 3 % both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard oldAgeEmployer 2026 == 1500
#guard (social26.run [] (wageCase 12000) []).map (·.due) == [1800, 360]
#guard (BhGlobal.social.run [] (wageCase 12000) []).map (·.due) == [1680, 360]
-- the ceiling (BHD 48 000 a year) on both sides, both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (social26.run [] (wageCase 48000) []).map (·.due) == [7200, 1440]
#guard (social26.run [] (wageCase 60000) []).map (·.due) == [7200, 1440]
#guard (BhGlobal.social.run [] (wageCase 60000) []).map (·.due) == [6720, 1440]

end BhGlobal.Y2026
