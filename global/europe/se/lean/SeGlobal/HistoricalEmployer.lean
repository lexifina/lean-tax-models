import SeGlobal.Y2026.Model

/-!
National Sweden2024 household employer profile; 27Nov2026.
Official parliamentary SAL2000:980 capture2025-07-10, SHA25610f2842dbbf017c1d6015d3a6271bd8a96c682d1544770f9e73509852837720d:
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/socialavgiftslag-2000980_sfs-2000-980/
2kap26(Lag2018:2085): "Arbetsgivaravgifterna är 19,80 procent";
"ålderspensionsavgift 10,21 %". 2kap27(Lag2022:888): "vid årets ingång har fyllt 66 år ska bara ålderspensionsavgiften betalas";
commencement2022:888 "den 1 januari 2023". Thus2024born1938..1957pension-only.
Transitionpoint5: "född år 1937 eller tidigare ... inga avgifter betalas ... vid årets ingång har fyllt65år".
2kap14: "under året understigit 1 000 kronor". 2kap24 monthlyliablebases;
annualwholeSEKtruncation is existingmodel convention, not a new statutoryclaim.
SAL28repeal2023:790 commences "den 1 januari 2024";2022/2023operativeprofilesunread/unwired.
Official parliamentary LAL1994:1920 capture2024-12-11, SHA256634cbce63feaaacd7331c82e85b624c395ce5d0b2ed45052803763682aa59c99:
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/lag-19941920-om-allman-loneavgift_sfs-1994-1920/
3s(Lag2023:749): "11,62 procent"; commencement "den 1 januari 2024".
1s excludesSAL27persons. Ordinarycashwages only; specialpay/payer/treaty/reliefprofiles uncomputed.
Official Skatteverket guide fetched27Nov2026, SHA25631921faed5eb69fd757816d3ded0c439342993301207cecc7c57dfbcb8c1594f:
https://www.skatteverket.se/foretag/arbetsgivare/arbetsgivaravgifter.4.233f91f71260075abe8800020817.html
Explicit "2020–2025" component table publishes19.80%+11.62%=31.42% for2024;
2026split18.80%+12.62% read there but existing2026module untouched/bytecontrols.
Neither rate is annuallyindexed. Noindexedfigure added.
SAL1/4/10 wages inputqualifiesordinarySwedishinsured remuneration fromonepayer.
Birthyear derivedfromattainedannualage or existingseEmployerBirthYear; no newconfirmationflag.
Historicalcompanyworkerdistribution, privatepayerSAL7olderwording, actualforeigninsurance,
nonordinaryremuneration/reliefs and multiplepayers notmodelled. Existingprivateflagtrue is gradeC.
Fulloperativequotes/conditions/identities: household/nc1/SE_HISTORY_SCOPE.
-/
namespace SeGlobal.HistoricalEmployer
open TaxKernel TaxKernel.Global

def fact (g : CanonGlobal) (k : String) : Bool :=
  (g.household.bool? k).getD ((g.raw.getObjValAs? Bool k).toOption.getD false)

def outside (g : CanonGlobal) : Bool :=
  g.entity == .company || fact g "sePrivatePayerEligible" ||
  g.household.adults.any (fun a => a.wages < 0)

def charges (g : CanonGlobal) : List Charge :=
  if outside g then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a,i) =>
    let declared := (g.household.int? "seEmployerBirthYear").getD
      ((g.raw.getObjValAs? Int "seEmployerBirthYear").toOption.getD 0)
    let birth := if declared > 0 then declared else 2024 - (a.age : Int)
    let mk := fun (o : Oecd) (name : String) (rate : Int) (cite : String) =>
      let c : Contribution := { name := name, sched := Schedule.flat rate, ceiling := -1 }
      charge o name a.wages id c.amount (event := s!"adult {i+1}")
        (level := .social) (bearer := .employer) (statute := cite)
    if a.wages < 1000 || birth <= 1937 then [] else
    if birth <= 1957 then [mk .sscEmployer "Arbetsgivaravgifter" 1021 "SAL2000:980 2kap26/27 (Lag2022:888), transitionpoint5; LAL1: 2024 birth1938..1957 pension10.21%, payroll excluded"] else
      [mk .sscEmployer "Arbetsgivaravgifter" 1980 "SAL2000:980 2kap26 (Lag2018:2085): 2024 ordinary19.80%; primary parliamentary text and official2020-2025rate table",
       mk .payroll "Allmän löneavgift" 1162 "LAL1994:1920 1/3ss (Lag2023:749): 2024 ordinary11.62%; commencement1Jan2024"]

def family : Family :=
  { name := "2200/3000 ordinary historical household employer contributions",
    covers := [.sscEmployer,.payroll], run := fun _ g _ => charges g }

def plan : YearPlan :=
  { year := 2024,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => [if outside g then "2200/3000 employer contributions: 2024 company, negative-wage or declared private-payer profile remains unread (incomplete); no amount computed" else "2024 employer profile: household wages are ordinary Swedish-insured remuneration from one payer per adult; annual attained age or existing seEmployerBirthYear states birth year. Other reliefs, special remuneration, foreign insurance and multiple-payer bases are not represented; annual whole-SEK truncation is the existing model convention."],
    notes := ["2024: ordinary household employer contributions only; primary SAL/LAL provisions read; other global families/PIT and historical company profiles unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ [d.base.forYear plan] }
end SeGlobal.HistoricalEmployer
