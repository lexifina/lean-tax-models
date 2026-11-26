import PlGlobal.Model
/-!
# Poland: ordinary employer contributions, 2022-2024
national rule.
Each source URL, publication/version date, SHA256, original operative article,
year and conditions is retained in nc1/PL_EMPLOYER_HISTORY/law_manifest.json.
Official source captures used here (no referee value is a source):
pl_cap2022: https://api.sejm.gov.pl/eli/acts/MP/2021/1056/text/O/M20211056.pdf
SHA256 c93b052c2d1cb9d9a7b06c010453ad50d19857a4b8648346824f6d017c7c2b57
pl_cap2023: https://api.sejm.gov.pl/eli/acts/MP/2022/1014/text/O/M20221014.pdf
SHA256 fa2a57d333bc4dcba6cbc040405756b391f4977c89226a518545e907492cfa36
pl_cap2024: https://api.sejm.gov.pl/eli/acts/MP/2023/1342/text/O/M20231342.pdf
SHA256 22c6b9bc455c7af8e6f04b22e84d8b90ea7161b2aa56eed159b23b4467a72c51
pl_min2022: https://api.sejm.gov.pl/eli/acts/DU/2021/1690/text/O/D20211690.pdf
SHA256 376d5156aae1a5b73b9f830978a1feea34ccf9526db9afe3433259ffc8842360
pl_min2023: https://api.sejm.gov.pl/eli/acts/DU/2022/1952/text/O/D20221952.pdf
SHA256 70897ebafc1bfaf807eed3cb4c646b68e55968a431d2641c1354ddab83d184e5
pl_min2024: https://api.sejm.gov.pl/eli/acts/DU/2023/1893/text/O/D20231893.pdf
SHA256 72609ae375f51a1f45aeca0d016b9765d35f8e64bdb5d60788e89fee8caf299e
pl_budget2022: https://api.sejm.gov.pl/eli/acts/DU/2022/270/text/O/D20220270.pdf
SHA256 072e2d69596b9fd1848e5b4d7592f984fdf3d05215e9039491dcc948f28de8b7
pl_budget2023: https://api.sejm.gov.pl/eli/acts/DU/2023/256/text/O/D20230256.pdf
SHA256 1b031097ee17a80cc0ba004e37abcb0d1851b8ac508a133b9a1f54e5ee12d6e3
pl_budget2024: https://api.sejm.gov.pl/eli/acts/DU/2024/122/text/O/D20240122.pdf
SHA256 4f1afdd48432b849a86eb3303330d1d8e820553cf0d3d1a2c652569e9c1126ef
pl_sus2021: https://api.sejm.gov.pl/eli/acts/DU/2021/423/text/O/D20210423.pdf
SHA256 d41aab1c3eb838a26971c13373f11f63a33f9ece5795198bae25815f9eed7bcb
pl_sus2022: https://api.sejm.gov.pl/eli/acts/DU/2022/1009/text/O/D20221009.pdf
SHA256 85dcd53a18fe7639e6d9ab4109e49a304d1d8756188b124d7c7afbd658b1ef08
pl_sus2023: https://api.sejm.gov.pl/eli/acts/DU/2023/1230/text/O/D20231230.pdf
SHA256 13bf769e118e8ec5c94b356559964a7429a1df4e1c773c2c088a4280810dd016
pl_sus2024: https://api.sejm.gov.pl/eli/acts/DU/2024/497/text/O/D20240497.pdf
SHA256 b598ef65d7cb5f35ef550f475cd07475fcc2ec4967beca07c75cec7dbafb6e8f
pl_fp2021: https://api.sejm.gov.pl/eli/acts/DU/2021/1100/text/O/D20211100.pdf
SHA256 ac181cbd0e28ee4a7ec1a30701ea385ca2928e31a4b0b80d85adcfbcb247ad74
pl_fp2022: https://api.sejm.gov.pl/eli/acts/DU/2022/690/text/O/D20220690.pdf
SHA256 c95ab0e08f56f929af78db7c06d8400f8512ea07daaeee7e2bfcf270008774ab
pl_fp2023: https://api.sejm.gov.pl/eli/acts/DU/2023/735/text/O/D20230735.pdf
SHA256 06899538ec2453266abf4a56c66e50d4ba453144f5ff5fdb7e2d2dcc9f31b1e9
pl_fp2024: https://api.sejm.gov.pl/eli/acts/DU/2024/475/text/O/D20240475.pdf
SHA256 44d52b2da2d9638592e0e895f9480b9da7f62ecd025169b99cd9ee753c3512ab
pl_fs2020: https://api.sejm.gov.pl/eli/acts/DU/2020/1787/text/O/D20201787.pdf
SHA256 6d679590081e4c482c5359f1cc6635e9cc2cec991cfa5f6ac66da244e29f9d5c
pl_fs2023: https://api.sejm.gov.pl/eli/acts/DU/2023/647/text/O/D20230647.pdf
SHA256 6d5c466a50354a0d302ec16b7fa877321b02cb0292880c07c4cc41c557de0263
pl_fs2024: https://api.sejm.gov.pl/eli/acts/DU/2024/296/text/O/D20240296.pdf
SHA256 5c496ffc570b49036156121083954aef17d3caa43e3c07217594bfec14aa4981
pl_fgsp2020: https://api.sejm.gov.pl/eli/acts/DU/2020/7/text/O/D20200007.pdf
SHA256 153771ba917f117c325231e632e34c862ddddaa8c6ea057297ba03946b810132
pl_fgsp2023: https://api.sejm.gov.pl/eli/acts/DU/2023/1087/text/O/D20231087.pdf
SHA256 c5f265946f3010db82542863986a516018d61603f7f2ce96ffabeb62f2c8b76f
pl_accident2022: https://api.sejm.gov.pl/eli/acts/DU/2022/2189/text/O/D20222189.pdf
SHA256 3b18588f991ff43310b35bd6bff15eb9093a5fe614b533da1fd6efd9c43b6cab
pl_risk2021_amend: https://api.sejm.gov.pl/eli/acts/DU/2021/489/text/O/D20210489.pdf
SHA256 5df8fff7dad35c058b6110d8ab938f81bfeac97d479da4106405ed8f5179cc97
pl_risk_regulation_original: https://api.sejm.gov.pl/eli/acts/DU/2022/740/text/O/D20220740.pdf
SHA256 4b0962b738703df7e98bc5bacd4e9e2657e773919457b56cbf77295f987175bd
pl_risk_amend451_original: https://api.sejm.gov.pl/eli/acts/DU/2024/451/text/O/D20240451.pdf
SHA256 fb8ba9fcf0d8efa01dffbc8eb4de15b1bca64402072670dc637895d718774390
pl_fep2022: https://api.sejm.gov.pl/eli/acts/DU/2022/1340/text/O/D20221340.pdf
SHA256 831fb61651958ab9ce0b22b015717f0f3bc98ac7a457b461d1047b3e0817d9ad
pl_fep2024: https://api.sejm.gov.pl/eli/acts/DU/2024/1696/text/O/D20241696.pdf
SHA256 2fa5db45fe5cba3948010d90ac481694a80d0a547e9be08e976fd12ac6f900dd

SUS6(1)(1): "pracownikami, z wyłączeniem prokuratorów";18(1) ordinary
income base;18(2) excludes sickness remuneration/benefits.16(1) pension
"w równych częściach" of22(1)(1) "19,52 %";16(1b) employer "6,5 %".
16(3): accident "finansują w całości ... płatnicy składek";20(1)-(2)
same base, "nie stosuje się ograniczenia, o którym mowa w art. 19 ust. 1".
These employer shares are in force2022/2023/2024 in the separately read SUS
consolidations2021/423,2022/1009,2023/1230,2024/497 and original amendment audit.
SUS2021/2105 Art2: undocumented/underdeclared employment is excluded here.
AccidentAct28(1): "nie więcej niż 9 ubezpieczonych wynosi 50% najwyższej
stopy procentowej". Statutory count28(3)/(4) overrides the stated small-payer assumption when supplied.
Regulation6(2): "zaokrągla się zgodnie z zasadą matematyczną, z dokładnością
przyjętą odpowiednio w załącznikach nr 1–3 do rozporządzenia".
Annex2021/489 (April2021) and2024/451 (April2024) maximum "3,33", two
decimal places: one half rounds to1.67%, including all2022-2024 periods.
FP104(1): "bez stosowania ograniczenia ... art. 19 ust. 1" and "w przeliczeniu
na okres miesiąca, co najmniej minimalne wynagrodzenie za pracę";104(3)/(4)
aggregate bases, so the profile excludes other pension sources.
FP104a/b/c,105 and FGSP9a/b/c exemptions affect the relevant funds only;
FP104b(2)/FGSP9b(2):55women/60men, without removing ordinary pension/disability.
FS4(1): "stosuje się odpowiednio przepisy dotyczące obowiązkowych składek
na Fundusz Pracy";4(2) rate from annual budget. FGSP9/10 private covered
employer/ordinary worker;29 uncapped pension base, no FP minimum.
FEP35 requires special work/status; qualifying work is excluded, not computed.

Quality C5 correction: ordinary wage contributions do not require confirmation
flags. Unknown payer facts default to the historical small-payer rate, with an
explicit assumption in unsupported; a known large payer needs its assessed rate.
Fund age, temporary relief, disability and coverage facts affect only the relevant
funds, not the ordinary pension/disability contribution. Annual wages are treated
as a uniform full-year ordinary base unless contrary facts are given; fractional
monthly amounts do not remove the ordinary contribution. Special FEP/PPK/refund,
foreign/nonordinary remuneration and multiple-base profiles remain unread.
Sources, operative words, years and conditions: and
work/auditC5_law_manifest.json. This module changes only 2022–2024; both modern
year keys are compared unchanged against the actual pre-change executable.
Whole-unit annual rounding uses the existing kernel convention; monthly
settlement in grosze is not claimed to have been modelled.
-/
namespace PlGlobal.HistoricalEmployer
open TaxKernel TaxKernel.Global

def annualCap (y : Nat) : Int :=
  if y == 2022 then 177660 -- MP2021/1056: "w roku 2022 wynosi 177 660 zł".
  else if y == 2023 then 208050 -- MP2022/1014: "w roku 2023 wynosi 208 050 zł".
  else 234720 -- MP2023/1342: "w roku 2024 wynosi 234 720 zł"; only2024 plan.

def fundBase (y : Nat) (w : Int) : Int :=
  -- Uniform full-year annual base; compare before integer monthly division.
  if y == 2022 then
    if w >= 12 * 3010 then w else 0 -- DU2021/1690§1: "3010 zł", January 2022.
  else if y == 2023 then
    (if w >= 12 * 3490 then w / 2 else 0) + -- DU2022/1952§1: "3490 zł", January 2023.
    (if w >= 12 * 3600 then w - w / 2 else 0) -- DU2022/1952§3: "3600 zł", July 2023.
  else
    (if w >= 12 * 4242 then w / 2 else 0) + -- DU2023/1893§1: "4242 zł", January 2024.
    (if w >= 12 * 4300 then w - w / 2 else 0) -- DU2023/1893§3: "4300 zł", July 2024.

def fact (g : CanonGlobal) (k : String) (fallback : Bool := false) : Bool :=
  match (g.raw.getObjValAs? Bool k).toOption with
  | some b => b
  | none => (g.household.bool? k).getD fallback

def excluded : List String :=
  ["plEmployerForeignInsurance", "plEmployerRelief", "plEmployerIrregularRemuneration",
   "plEmployerFepEligible", "plEmployerOtherPensionBase", "plEmployerNonOrdinaryContract",
   "plEmployerPpkPayment", "plEmployerAccidentPenalty"]

def outsideProfile (g : CanonGlobal) : Bool :=
  g.entity == .company ||
  excluded.any (fun k => fact g k) ||
  g.household.adults.any (fun a => a.wages < 0)

def accidentRate (g : CanonGlobal) : Option Int :=
  let count := (g.raw.getObjValAs? Nat "plAccidentInsuredCount").toOption
  let assessed := (g.raw.getObjValAs? Int "plAssessedAccidentRateBp").toOption
  if fact g "plAccidentRegonExempt" ||
     (count.isSome && count.getD 0 <= 9) then some 167 else
  match assessed with
  | some r => if 40 <= r && r <= 812 then some r else none
  | none => if count.isSome && count.getD 0 > 9 then none else some 167

def charges (y : Nat) (g : CanonGlobal) : List Charge :=
  if outsideProfile g then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let st := s!"{y}: ordinary annual wage base; uniform full-year remuneration and covered employment assumed unless contrary facts are given"
    let mk := fun (o : Oecd) (name : String) (r : Int) (cap : Int) (basis : Int) (cite : String) =>
      let c : Contribution := { name := name, sched := Schedule.flat r, ceiling := cap }
      charge o name a.wages (fun _ => basis) c.amount
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute := cite ++ "; " ++ st)
    let core :=
      [mk .sscEmployer "Składka na ubezpieczenie emerytalne (płatnik)" 976 (annualCap y) a.wages
          "SUS16(1): w równych częściach;22(1)(1):19,52 %;19(1)/(10), annual MP cap for this year",
       mk .sscEmployer "Składka na ubezpieczenia rentowe (płatnik)" 650 (annualCap y) a.wages
          "SUS16(1b):w wysokości6,5 % ... płatnicy składek;19(1)/(10), annual MP cap for this year"]
    let accident := match accidentRate g with
      | none => []
      | some r => [mk .sscEmployer "Składka na ubezpieczenie wypadkowe (płatnik)" r (-1) a.wages
          "SUS16(3),20(1)-(2): payer, uncapped; AccidentAct28/33; assessed payer rate or default 1.67% (50% of 3.33%, regulation6(2), annex2021/489 and2024/451)"]
    let ageLimit : Nat := if fact g "plFundsFemale" then 55 else 60
    let fundExempt := a.age >= ageLimit || fact g "plFundsTemporaryExemption"
    let fgsp := if fundExempt || !(fact g "plFgspCoveredEmployer" true) then [] else
      [mk .sscEmployer "Fundusz Gwarantowanych Świadczeń Pracowniczych" 10 (-1) a.wages
          "FGSP9/10,9b(2),29: covered employer/worker, age/temporary relief, uncapped, no minimum; Budget2022/2023/2024art28:0,10% podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe"]
    let fb := if fact g "plFpAggregateMinimumMet" then a.wages else fundBase y a.wages
    let funds := if fb <= 0 || fundExempt || fact g "plFpDisabledEmployerExemption" then [] else
      [mk .sscEmployer "Fundusz Pracy" 100 (-1) fb
          "FP104:monthly minimum, uncapped; Budget2022/2023/2024art26:1,0% podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe",
       mk .payroll "Fundusz Solidarnościowy" 145 (-1) fb
          "FS4:FP base/conditions; Budget2022/2023/2024art27:1,45% podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe"]
    core ++ accident ++ fgsp ++ funds

def family (y : Nat) : Family :=
  { name := "2200/3000 ordinary employer contributions", covers := [.sscEmployer, .payroll],
    run := fun _ g _ => charges y g }

def profileNotes (g : CanonGlobal) : List String :=
  if outsideProfile g then
    ["2200/3000 employer contributions: explicit nonordinary/foreign/multiple-base/FEP/PPK/refund profile or company payroll remains unread (incomplete)"]
  else
    ["Historical employer contributions: ordinary domestic final wage base, uniform full-year remuneration and covered employment assumed unless contrary facts are stated; male fund age if sex absent; monthly settlement and special profiles not modelled"] ++
    (if (g.raw.getObjValAs? Nat "plAccidentInsuredCount").toOption.isNone &&
        (g.raw.getObjValAs? Int "plAssessedAccidentRateBp").toOption.isNone &&
        !(fact g "plAccidentRegonExempt") then
      ["Accident insurance: payer facts absent; historical small-payer 1.67% flat rate assumed"] else []) ++
    (if (accidentRate g).isNone then
      ["Accident insurance only: known large payer without assessed rate, or invalid assessment; amount unread (incomplete); ordinary pension/disability and relevant funds remain computed"] else [])

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => profileNotes g,
    notes := [s!"{y}: ordinary employer contribution family only; selected primary provisions and indexed annual figures read; other global families/PIT unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ ([2022, 2023, 2024].map fun y => PlGlobal.model.forYear (plan y)) }
end PlGlobal.HistoricalEmployer
