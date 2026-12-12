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
Sources, operative words, years and conditions: owners/PL/AUDIT_C5_REVIEW.md and
work/auditC5_law_manifest.json. This module changes only 2022–2024; both modern
year keys are compared unchanged against the actual pre-change executable.
Whole-unit annual rounding uses the existing kernel convention; monthly
settlement in grosze is not claimed to have been modelled.
-/
/-! 27November2026: FEPeligibilitydoesnotreplaceordinaryemployeeemployercontributions.
35 years[2022, 2023]
https://api.sejm.gov.pl/eli/acts/DU/2022/1340/text/O/D20221340.pdf
Version2022-06-27 SHA256831fb61651958ab9ce0b22b015717f0f3bc98ac7a457b461d1047b3e0817d9ad
Original:Art. 35. 1. Składki na FEP opłaca się za pracownika, który spełnia łącznie następujące warunki:
1)   urodził się po dniu 31 grudnia 1948 r.;
2)   wykonuje prace w szczególnych warunkach lub o szczególnym charakterze, o których mowa w art. 3 ust. 1 i 3.
    2. Obowiązek opłacania składek na FEP za pracownika, o którym mowa w ust. 1, powstaje z dniem rozpoczęcia wy-
konywania przez niego pracy w szczególnych warunkach lub o szczególnym charakterze, a ustaje z dniem zaprzestania wy-
konywania tych prac.
     3. Płatnik składek jest zobowiązany do opłacenia składek na FEP za pracownika wykonującego prace górnicze, który
uzyskał prawo do emerytury pomostowej na podstawie art. 11, za okres wykonywania prac górniczych, o których mowa
w art. 50c ustawy o emeryturach i rentach z FUS, nie wcześniej jednak niż za okres od 1 stycznia 2010 r.
     4. Składki na FEP od uposażenia zwolnionych ze służby żołnierzy zawodowych albo funkcjonariuszy, o których mowa
w art. 13, wypłaconego po dniu 31 grudnia 2009 r. do dnia zwolnienia ze służby, opłaca się na zasadach i w trybie określo-
nym w odrębnych przepisach dla składek na ubezpieczenia emerytalne i rentowe przekazywanych za żołnierzy albo funk-
cjonariuszy zwolnionych ze służby.

     
35 years[2024, 2025, 2026]
https://api.sejm.gov.pl/eli/acts/DU/2024/1696/text/O/D20241696.pdf
Version2024-11-20 SHA2562fa5db45fe5cba3948010d90ac481694a80d0a547e9be08e976fd12ac6f900dd
Original:Art. 35. 1. Składki na FEP opłaca się za pracownika, który spełnia łącznie następujące warunki:
1)   urodził się po dniu 31 grudnia 1948 r.;
2)   wykonuje prace w szczególnych warunkach lub o szczególnym charakterze, o których mowa w art. 3 ust. 1 i 3.
    2. Obowiązek opłacania składek na FEP za pracownika, o którym mowa w ust. 1, powstaje z dniem rozpoczęcia wy-
konywania przez niego pracy w szczególnych warunkach lub o szczególnym charakterze, a ustaje z dniem zaprzestania wy-
konywania tych prac.
Dziennik Ustaw                                             – 11 –                                                Poz. 1696

     3. Płatnik składek jest zobowiązany do opłacenia składek na FEP za pracownika wykonującego prace górnicze, który
uzyskał prawo do emerytury pomostowej na podstawie art. 11, za okres wykonywania prac górniczych, o których mowa
w art. 50c ustawy o emeryturach i rentach z FUS, nie wcześniej jednak niż za okres od 1 stycznia 2010 r.
      4. Składki na FEP od uposażenia zwolnionych ze służby żołnierzy zawodowych albo funkcjonariuszy, o których mowa
w art. 13, wypłaconego po dniu 31 grudnia 2009 r. do dnia zwolnienia ze służby, opłaca się na zasadach i w trybie określonym
w odrębnych przepisach dla składek na ubezpieczenia emerytalne i rentowe przekazywanych za żołnierzy albo funkcjonariuszy
zwolnionych ze służby.
     
6(1)(1) years[2022]
https://api.sejm.gov.pl/eli/acts/DU/2021/423/text/O/D20210423.pdf
Version2021-03-08 SHA256d41aab1c3eb838a26971c13373f11f63a33f9ece5795198bae25815f9eed7bcb
Original:Art. 6. 1. Obowiązkowo ubezpieczeniom emerytalnemu i rentowym podlegają, z zastrzeżeniem art. 8 i 9, osoby fizyczne,
które na obszarze Rzeczypospolitej Polskiej są:
1)   pracownikami, z wyłączeniem prokuratorów;
2)   osobami wykonującymi pracę nakładczą;
Dziennik Ustaw                                          – 10 –                                               Poz. 423

3)   członkami rolniczych spółdzielni produkcyjnych i spółdzielni kółek rolniczych, zwanymi dalej „członkami spół-
     dzielni”;
4)   osobami wykonującymi pracę na podstawie umowy agencyjnej lub umowy zlecenia albo innej umowy o świadczenie
     usług, do której zgodnie z Kodeksem cywilnym stosuje się przepisy dotyczące zlecenia, zwanymi dalej „zlecenio-
     biorcami”, oraz osobami z nimi współpracującymi, z zastrzeżeniem ust. 4;
5)   osobami prowadzącymi pozarolniczą działalność oraz osobami z nimi współpracującymi;
5a) osobami współpracującymi z osobami fizycznymi, o których mowa w art. 18 ust. 1 ustawy z dnia 6 marca 2018 r. –
    Prawo przedsiębiorców;
6)   posłami i senatorami pobierającymi uposażenie oraz posłami do Parlamentu Europejskiego, o których mowa w art. 1
     ust. 1 ustawy z dnia 30 lipca 2004 r. o uposażeniu posłów do Parlamentu Europejskiego wybranych w Rzeczy-
     pospolitej Polskiej, zwanymi dalej „posłami i senatorami”;
7)   osobami pobierającymi stypendium sportowe, zwanymi dalej „stypendystami sportowymi”;
7a) pobierającymi stypendium słuchaczami Krajowej Szkoły Administracji Publicznej im. Prezydenta Rzeczypospolitej
    Polskiej Lecha Kaczyńskiego;
7b) otrzymującymi stypendium doktoranckie doktorantami;
8)   osobami wykonującymi odpłatnie pracę, na podstawie skierowania do pracy, w czasie odbywania kary pozbawienia
     wolności lub tymczasowego aresztowania;
9)   osobami pobierającymi zasiłek dla bezrobotnych, świadczenie integracyjne lub stypendium w okresie odbywania
     szkolenia, stażu lub przygotowania zawodowego dorosłych, na które zostały skierowane przez powiatowy urząd pracy,
     zwanymi dalej „bezrobotnymi”;
9a) osobami pobierającymi stypendium w okresie odbywania szkolenia, stażu lub przygotowania zawodowego dorosłych,
    na które zostały skierowane przez inne niż powiatowy urząd pracy podmioty kierujące na szkolenie, staż lub
    przygotowanie zawodowe dorosłych, zwanymi dalej „osobami pobierającymi stypendium”;
9b) osobami pobierającymi stypendium na podstawie przepisów o promocji zatrudnienia i instytucjach rynku pracy
    w okresie odbywania studiów podyplomowych;
10) duchownymi;
11) żołnierzami niezawodowymi pełniącymi czynną służbę wojskową, z wyłączeniem żołnierzy pełniących służbę kan-
    dydacką;
12) osobami odbywającymi służbę zastępczą;
13) (uchylony)
14) (uchylony)
15) (uchylony)
16) (uchylony)
17) (uchylony)
18) (uchylony)
18a) (uchylony)
18b) (uchylony)
19) osobami przebywającymi na urlopach wychowawczych lub pobierającymi zasiłek macierzyński albo zasiłek w wy-
    sokości zasiłku macierzyńskiego;
20) osobami pobierającymi świadczenia socjalne wypłacane w okresie urlopu oraz osobami pobierającymi zasiłek
    socjalny wypłacany na czas przekwalifikowania zawodowego i poszukiwania nowego zatrudnienia, a także osobami
    pobierającymi wynagrodzenie przysługujące w okresie korzystania ze świadczenia górniczego albo w okresie korzys-
    tania ze stypendium na przekwalifikowanie, wynikające z odrębnych przepisów lub układów zbiorowych pracy;
21) osobami pobierającymi świadczenie szkoleniowe wypłacane po ustaniu zatrudnienia;
22) członkami rad nadzorczych wynagradzanymi z tytułu pełnienia tej funkcji.
Dziennik Ustaw                                                   – 11 –                                                      Poz. 423

     2. Zasady podlegania ubezpieczeniom emerytalnemu i rentowym osób rezygnujących z zatrudnienia w związku
z koniecznością sprawowania bezpośredniej, osobistej opieki nad długotrwale lub ciężko chorym członkiem rodziny oraz
wspólnie niezamieszkującymi matką, ojcem lub rodzeństwem, za które ośrodek pomocy społecznej, a w przypadku prze-
kształcenia ośrodka pomocy społecznej w centrum usług społecznych na podstawie przepisów ustawy z dnia 19 lipca
2019 r. o realizowaniu usług społecznych przez centrum usług społecznych – centrum usług społecznych, opłaca składkę,
regulują przepisy o pomocy społecznej.
     2a. Za osobę pobierającą świadczenie pielęgnacyjne, specjalny zasiłek opiekuńczy albo zasiłek dla opiekuna wójt,
burmistrz lub prezydent miasta opłaca składkę na ubezpieczenia emerytalne i rentowe od podstawy odpowiadającej wyso-
kości odpowiednio:
1)    świadczenia pielęgnacyjnego albo specjalnego zasiłku opiekuńczego przysługujących na podstawie przepisów o świad-
      czeniach rodzinnych,
2)    zasiłku dla opiekuna przysługującego na podstawie przepisów o ustaleniu i wypłacie zasiłków dla opiekunów
– przez okres niezbędny do uzyskania okresu ubezpieczenia (składkowego i nieskładkowego) odpowiednio 20-letniego
przez kobietę i 25-letniego przez mężczyznę.
     2b. Wójt, burmistrz lub prezydent miasta nie opłaca składki na ubezpieczenia emerytalne i rentowe za osobę pobiera-
jącą świadczenie pielęgnacyjne, specjalny zasiłek opiekuńczy albo zasiłek dla opiekuna, jeżeli podlega ona obowiązkowi
ubezpieczenia społecznego z innego tytułu na podstawie ustawy lub na podstawie odrębnych przepisów lub jest ubezpie-
czona na podstawie art. 16 ust. 2 pkt 4 ustawy z dnia 20 grudnia 1990 r. o ubezpieczeniu społecznym rolników (Dz. U.
z 2021 r. poz. 266).
    2c. Wójt, burmistrz lub prezydent miasta, jeżeli wypłaca osobie świadczenie pielęgnacyjne, specjalny zasiłek opie-
kuńczy albo zasiłek dla opiekuna, może wystąpić do Zakładu Ubezpieczeń Społecznych o udzielenie informacji o przebiegu
ubezpieczenia oraz za jaki okres za tę osobę powinien opłacać składkę na ubezpieczenia emerytalne i rentowe.
     2d. Sposób opłacania składek na ubezpieczenia emerytalne, rentowe, chorobowe i wypadkowe osób świadczących
pracę na podstawie umowy uaktywniającej, reguluje ustawa z dnia 4 lutego 2011 r. o opiece nad dziećmi w wieku do lat 3
(Dz. U. z 2021 r. poz. 75).
      3. (uchylony)
      3a. (uchylony)
     4. Osoby określone w ust. 1 pkt 4 nie podlegają obowiązkowo ubezpieczeniom emerytalnemu i rentowym, jeżeli są
uczniami szkół ponadpodstawowych lub studentami, do ukończenia 26 lat.
     4a. Przepisu ust. 4 nie stosuje się do osób świadczących pracę na podstawie umowy uaktywniającej określonej
w ustawie, o której mowa w ust. 2d.
     4b. Uczniowie szkół ponadpodstawowych lub studenci do ukończenia 26 lat, którzy pobierają stypendium w okresie
odbywania szkolenia, stażu lub przygotowania zawodowego dorosłych, na które zostali skierowani przez inne niż powia-
towy urząd pracy podmioty kierujące na szkolenie, staż lub przygotowanie zawodowe dorosłych, nie podlegają obowiąz-
kowo ubezpieczeniom emerytalnemu i rentowym, pod warunkiem że stypendium pobierane jest w związku z realizacją
takiego szkolenia, stażu lub przygotowania zawodowego dorosłych, których obowiązek odbycia wynika z programu na-
uczania.
      4c.1) Osoby określone w ust. 1 pkt 1 i 4, nie podlegają obowiązkowo ubezpieczeniom emerytalnemu i rentowym
w części pobieranego dodatku, o którym mowa w art. 16j ust. 6 ustawy z dnia 5 grudnia 1996 r. o zawodach lekarza
i lekarza dentysty (Dz. U. z 2020 r. poz. 514, z późn. zm.2)).
      5. (uchylony)
      6. (uchylony)
     Art. 6a. 1. Obowiązkowo ubezpieczeniom emerytalnemu i rentowym podlegają, z zastrzeżeniem art. 8 i 9, osoby
sprawujące osobistą opiekę nad dzieckiem, które na obszarze Rzeczypospolitej Polskiej są:
1)    osobami, które prowadziły pozarolniczą działalność gospodarczą przez okres co najmniej 6 miesięcy i zaprzestały jej
      prowadzenia albo zawiesiły wykonywanie działalności gospodarczej na podstawie art. 36aa ust. 1;


1)
     Dodany przez art. 4 ustawy z dnia 16 lipca 2020 r. o zmianie ustawy o zawodach lekarza i lekarza dentysty oraz niektórych innych
     ustaw (Dz. U. poz. 1291, 1493 i 2345), która weszła w życie z dniem 8 sierpnia 2020 r.; wejdzie w życie z dniem 1 stycznia 2022 r.
2)
     Zmiany tekstu jednolitego wymienionej ustawy zostały ogłoszone w Dz. U. z 2020 r. poz. 567, 1291, 1493, 2112, 2345 i 2401 oraz
     z 2021 r. poz. 159.
Dziennik Ustaw                                            – 12 –                                                  Poz. 423

2)   osobami, które prowadziły inną niż określona w przepisach ustawy z dnia 6 marca 2018 r. – Prawo przedsiębiorców
     pozarolniczą działalność, o której mowa w art. 8 ust. 6, przez okres co najmniej 6 miesięcy i które zaprzestały jej
     prowadzenia;
3)   zleceniobiorcami, którzy wykonywali pracę na podstawie umowy agencyjnej lub umowy zlecenia albo innej umowy
     o świadczenie usług, do której zgodnie z Kodeksem cywilnym stosuje się przepisy dotyczące zlecenia, przez okres
     co najmniej 6 miesięcy i którzy zaprzestali jej wykonywania;
4)   osobami współpracującymi, o których mowa w art. 8 ust. 11, przez okres co najmniej 6 miesięcy z osobami, o których
     mowa w pkt 1–3 lub art. 18 ust. 1 ustawy z dnia 6 marca 2018 r. – Prawo przedsiębiorców, i które zaprzestały tej
     współpracy;
5)   osobami duchownymi, podlegającymi z tego tytułu ubezpieczeniom społecznym przez okres co najmniej 6 miesięcy.
     2. Warunek prowadzenia pozarolniczej działalności, działalności zarobkowej i współpracy lub bycia osobą duchow-
ną przez okres co najmniej 6 miesięcy uważa się za spełniony, jeżeli osoby, o których mowa w ust. 1, podlegały z tych tytu-
łów nieprzerwanie ubezpieczeniom emerytalnemu i rentowym bezpośrednio przed dniem rozpoczęcia sprawowania osobistej
opieki nad dzieckiem i opłacały składki na te ubezpieczenia.
    3. Prawo do objęcia obowiązkowymi ubezpieczeniami emerytalnym i rentowymi przysługuje jednemu z rodziców,
pod warunkiem że drugi rodzic nie jest objęty ubezpieczeniami emerytalnym i rentowymi z tego tytułu albo ubezpiecze-
niami określonymi w art. 6 ust. 1 pkt 19 lub art. 6b.
     4. Prawo do finansowania składek z budżetu państwa, jeżeli jedno z rodziców przebywa na urlopie wychowawczym,
a drugie jednocześnie spełnia warunki określone w ust. 1, przysługuje osobie przebywającej na urlopie wychowawczym.
   5. Prawo do objęcia obowiązkowymi ubezpieczeniami emerytalnym i rentowymi przysługuje przez okresy, o których
mowa w art. 4 pkt 17, i może być wykorzystane w całości lub w nie więcej niż 4 częściach.
    Art. 6b. 1. Obowiązkowo ubezpieczeniu emerytalnemu podlegają, z zastrzeżeniem art. 8 i 9, osoby fizyczne, które
na obszarze Rzeczypospolitej Polskiej są osobami sprawującymi osobistą opiekę nad dzieckiem, a które nie spełniają
warunków do podlegania obowiązkowym ubezpieczeniom emerytalnemu i rentowym, o których mowa w art. 6a.
     2. Prawo do objęcia obowiązkowym ubezpieczeniem emerytalnym przysługuje jednemu z rodziców, pod warunkiem
że drugi rodzic nie jest objęty ubezpieczeniem emerytalnym z tego tytułu albo ubezpieczeniami określonymi w art. 6 ust. 1
pkt 19 lub art. 6a.
     3. Prawo do objęcia obowiązkowym ubezpieczeniem emerytalnym przysługuje przez okresy, o których mowa w art. 4
pkt 17, i może być wykorzystane w całości lub w nie więcej niż 4 częściach.
     
6(1)(1) years[2022]
https://api.sejm.gov.pl/eli/acts/DU/2022/1009/text/O/D20221009.pdf
Version2022-05-13 SHA25685dcd53a18fe7639e6d9ab4109e49a304d1d8756188b124d7c7afbd658b1ef08
Original:Art. 6. 1. Obowiązkowo ubezpieczeniom emerytalnemu i rentowym podlegają, z zastrzeżeniem art. 8 i 9, osoby fizyczne,
które na obszarze Rzeczypospolitej Polskiej są:
1)    pracownikami, z wyłączeniem prokuratorów;
2)    osobami wykonującymi pracę nakładczą;
3)    członkami rolniczych spółdzielni produkcyjnych i spółdzielni kółek rolniczych, zwanymi dalej „członkami spół-
      dzielni”;
4)    osobami wykonującymi pracę na podstawie umowy agencyjnej lub umowy zlecenia albo innej umowy o świadczenie
      usług, do której zgodnie z Kodeksem cywilnym stosuje się przepisy dotyczące zlecenia, zwanymi dalej „zleceniobior-
      cami”, oraz osobami z nimi współpracującymi, z zastrzeżeniem ust. 4;
5)    osobami prowadzącymi pozarolniczą działalność oraz osobami z nimi współpracującymi;
5a) osobami współpracującymi z osobami fizycznymi, o których mowa w art. 18 ust. 1 ustawy z dnia 6 marca 2018 r. –
    Prawo przedsiębiorców;
6)    posłami i senatorami pobierającymi uposażenie oraz posłami do Parlamentu Europejskiego, o których mowa w art. 1
      ust. 1 ustawy z dnia 30 lipca 2004 r. o uposażeniu posłów do Parlamentu Europejskiego wybranych w Rzeczypospolitej
      Polskiej, zwanymi dalej „posłami i senatorami”;
7)    osobami pobierającymi stypendium sportowe, zwanymi dalej „stypendystami sportowymi”;
7a) pobierającymi stypendium słuchaczami Krajowej Szkoły Administracji Publicznej im. Prezydenta Rzeczypospolitej
    Polskiej Lecha Kaczyńskiego;
7b) otrzymującymi stypendium doktoranckie doktorantami;
8)    osobami wykonującymi odpłatnie pracę, na podstawie skierowania do pracy, w czasie odbywania kary pozbawienia
      wolności lub tymczasowego aresztowania;
9)    osobami pobierającymi zasiłek dla bezrobotnych, świadczenie integracyjne lub stypendium w okresie odbywania szkole-
      nia, stażu lub przygotowania zawodowego dorosłych, na które zostały skierowane przez powiatowy urząd pracy, zwanymi
      dalej „bezrobotnymi”;
9a) osobami pobierającymi stypendium w okresie odbywania szkolenia, stażu lub przygotowania zawodowego dorosłych, na
    które zostały skierowane przez inne niż powiatowy urząd pracy podmioty kierujące na szkolenie, staż lub przygotowanie
    zawodowe dorosłych, zwanymi dalej „osobami pobierającymi stypendium”;
9b) osobami pobierającymi stypendium na podstawie przepisów o promocji zatrudnienia i instytucjach rynku pracy w okresie
    odbywania studiów podyplomowych;
10) duchownymi;
11)5) żołnierzami niezawodowymi pełniącymi czynną służbę wojskową;
12) osobami odbywającymi służbę zastępczą;
13) (uchylony)
14) (uchylony)
15) (uchylony)
16) (uchylony)
17) (uchylony)

5)   W brzmieniu ustalonym przez art. 722 pkt 2 ustawy, o której mowa w odnośniku 1.
Dziennik Ustaw                                                 – 12 –                                            Poz. 1009

18) (uchylony)
18a) (uchylony)
18b) (uchylony)
19) osobami przebywającymi na urlopach wychowawczych lub pobierającymi zasiłek macierzyński albo zasiłek w wyso-
    kości zasiłku macierzyńskiego;
20) osobami pobierającymi świadczenia socjalne wypłacane w okresie urlopu oraz osobami pobierającymi zasiłek socjalny
    wypłacany na czas przekwalifikowania zawodowego i poszukiwania nowego zatrudnienia, a także osobami pobierają-
    cymi wynagrodzenie przysługujące w okresie korzystania ze świadczenia górniczego albo w okresie korzystania ze sty-
    pendium na przekwalifikowanie, wynikające z odrębnych przepisów lub układów zbiorowych pracy;
21) osobami pobierającymi świadczenie szkoleniowe wypłacane po ustaniu zatrudnienia;
22) członkami rad nadzorczych wynagradzanymi z tytułu pełnienia tej funkcji;
23)6) małżonkiem Prezydenta Rzeczypospolitej Polskiej.
     2. Zasady podlegania ubezpieczeniom emerytalnemu i rentowym osób rezygnujących z zatrudnienia w związku z koniecz-
nością sprawowania bezpośredniej, osobistej opieki nad długotrwale lub ciężko chorym członkiem rodziny oraz wspólnie
niezamieszkującymi matką, ojcem lub rodzeństwem, za które ośrodek pomocy społecznej, a w przypadku przekształcenia
ośrodka pomocy społecznej w centrum usług społecznych na podstawie przepisów ustawy z dnia 19 lipca 2019 r. o realizo-
waniu usług społecznych przez centrum usług społecznych – centrum usług społecznych, opłaca składkę, regulują przepisy
o pomocy społecznej.
     2a. Za osobę pobierającą świadczenie pielęgnacyjne, specjalny zasiłek opiekuńczy albo zasiłek dla opiekuna wójt, bur-
mistrz lub prezydent miasta opłaca składkę na ubezpieczenia emerytalne i rentowe od podstawy odpowiadającej wysokości
odpowiednio:
1)    świadczenia pielęgnacyjnego albo specjalnego zasiłku opiekuńczego przysługujących na podstawie przepisów o świad-
      czeniach rodzinnych,
2)    zasiłku dla opiekuna przysługującego na podstawie przepisów o ustaleniu i wypłacie zasiłków dla opiekunów
– przez okres niezbędny do uzyskania okresu ubezpieczenia (składkowego i nieskładkowego) odpowiednio 20-letniego
przez kobietę i 25-letniego przez mężczyznę.
     2b. Wójt, burmistrz lub prezydent miasta nie opłaca składki na ubezpieczenia emerytalne i rentowe za osobę pobiera-
jącą świadczenie pielęgnacyjne, specjalny zasiłek opiekuńczy albo zasiłek dla opiekuna, jeżeli podlega ona obowiązkowi
ubezpieczenia społecznego z innego tytułu na podstawie ustawy lub na podstawie odrębnych przepisów lub jest ubezpie-
czona na podstawie art. 16 ust. 2 pkt 4 ustawy z dnia 20 grudnia 1990 r. o ubezpieczeniu społecznym rolników (Dz. U.
z 2021 r. poz. 266, 1535 i 1621).
     2c. Wójt, burmistrz lub prezydent miasta, jeżeli wypłaca osobie świadczenie pielęgnacyjne, specjalny zasiłek opiekuń-
czy albo zasiłek dla opiekuna, może wystąpić do Zakładu Ubezpieczeń Społecznych o udzielenie informacji o przebiegu ubez-
pieczenia oraz za jaki okres za tę osobę powinien opłacać składkę na ubezpieczenia emerytalne i rentowe.
     2d. Sposób opłacania składek na ubezpieczenia emerytalne, rentowe, chorobowe i wypadkowe osób świadczących
pracę na podstawie umowy uaktywniającej, reguluje ustawa z dnia 4 lutego 2011 r. o opiece nad dziećmi w wieku do lat 3
(Dz. U. z 2021 r. poz. 75, 952, 1901 i 2270).
      3. (uchylony)
      3a. (uchylony)
     4. Osoby określone w ust. 1 pkt 4 nie podlegają obowiązkowo ubezpieczeniom emerytalnemu i rentowym, jeżeli są
uczniami szkół ponadpodstawowych lub studentami, do ukończenia 26 lat.
     4a. Przepisu ust. 4 nie stosuje się do osób świadczących pracę na podstawie umowy uaktywniającej określonej w ustawie,
o której mowa w ust. 2d.
     4b. Uczniowie szkół ponadpodstawowych lub studenci do ukończenia 26 lat, którzy pobierają stypendium w okresie
odbywania szkolenia, stażu lub przygotowania zawodowego dorosłych, na które zostali skierowani przez inne niż powia-
towy urząd pracy podmioty kierujące na szkolenie, staż lub przygotowanie zawodowe dorosłych, nie podlegają obowiązkowo
ubezpieczeniom emerytalnemu i rentowym, pod warunkiem że stypendium pobierane jest w związku z realizacją takiego
szkolenia, stażu lub przygotowania zawodowego dorosłych, których obowiązek odbycia wynika z programu nauczania.

6)   Dodany przez art. 7 pkt 2 ustawy, o której mowa w odnośniku 2.
Dziennik Ustaw                                                  – 13 –                                                    Poz. 1009

      4c.7) Osoby określone w ust. 1 pkt 1 i 4, nie podlegają obowiązkowo ubezpieczeniom emerytalnemu i rentowym
w części pobieranego dodatku, o którym mowa w art. 16j ust. 6 ustawy z dnia 5 grudnia 1996 r. o zawodach lekarza
i lekarza dentysty (Dz. U. z 2021 r. poz. 790, 1559 i 2232 oraz z 2022 r. poz. 583, 655 i 830).
      5. (uchylony)
      6. (uchylony)
    Art. 6a. 1. Obowiązkowo ubezpieczeniom emerytalnemu i rentowym podlegają, z zastrzeżeniem art. 8 i 9, osoby spra-
wujące osobistą opiekę nad dzieckiem, które na obszarze Rzeczypospolitej Polskiej są:
1)    osobami, które prowadziły pozarolniczą działalność gospodarczą przez okres co najmniej 6 miesięcy i zaprzestały jej
      prowadzenia albo zawiesiły wykonywanie działalności gospodarczej na podstawie art. 36aa ust. 1;
2)    osobami, które prowadziły inną niż określona w przepisach ustawy z dnia 6 marca 2018 r. – Prawo przedsiębiorców
      pozarolniczą działalność, o której mowa w art. 8 ust. 6, przez okres co najmniej 6 miesięcy i które zaprzestały jej pro-
      wadzenia;
3)    zleceniobiorcami, którzy wykonywali pracę na podstawie umowy agencyjnej lub umowy zlecenia albo innej umowy
      o świadczenie usług, do której zgodnie z Kodeksem cywilnym stosuje się przepisy dotyczące zlecenia, przez okres
      co najmniej 6 miesięcy i którzy zaprzestali jej wykonywania;
4)    osobami współpracującymi, o których mowa w art. 8 ust. 11, przez okres co najmniej 6 miesięcy z osobami, o których
      mowa w pkt 1–3 lub art. 18 ust. 1 ustawy z dnia 6 marca 2018 r. – Prawo przedsiębiorców, i które zaprzestały tej
      współpracy;
5)    osobami duchownymi, podlegającymi z tego tytułu ubezpieczeniom społecznym przez okres co najmniej 6 miesięcy.
     2. Warunek prowadzenia pozarolniczej działalności, działalności zarobkowej i współpracy lub bycia osobą duchowną
przez okres co najmniej 6 miesięcy uważa się za spełniony, jeżeli osoby, o których mowa w ust. 1, podlegały z tych tytułów
nieprzerwanie ubezpieczeniom emerytalnemu i rentowym bezpośrednio przed dniem rozpoczęcia sprawowania osobistej
opieki nad dzieckiem i opłacały składki na te ubezpieczenia.
     3. Prawo do objęcia obowiązkowymi ubezpieczeniami emerytalnym i rentowymi przysługuje jednemu z rodziców, pod
warunkiem że drugi rodzic nie jest objęty ubezpieczeniami emerytalnym i rentowymi z tego tytułu albo ubezpieczeniami
określonymi w art. 6 ust. 1 pkt 19 lub art. 6b.
     4. Prawo do finansowania składek z budżetu państwa, jeżeli jedno z rodziców przebywa na urlopie wychowawczym,
a drugie jednocześnie spełnia warunki określone w ust. 1, przysługuje osobie przebywającej na urlopie wychowawczym.
   5. Prawo do objęcia obowiązkowymi ubezpieczeniami emerytalnym i rentowymi przysługuje przez okresy, o których
mowa w art. 4 pkt 17, i może być wykorzystane w całości lub w nie więcej niż 4 częściach.
     Art. 6b. 1. Obowiązkowo ubezpieczeniu emerytalnemu podlegają, z zastrzeżeniem art. 8 i 9, osoby fizyczne, które na
obszarze Rzeczypospolitej Polskiej są osobami sprawującymi osobistą opiekę nad dzieckiem, a które nie spełniają warun-
ków do podlegania obowiązkowym ubezpieczeniom emerytalnemu i rentowym, o których mowa w art. 6a.
     2. Prawo do objęcia obowiązkowym ubezpieczeniem emerytalnym przysługuje jednemu z rodziców, pod warunkiem że
drugi rodzic nie jest objęty ubezpieczeniem emerytalnym z tego tytułu albo ubezpieczeniami określonymi w art. 6 ust. 1
pkt 19 lub art. 6a.
     3. Prawo do objęcia obowiązkowym ubezpieczeniem emerytalnym przysługuje przez okresy, o których mowa w art. 4
pkt 17, i może być wykorzystane w całości lub w nie więcej niż 4 częściach.
     
6(1)(1) years[2023]
https://api.sejm.gov.pl/eli/acts/DU/2023/1230/text/O/D20231230.pdf
Version2023-06-29 SHA25613bf769e118e8ec5c94b356559964a7429a1df4e1c773c2c088a4280810dd016
Original:Art. 6. Do ustalania prawa do świadczeń określonych w ustawie zmienianej w art. 3 oraz w ustawie z dnia 30 paź-
     dziernika 2002 r. o ubezpieczeniu społecznym z tytułu wypadków przy pracy i chorób zawodowych (Dz. U. z 2022 r.
     poz. 2189), do których prawo powstało w okresie od dnia 1 stycznia 2022 r. do dnia poprzedzającego dzień wejścia
     w życie niniejszej ustawy, stosuje się art. 29 ust. 5 ustawy zmienianej w art. 1.

          
6(1)(1) years[2024]
https://api.sejm.gov.pl/eli/acts/DU/2024/497/text/O/D20240497.pdf
Version2024-04-03 SHA256b598ef65d7cb5f35ef550f475cd07475fcc2ec4967beca07c75cec7dbafb6e8f
Original:Art. 6. 1. Obowiązkowo ubezpieczeniom emerytalnemu i rentowym podlegają, z zastrzeżeniem art. 8 i 9, osoby fizyczne,
które na obszarze Rzeczypospolitej Polskiej są:
1)   pracownikami, z wyłączeniem prokuratorów;
2)   osobami wykonującymi pracę nakładczą;
3)   członkami rolniczych spółdzielni produkcyjnych i spółdzielni kółek rolniczych, zwanymi dalej „członkami spół-
     dzielni”;
4)   osobami wykonującymi pracę na podstawie umowy agencyjnej lub umowy zlecenia albo innej umowy o świadczenie
     usług, do której zgodnie z Kodeksem cywilnym stosuje się przepisy dotyczące zlecenia, zwanymi dalej „zleceniobior-
     cami”, oraz osobami z nimi współpracującymi, z zastrzeżeniem ust. 4;
5)   osobami prowadzącymi pozarolniczą działalność oraz osobami z nimi współpracującymi;
5a) osobami współpracującymi z osobami fizycznymi, o których mowa w art. 18 ust. 1 ustawy z dnia 6 marca 2018 r. –
    Prawo przedsiębiorców;
6)   posłami i senatorami pobierającymi uposażenie oraz posłami do Parlamentu Europejskiego, o których mowa w art. 1
     ust. 1 ustawy z dnia 30 lipca 2004 r. o uposażeniu posłów do Parlamentu Europejskiego wybranych w Rzeczypospolitej
     Polskiej, zwanymi dalej „posłami i senatorami”;
7)   osobami pobierającymi stypendium sportowe, zwanymi dalej „stypendystami sportowymi”;
7a) pobierającymi stypendium słuchaczami Krajowej Szkoły Administracji Publicznej im. Prezydenta Rzeczypospolitej
    Polskiej Lecha Kaczyńskiego;
7b) otrzymującymi stypendium doktoranckie doktorantami;
8)   osobami wykonującymi odpłatnie pracę, na podstawie skierowania do pracy, w czasie odbywania kary pozbawienia
     wolności lub tymczasowego aresztowania;
9)   osobami pobierającymi zasiłek dla bezrobotnych, świadczenie integracyjne lub stypendium w okresie odbywania szkole-
     nia, stażu lub przygotowania zawodowego dorosłych, na które zostały skierowane przez powiatowy urząd pracy, zwanymi
     dalej „bezrobotnymi”;
9a) osobami pobierającymi stypendium w okresie odbywania szkolenia, stażu lub przygotowania zawodowego dorosłych,
    na które zostały skierowane przez inne niż powiatowy urząd pracy podmioty kierujące na szkolenie, staż lub przygotowanie
    zawodowe dorosłych, zwanymi dalej „osobami pobierającymi stypendium”;
9b) osobami pobierającymi stypendium na podstawie przepisów o promocji zatrudnienia i instytucjach rynku pracy w okresie
    odbywania studiów podyplomowych;
10) duchownymi;
11) żołnierzami niezawodowymi pełniącymi czynną służbę wojskową;
12) osobami odbywającymi służbę zastępczą;
13) (uchylony)
14) (uchylony)
15) (uchylony)
16) (uchylony)
17) (uchylony)
Dziennik Ustaw                                                 – 10 –                                              Poz. 497

18) (uchylony)
18a) (uchylony)
18b) (uchylony)
19) osobami przebywającymi na urlopach wychowawczych lub pobierającymi zasiłek macierzyński albo zasiłek w wyso-
    kości zasiłku macierzyńskiego;
20) osobami pobierającymi świadczenia socjalne wypłacane w okresie urlopu oraz osobami pobierającymi zasiłek socjalny
    wypłacany na czas przekwalifikowania zawodowego i poszukiwania nowego zatrudnienia, a także osobami pobierają-
    cymi wynagrodzenie przysługujące w okresie korzystania ze świadczenia górniczego albo w okresie korzystania ze stypen-
    dium na przekwalifikowanie, wynikające z odrębnych przepisów lub układów zbiorowych pracy;
21) osobami pobierającymi świadczenie szkoleniowe wypłacane po ustaniu zatrudnienia;
22) członkami rad nadzorczych wynagradzanymi z tytułu pełnienia tej funkcji;
23) małżonkiem Prezydenta Rzeczypospolitej Polskiej.
     2. Zasady podlegania ubezpieczeniom emerytalnemu i rentowym osób rezygnujących z zatrudnienia w związku z koniecz-
nością sprawowania bezpośredniej, osobistej opieki nad długotrwale lub ciężko chorym członkiem rodziny oraz wspólnie
niezamieszkującymi matką, ojcem lub rodzeństwem, za które ośrodek pomocy społecznej, a w przypadku przekształcenia
ośrodka pomocy społecznej w centrum usług społecznych na podstawie przepisów ustawy z dnia 19 lipca 2019 r. o realizo-
waniu usług społecznych przez centrum usług społecznych – centrum usług społecznych, opłaca składkę, regulują przepisy
o pomocy społecznej.
     2a.5) Za osobę pobierającą świadczenie pielęgnacyjne, specjalny zasiłek opiekuńczy albo zasiłek dla opiekuna wójt,
burmistrz lub prezydent miasta opłaca składkę na ubezpieczenia emerytalne i rentowe od podstawy odpowiadającej wyso-
kości odpowiednio:
1)    pobieranego świadczenia pielęgnacyjnego albo pobieranego specjalnego zasiłku opiekuńczego przysługujących na pod-
      stawie przepisów o świadczeniach rodzinnych,
2)    pobieranego zasiłku dla opiekuna przysługującego na podstawie przepisów o ustaleniu i wypłacie zasiłków dla opiekunów
– przez okres niezbędny do uzyskania okresu ubezpieczenia (składkowego i nieskładkowego) odpowiednio 20-letniego
przez kobietę i 25-letniego przez mężczyznę.
      2b.5) Wójt, burmistrz lub prezydent miasta nie opłaca składki na ubezpieczenia emerytalne i rentowe:
1)    za osobę pobierającą świadczenie pielęgnacyjne, specjalny zasiłek opiekuńczy albo zasiłek dla opiekuna, jeżeli podlega
      ona obowiązkowi ubezpieczenia społecznego z innego tytułu na podstawie ustawy lub na podstawie odrębnych prze-
      pisów lub
2)    za osobę pobierającą świadczenie pielęgnacyjne wyłącznie na podstawie art. 17 ust. 4a ustawy z dnia 28 listopada
      2003 r. o świadczeniach rodzinnych (Dz. U. z 2023 r. poz. 390, 658, 852 i 1429);
3)    od podstawy odpowiadającej wysokości podwyższenia świadczenia pielęgnacyjnego pobieranego na podstawie art. 17
      ust. 4a ustawy z dnia 28 listopada 2003 r. o świadczeniach rodzinnych w przypadku, o którym mowa w art. 17 ust. 3e
      ustawy z dnia 28 listopada 2003 r. o świadczeniach rodzinnych.
     2c. Wójt, burmistrz lub prezydent miasta, jeżeli wypłaca osobie świadczenie pielęgnacyjne, specjalny zasiłek opiekuń-
czy albo zasiłek dla opiekuna, może wystąpić do Zakładu Ubezpieczeń Społecznych o udzielenie informacji o przebiegu ubez-
pieczenia oraz za jaki okres za tę osobę powinien opłacać składkę na ubezpieczenia emerytalne i rentowe.
     2d. Sposób opłacania składek na ubezpieczenia emerytalne, rentowe, chorobowe i wypadkowe osób świadczących
pracę na podstawie umowy uaktywniającej, reguluje ustawa z dnia 4 lutego 2011 r. o opiece nad dziećmi w wieku do lat 3
(Dz. U. z 2023 r. poz. 204 i 1429).
      3. (uchylony)
      3a. (uchylony)
     4. Osoby określone w ust. 1 pkt 4 nie podlegają obowiązkowo ubezpieczeniom emerytalnemu i rentowym, jeżeli są
uczniami szkół ponadpodstawowych lub studentami, do ukończenia 26 lat.
     4a. Przepisu ust. 4 nie stosuje się do osób świadczących pracę na podstawie umowy uaktywniającej określonej w ustawie,
o której mowa w ust. 2d.


5)   W brzmieniu ustalonym przez art. 40 pkt 2 ustawy, o której mowa w odnośniku 1.
Dziennik Ustaw                                             – 11 –                                                   Poz. 497

     4b. Uczniowie szkół ponadpodstawowych lub studenci do ukończenia 26 lat, którzy pobierają stypendium w okresie
odbywania szkolenia, stażu lub przygotowania zawodowego dorosłych, na które zostali skierowani przez inne niż powia-
towy urząd pracy podmioty kierujące na szkolenie, staż lub przygotowanie zawodowe dorosłych, nie podlegają obowiązkowo
ubezpieczeniom emerytalnemu i rentowym, pod warunkiem że stypendium pobierane jest w związku z realizacją takiego
szkolenia, stażu lub przygotowania zawodowego dorosłych, których obowiązek odbycia wynika z programu nauczania.
    4ba. Uczniowie szkół ponadpodstawowych lub studenci do ukończenia 26 lat, którzy pobierają stypendium finanso-
wane z udziałem środków Europejskiego Funduszu Społecznego lub Europejskiego Funduszu Społecznego Plus w okresie
odbywania szkolenia, stażu lub przygotowania zawodowego dorosłych, na które zostali skierowani przez inne niż powia-
towy urząd pracy podmioty kierujące na szkolenie, staż lub przygotowanie zawodowe dorosłych, nie podlegają obowiąz-
kowo ubezpieczeniom emerytalnemu i rentowym.
     4c. Osoby określone w ust. 1 pkt 1 i 4, nie podlegają obowiązkowo ubezpieczeniom emerytalnemu i rentowym w części
pobieranego dodatku, o którym mowa w art. 16j ust. 6 ustawy z dnia 5 grudnia 1996 r. o zawodach lekarza i lekarza dentysty
(Dz. U. z 2023 r. poz. 1516, 1617, 1831 i 1972).
     5. (uchylony)
     6. (uchylony)
    Art. 6a. 1. Obowiązkowo ubezpieczeniom emerytalnemu i rentowym podlegają, z zastrzeżeniem art. 8 i 9, osoby spra-
wujące osobistą opiekę nad dzieckiem, które na obszarze Rzeczypospolitej Polskiej są:
1)   osobami, które prowadziły pozarolniczą działalność gospodarczą przez okres co najmniej 6 miesięcy i zaprzestały jej
     prowadzenia albo zawiesiły wykonywanie działalności gospodarczej na podstawie art. 36aa ust. 1;
2)   osobami, które prowadziły inną niż określona w przepisach ustawy z dnia 6 marca 2018 r. – Prawo przedsiębiorców
     pozarolniczą działalność, o której mowa w art. 8 ust. 6, przez okres co najmniej 6 miesięcy i które zaprzestały jej pro-
     wadzenia;
3)   zleceniobiorcami, którzy wykonywali pracę na podstawie umowy agencyjnej lub umowy zlecenia albo innej umowy
     o świadczenie usług, do której zgodnie z Kodeksem cywilnym stosuje się przepisy dotyczące zlecenia, przez okres
     co najmniej 6 miesięcy i którzy zaprzestali jej wykonywania;
4)   osobami współpracującymi, o których mowa w art. 8 ust. 11, przez okres co najmniej 6 miesięcy z osobami, o których
     mowa w pkt 1–3 lub art. 18 ust. 1 ustawy z dnia 6 marca 2018 r. – Prawo przedsiębiorców, i które zaprzestały tej
     współpracy;
5)   osobami duchownymi, podlegającymi z tego tytułu ubezpieczeniom społecznym przez okres co najmniej 6 miesięcy.
     2. Warunek prowadzenia pozarolniczej działalności, działalności zarobkowej i współpracy lub bycia osobą duchowną
przez okres co najmniej 6 miesięcy uważa się za spełniony, jeżeli osoby, o których mowa w ust. 1, podlegały z tych tytułów
nieprzerwanie ubezpieczeniom emerytalnemu i rentowym bezpośrednio przed dniem rozpoczęcia sprawowania osobistej
opieki nad dzieckiem i opłacały składki na te ubezpieczenia.
     3. Prawo do objęcia obowiązkowymi ubezpieczeniami emerytalnym i rentowymi przysługuje jednemu z rodziców, pod
warunkiem że drugi rodzic nie jest objęty ubezpieczeniami emerytalnym i rentowymi z tego tytułu albo ubezpieczeniami
określonymi w art. 6 ust. 1 pkt 19 lub art. 6b.
     4. Prawo do finansowania składek z budżetu państwa, jeżeli jedno z rodziców przebywa na urlopie wychowawczym,
a drugie jednocześnie spełnia warunki określone w ust. 1, przysługuje osobie przebywającej na urlopie wychowawczym.
   5. Prawo do objęcia obowiązkowymi ubezpieczeniami emerytalnym i rentowymi przysługuje przez okresy, o których
mowa w art. 4 pkt 17, i może być wykorzystane w całości lub w nie więcej niż 4 częściach.
     Art. 6b. 1. Obowiązkowo ubezpieczeniu emerytalnemu podlegają, z zastrzeżeniem art. 8 i 9, osoby fizyczne, które
na obszarze Rzeczypospolitej Polskiej są osobami sprawującymi osobistą opiekę nad dzieckiem, a które nie spełniają warun-
ków do podlegania obowiązkowym ubezpieczeniom emerytalnemu i rentowym, o których mowa w art. 6a.
     2. Prawo do objęcia obowiązkowym ubezpieczeniem emerytalnym przysługuje jednemu z rodziców, pod warunkiem że
drugi rodzic nie jest objęty ubezpieczeniem emerytalnym z tego tytułu albo ubezpieczeniami określonymi w art. 6 ust. 1
pkt 19 lub art. 6a.
     3. Prawo do objęcia obowiązkowym ubezpieczeniem emerytalnym przysługuje przez okresy, o których mowa w art. 4
pkt 17, i może być wykorzystane w całości lub w nie więcej niż 4 częściach.
Dziennik Ustaw                                                 – 12 –                                              Poz. 497

     Art. 6c.6) 1. Obowiązkowo ubezpieczeniom emerytalnemu i rentowym podlegają, z zastrzeżeniem art. 8 i art. 9, osoby
fizyczne, które na obszarze Rzeczypospolitej Polskiej są osobami niepodejmującymi zatrudnienia lub innej pracy zarobko-
wej ze względu na potrzebę udzielenia wsparcia osobie pobierającej świadczenie wspierające, o którym mowa w ustawie
z dnia 7 lipca 2023 r. o świadczeniu wspierającym (Dz. U. poz. 1429 i 2760), wspólnie z nią zamieszkujące i gospodarujące,
przez okres sprawowania opieki.
      2. Prawo do objęcia ubezpieczeniami emerytalnym i rentowymi przysługuje jednej osobie sprawującej opiekę.
     
OnlyexistingFEPspecial-workflagremovedfromall-componentexclusion; no newrates/bases.
AllotherownerC5exclusions/defaults preserved. FEPadditionalamountrequiresactualworkperiodandmonthlybasis; notcomputed.
2025/2026ordinarymodules alreadyretaincontributionswiththisflag; matchedbytecontrolsrequired.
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
   "plEmployerOtherPensionBase", "plEmployerNonOrdinaryContract",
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
    ["2200/3000 employer contributions: explicit nonordinary/foreign/multiple-base/FEP/PPK/refund profile or company payroll remains unread (grade C)"]
  else
    ["Historical employer contributions: ordinary domestic final wage base, uniform full-year remuneration and covered employment assumed unless contrary facts are stated; male fund age if sex absent; monthly settlement and special profiles not modelled"] ++
    (if fact g "plEmployerFepEligible" then ["FEP qualifying special work: its additional contribution and actual work periods/monthly bases are not computed (grade C); ordinary employer pension/disability and represented accident/employment funds remain active."] else []) ++
    (if (g.raw.getObjValAs? Nat "plAccidentInsuredCount").toOption.isNone &&
        (g.raw.getObjValAs? Int "plAssessedAccidentRateBp").toOption.isNone &&
        !(fact g "plAccidentRegonExempt") then
      ["Accident insurance: payer facts absent; historical small-payer 1.67% flat rate assumed"] else []) ++
    (if (accidentRate g).isNone then
      ["Accident insurance only: known large payer without assessed rate, or invalid assessment; amount unread (grade C); ordinary pension/disability and relevant funds remain computed"] else [])

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => profileNotes g,
    notes := [s!"{y}: ordinary employer contribution family only; selected primary provisions and indexed annual figures read; other global families/PIT unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ ([2022, 2023, 2024].map fun y => PlGlobal.model.forYear (plan y)) }
end PlGlobal.HistoricalEmployer
