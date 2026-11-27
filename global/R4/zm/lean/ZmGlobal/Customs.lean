import R4Common
import TaxKernel.Global2
import ZmGlobal.Consumption

/-! # ZM 2025: customs import duties (OECD 5123; kernel 2.8.0 `TariffRule`; generated from specs/customs/zm.json)

customs tariff of Zambia as notified to the WTO IDB for 2025; WTO Integrated Database (IDB), applied tariff notified by Zambia for 2025 (HS 2022), read on the WTO Tariff & Trade Data browse pages (ttd.wto.org/en/data/idb/applied-duties?member=C894&product=<line>&year=2025, retrieved 2026-11-21; customs/packs/zm.json)

* ZM: 37 tariff lines and 2 preference groups from the member's IDB notification for 2025; each preference group gives a partner its lowest notified rate per line (the kernel takes the first preference listing the origin)
* origin not given: MFN (the model's convention, `mfnIfOriginUnknown`)
* official intergovernmental data (WTO IDB, notified by the member); the national tariff instrument is not read
-/

namespace ZmGlobal
open Lean TaxKernel TaxKernel.Global

/-- Statutory First Schedule (s. 72) & Fourth Schedule Part I Import Surtax (s. 77) HS groups verified verbatim from:
- Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 ss. 11 & 14, App. I & IV (assent 23 Dec 2025, in operation
  1 Jan 2026; sha256 `8509ebfa38764005fabc8074d287096e4ec809166829222f1a343cb939c4970a`);
- Customs and Excise (Amendment) Act No. 11 of 2025 s. 6 & App. II (assent 8 Aug 2025, in operation 19 Aug 2025; held
  sha256 `327ebf4018bfff017aa7e90fe1f4052ba4d2f0b5d6337ccf9dda57ba8fac051a`);
- Customs and Excise (Amendment) Act No. 24 of 2024 s. 19 & App. IV (c);
- Customs and Excise (Amendment) Act No. 25 of 2023 s. 16 & App. III (b), (f);
- Customs and Excise (Amendment) Act No. 25 of 2022 s. 13 & App. III (a) (i);
- Customs and Excise (Amendment) Act No. 45 of 2021 Fourth Schedule consolidation.
Each group pairs its exact 2025 (end-of-year, incorporating Act No. 11 of 2025 w.e.f. 19 Aug 2025) and 2026 MFN duty
and import surtax rates directly from the enacted statutory text. -/
private def hsMeatSurtaxA : List String :=
  ["02041000", "02042100", "02042200", "02043000", "02044100", "02045000", "02050000",
   "02068010", "02068090", "02069010", "02069090", "02081000", "02083000", "02089000",
   "02091000", "02099000", "02109100", "02109300", "02109900"]

-- Act No. 18 of 2025 App. I (a) (25 % -> 40 % MFN); Fourth Schedule 10 % surtax in both 2025 & 2026 (Act No. 25 of 2022 s. 13 & App. III (a) (i))
private def hsSheepBoneless : List String := ["02042300", "02044300"]

-- Act No. 18 of 2025 App. I (a) (25 % -> 40 % MFN); not in Fourth Schedule Part I (0 % surtax in 2025 & 2026; verified Act No. 45 of 2021 & 2022–2025 Acts)
private def hsMeatNoSurtax : List String := ["02084000", "02085000", "02086000", "02109200"]

private def hsPoultrySurtaxB : List String :=
  ["02072400", "02072500", "02072600", "02074100", "02074200", "02074300", "02074400",
   "02074500", "02075100", "02075200", "02075300", "02075400", "02075500", "02076000"]

private def hsTurkeyCuts : List String := ["02072700"]

private def hsMilk25to40 : List String :=
  ["04011011", "04011012", "04011020", "04012011", "04012012", "04012020",
   "04014011", "04014012", "04014020", "04015011", "04015012", "04015020"]

-- Act No. 18 of 2025 App. I (b) (i) (25 % -> 40 % MFN); Fourth Schedule 5 % surtax unchanged 2025 & 2026 (Act No. 45 of 2021)
private def hsDairySurtax5 : List String := ["04032000", "04062000", "04064000"]

-- Act No. 18 of 2025 App. I (b) (i) (25 % -> 40 % MFN); Fourth Schedule 10 % surtax from 19 Aug 2025 & 2026 (Act No. 11 of 2025 s. 6 & App. II)
private def hsCheeseSurtax10 : List String := ["04061000", "04063000", "04069000"]

private def hsMilkPowder15to40 : List String :=
  ["04022120", "04022190", "04022910", "04022930", "04029120", "04029190", "04029900"]

-- Act No. 18 of 2025 App. I (b) (ii) (15 % -> 40 % MFN); Fourth Schedule 10 % surtax from 19 Aug 2025 (Act No. 11 of 2025 s. 6 & App. II) & 2026
private def hsMilkPowderSurtax10 : List String := ["04021090"]

private def hsMilkPowderNewSur : List String := ["04022940"]

private def hsPolyester : List String := ["55032000"]

-- Float glass (Act No. 18 of 2025 s. 11 & App. I (e) (i)-(ii); s. 14 & App. IV (b) deletes 7005.10.00 & 7005.29.00 from Fourth Schedule in 2026;
-- 2025 surtax: 7005.10.00 & 7005.29.00 at 10 % from 19 Aug 2025 per Act No. 11 of 2025 App. II; 7005.21.00 & 7005.30.00 deleted by Act No. 25 of 2023 App. III (b))
private def hsGlass5to25DelSur : List String := ["70051000"]
private def hsGlass15to25DelSur : List String := ["70052900"]
private def hsGlass15to25NoSur : List String := ["70052100", "70053000"]

private def hsSteel15to25 : List String := ["72141000", "72142010", "72143000"]
private def hsSteel15to25Sur30 : List String := ["72142090"]
private def hsSteel0to25Sur5to20 : List String := ["72149100", "72149900", "72151000", "72155000"]
private def hsSteel0to25Sur10to20 : List String := ["72159000"]
private def hsMachinery10to0 : List String := ["84198900"]

private def statAllHs : List String :=
  hsMeatSurtaxA ++ hsSheepBoneless ++ hsMeatNoSurtax ++ hsPoultrySurtaxB ++ hsTurkeyCuts ++
  hsMilk25to40 ++ hsDairySurtax5 ++ hsCheeseSurtax10 ++
  hsMilkPowder15to40 ++ hsMilkPowderSurtax10 ++ hsMilkPowderNewSur ++
  hsPolyester ++ hsGlass5to25DelSur ++ hsGlass15to25DelSur ++ hsGlass15to25NoSur ++
  hsSteel15to25 ++ hsSteel15to25Sur30 ++
  hsSteel0to25Sur5to20 ++ hsSteel0to25Sur10to20 ++ hsMachinery10to0

private def mkLines (hsList : List String) (bp : Int) (st : String) : List TariffLine :=
  hsList.map fun h => { hs := h, adValoremBp := bp, statute := s!"{h}: {st}" }

def statFirstSchedLines (is2026 : Bool) : List TariffLine :=
  mkLines (hsMeatSurtaxA ++ hsSheepBoneless ++ hsMeatNoSurtax ++ hsPoultrySurtaxB ++ hsTurkeyCuts) (if is2026 then 4000 else 2500)
    (if is2026 then "40 % (First Schedule Ch. 2, Act No. 18 of 2025 s. 11 & App. I (a))" else "25 % (First Schedule Ch. 2, pre-2026 per Act No. 18 of 2025 App. I (a))")
  ++ mkLines (hsMilk25to40 ++ hsDairySurtax5 ++ hsCheeseSurtax10) (if is2026 then 4000 else 2500)
    (if is2026 then "40 % (First Schedule Ch. 4, Act No. 18 of 2025 s. 11 & App. I (b) (i))" else "25 % (First Schedule Ch. 4, pre-2026 per Act No. 18 of 2025 App. I (b) (i))")
  ++ mkLines (hsMilkPowder15to40 ++ hsMilkPowderSurtax10 ++ hsMilkPowderNewSur) (if is2026 then 4000 else 1500)
    (if is2026 then "40 % (First Schedule Ch. 4, Act No. 18 of 2025 s. 11 & App. I (b) (ii))" else "15 % (First Schedule Ch. 4, pre-2026 per Act No. 18 of 2025 App. I (b) (ii))")
  ++ mkLines hsPolyester (if is2026 then 2500 else 500)
    (if is2026 then "25 % (First Schedule Ch. 55, Act No. 18 of 2025 s. 11 & App. I (d))" else "5 % (First Schedule Ch. 55, pre-2026 per Act No. 18 of 2025 App. I (d))")
  ++ mkLines hsGlass5to25DelSur (if is2026 then 2500 else 500)
    (if is2026 then "25 % (First Schedule Ch. 70, Act No. 18 of 2025 s. 11 & App. I (e) (i))" else "5 % (First Schedule Ch. 70, pre-2026 per Act No. 18 of 2025 App. I (e) (i))")
  ++ mkLines (hsGlass15to25DelSur ++ hsGlass15to25NoSur) (if is2026 then 2500 else 1500)
    (if is2026 then "25 % (First Schedule Ch. 70, Act No. 18 of 2025 s. 11 & App. I (e) (ii))" else "15 % (First Schedule Ch. 70, pre-2026 per Act No. 18 of 2025 App. I (e) (ii))")
  ++ mkLines (hsSteel15to25 ++ hsSteel15to25Sur30) (if is2026 then 2500 else 1500)
    (if is2026 then "25 % (First Schedule Ch. 72, Act No. 18 of 2025 s. 11 & App. I (f) (i))" else "15 % (First Schedule Ch. 72, pre-2026 per Act No. 18 of 2025 App. I (f) (i))")
  ++ mkLines (hsSteel0to25Sur5to20 ++ hsSteel0to25Sur10to20) (if is2026 then 2500 else 0)
    (if is2026 then "25 % (First Schedule Ch. 72, Act No. 18 of 2025 s. 11 & App. I (f) (ii))" else "0 % free (First Schedule Ch. 72, pre-2026 per Act No. 18 of 2025 App. I (f) (ii))")
  ++ mkLines hsMachinery10to0 (if is2026 then 0 else 1000)
    (if is2026 then "0 % free (First Schedule Ch. 84, Act No. 18 of 2025 s. 11 & App. I (g))" else "10 % (First Schedule Ch. 84, pre-2026 per Act No. 18 of 2025 App. I (g))")

def statSurcharges (is2026 : Bool) : List TariffSurcharge :=
  [ { name := "Import surtax (Fourth Schedule Part I: meat & dairy)",
      hsOnly := hsMeatSurtaxA ++ hsMilk25to40 ++ hsMilkPowder15to40,
      adValoremBp := if is2026 then 1000 else 500,
      statute := if is2026 then "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 18 of 2025 s. 14 & App. IV (a) (i)): 10 %"
                 else "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (pre-2026 per Act No. 18 of 2025 App. IV (a) (i)): 5 %" },
    { name := "Import surtax (Fourth Schedule Part I: yoghurt & grated/blue cheese)",
      hsOnly := hsDairySurtax5,
      adValoremBp := 500,
      statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 45 of 2021, unchanged in 2025 & 2026): 5 %" },
    { name := "Import surtax (Fourth Schedule Part I: boneless sheep meat, cheese & milk powder 0402.10.90)",
      hsOnly := hsSheepBoneless ++ hsCheeseSurtax10 ++ hsMilkPowderSurtax10,
      adValoremBp := 1000,
      statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (0204.23/43 per Act No. 25 of 2022 App. III (a) (i); 0402.10.90, 0406.10/30/90 per Act No. 11 of 2025 s. 6 & App. II w.e.f. 19 Aug 2025, unchanged in 2026): 10 %" },
    { name := "Import surtax (Fourth Schedule Part I: poultry & steel)",
      hsOnly := hsPoultrySurtaxB ++ hsSteel15to25 ++ hsSteel0to25Sur5to20,
      adValoremBp := if is2026 then 2000 else 500,
      statute := if is2026 then "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 18 of 2025 s. 14 & App. IV (a) (ii)): 20 %"
                 else "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (pre-2026 per Act No. 18 of 2025 App. IV (a) (ii)): 5 %" },
    { name := "Import surtax (Fourth Schedule Part I: turkey cuts & steel bars)",
      hsOnly := hsTurkeyCuts ++ hsSteel0to25Sur10to20,
      adValoremBp := if is2026 then 2000 else 1000,
      statute := if is2026 then "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 18 of 2025 s. 14 & App. IV (a) (iii)): 20 %"
                 else "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 11 of 2025 s. 6 & App. II w.e.f. 19 Aug 2025; pre-2026 per Act No. 18 of 2025 App. IV (a) (iii)): 10 %" },
    { name := "Import surtax (Fourth Schedule Part I: hot-rolled steel bars 7214.20.90)",
      hsOnly := hsSteel15to25Sur30,
      adValoremBp := 3000,
      statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 24 of 2024 s. 19 & App. IV (c), unchanged in 2026): 30 %" } ]
  ++ if is2026 then
    [ { name := "Import surtax (Fourth Schedule Part I: powdered milk & polyester, 2026)",
        hsOnly := hsMilkPowderNewSur ++ hsPolyester,
        adValoremBp := 1000,
        statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 18 of 2025 s. 14 & App. IV (c), from 1 Jan 2026): 10 %" } ]
  else
    [ { name := "Import surtax (Fourth Schedule Part I: float glass 7005.10.00 & 7005.29.00, deleted in 2026)",
        hsOnly := hsGlass5to25DelSur ++ hsGlass15to25DelSur,
        adValoremBp := 1000,
        statute := "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part I (Act No. 25 of 2023 App. III (f) 5 % -> Act No. 11 of 2025 s. 6 & App. II 10 % w.e.f. 19 Aug 2025; deleted from 1 Jan 2026 by Act No. 18 of 2025 s. 14 & App. IV (b)): 10 %" } ]

private def basePrefHs : List String :=
  ["0901219999999999", "1006309999999999", "1701999999999999", "2203001099999999", "2204219999999999",
   "2208309999999999", "2403199999999999", "2710121099999999", "2710122099999999", "2710123099999999",
   "2710124099999999", "2710125199999999", "2710125299999999", "2710125399999999", "2710125999999999",
   "2710129099999999", "2710191099999999", "2710192099999999", "2710193099999999", "2710194099999999",
   "2710195099999999", "2710196099999999", "2710197099999999", "2710199099999999", "2711219999999999",
   "2716009999999999", "3004909999999999", "4901999999999999", "4902109999999999", "6109109999999999",
   "6203429999999999", "8471309999999999", "8517139999999999", "8528729999999999", "8703231099999999",
   "8703232099999999", "8703233099999999"]

private def statPrefHs : List String := statAllHs.map (· ++ "9999999999")

def tariff : TariffRule :=
  { name := "Customs import duty (applied tariff, WTO IDB 2025)", country := "ZM", vatOf := some ZmGlobal.vatX,
    lines := [
      { hs := "090121", adValoremBp := 2500, statute := "0901.21 (national lines 09012110, 09012120): 25.0%" },
      { hs := "100630", adValoremBp := 1500, statute := "1006.30 (national lines 10063000): 15.0%" },
      { hs := "170199", adValoremBp := 2500, statute := "1701.99 (national lines 17019900): 25.0%" },
      { hs := "22030010", adValoremBp := 2500, statute := "22030010: 25.0%" },
      { hs := "220421", adValoremBp := 2500, statute := "2204.21 (national lines 22042100): 25.0%" },
      { hs := "220830", adValoremBp := 2500, statute := "2208.30 (national lines 22083000): 25.0%" },
      { hs := "240319", adValoremBp := 2500, statute := "2403.19 (national lines 24031910, 24031990): 25.0%" },
      { hs := "27101210", adValoremBp := 0, statute := "27101210: 0.0%" },
      { hs := "27101220", adValoremBp := 0, statute := "27101220: 0.0%" },
      { hs := "27101230", adValoremBp := 0, statute := "27101230: 0.0%" },
      { hs := "27101240", adValoremBp := 500, statute := "27101240: 5.0%" },
      { hs := "27101251", adValoremBp := 0, statute := "27101251: 0.0%" },
      { hs := "27101252", adValoremBp := 500, statute := "27101252: 5.0%" },
      { hs := "27101253", adValoremBp := 500, statute := "27101253: 5.0%" },
      { hs := "27101259", adValoremBp := 500, statute := "27101259: 5.0%" },
      { hs := "27101290", adValoremBp := 2500, statute := "27101290: 25.0%" },
      { hs := "27101910", adValoremBp := 0, statute := "27101910: 0.0%" },
      { hs := "27101920", adValoremBp := 2500, statute := "27101920: 25.0%" },
      { hs := "27101930", adValoremBp := 2500, statute := "27101930: 25.0%" },
      { hs := "27101940", adValoremBp := 2500, statute := "27101940: 25.0%" },
      { hs := "27101950", adValoremBp := 2500, statute := "27101950: 25.0%" },
      { hs := "27101960", adValoremBp := 2500, statute := "27101960: 25.0%" },
      { hs := "27101970", adValoremBp := 0, statute := "27101970: 0.0%" },
      { hs := "27101990", adValoremBp := 2500, statute := "27101990: 25.0%" },
      { hs := "271121", adValoremBp := 1500, statute := "2711.21 (national lines 27112100): 15.0%" },
      { hs := "271600", adValoremBp := 0, statute := "2716.00 (national lines 27160000): 0.0%" },
      { hs := "300490", adValoremBp := 0, statute := "3004.90 (national lines 30049000): 0.0%" },
      { hs := "490199", adValoremBp := 0, statute := "4901.99 (national lines 49019900): 0.0%" },
      { hs := "490210", adValoremBp := 0, statute := "4902.10 (national lines 49021010, 49021090): 0.0%" },
      { hs := "610910", adValoremBp := 2500, statute := "6109.10 (national lines 61091000): 25.0%" },
      { hs := "620342", adValoremBp := 2500, statute := "6203.42 (national lines 62034200): 25.0%" },
      { hs := "847130", adValoremBp := 0, statute := "8471.30 (national lines 84713000): 0.0%" },
      { hs := "851713", adValoremBp := 0, statute := "8517.13 (national lines 85171300): 0.0%" },
      { hs := "852872", adValoremBp := 2500, statute := "8528.72 (national lines 85287200): 25.0%" },
      { hs := "87032310", adValoremBp := 0, statute := "87032310: 0.0%" },
      { hs := "87032320", adValoremBp := 1500, statute := "87032320: 15.0%" },
      { hs := "87032330", adValoremBp := 1500, statute := "87032330: 15.0%" }] ++ statFirstSchedLines false,
    otherBp := -1,
    preferences := [
      { name := "SADC free trade area (origin AO, BW, KM, CD, SZ, LS, MG, MW, MU, MZ, NA, SC, ZA, TZ, ZW): internal preference not in the member's 2025 IDB notification, rate not read (incomplete)", partners := ["AO", "BW", "KM", "CD", "SZ", "LS", "MG", "MW", "MU", "MZ", "NA", "SC", "ZA", "TZ", "ZW"], rateBp := 0, hsOnly := basePrefHs ++ statPrefHs, statute := "SADC free trade area: membership of ZM; the preferential rate for these origins is not in the WTO IDB notification and the agreement's schedule is not read" },
      { name := "COMESA free trade area (origin BI, KM, CD, DJ, EG, ER, ET, KE, LY, MG, MW, MU, RW, SC, SO, SD, TN, UG, ZW): internal preference not in the member's 2025 IDB notification, rate not read (incomplete)", partners := ["BI", "KM", "CD", "DJ", "EG", "ER", "ET", "KE", "LY", "MG", "MW", "MU", "RW", "SC", "SO", "SD", "TN", "UG", "ZW"], rateBp := 0, hsOnly := basePrefHs ++ statPrefHs, statute := "COMESA free trade area: membership of ZM; the preferential rate for these origins is not in the WTO IDB notification and the agreement's schedule is not read" }],
    surcharges := statSurcharges false,
    mfnIfOriginUnknown := true,
    statute := "Customs and Excise Act Cap. 322 ss. 72 (First Schedule) & 77 (Fourth Schedule Part I Import Surtax) as amended by Acts No. 24 of 2024 (s. 19 & App. IV) & No. 18 of 2025 (ss. 11, 14 & App. I, IV); base 37 lines per WTO IDB 2025" }

/-- Zambia 2026 customs import duties and Fourth Schedule Part I import surtaxes (in operation 1 Jan 2026 per
Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 ss. 11 & 14, Appendices I & IV;
sha256 `8509ebfa38764005fabc8074d287096e4ec809166829222f1a343cb939c4970a`). Base 37 WTO IDB lines verified unamended for 2026. -/
def tariff26 : TariffRule :=
  { tariff with
    name := "Customs import duty & Fourth Schedule surtax (2026, Act No. 18 of 2025)",
    lines := (tariff.lines.take 37) ++ statFirstSchedLines true,
    surcharges := statSurcharges true,
    statute := "Customs and Excise Act Cap. 322 ss. 72 (First Schedule) & 77 (Fourth Schedule Part I Import Surtax) as amended by Act No. 18 of 2025 ss. 11, 14 & App. I, IV (in operation 1 Jan 2026); base 37 WTO IDB lines unchanged in 2026" }

def custT (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- clothing (hs 610910) from CN (no preference): customs value 12345, MFN 25 % = 12345 x 2500 / 10000 = 3086
#guard (tariff.charges (custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":24690,\"hs\":\"610910\",\"origin\":\"CN\",\"customsValue\":12345}]}")).map (·.due) == [3086]
-- petrol (hs 27101210) from CN: MFN 0 % (a charge of 0)
#guard (tariff.charges (custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":24690,\"hs\":\"27101210\",\"origin\":\"CN\",\"customsValue\":12345}]}")).map (·.due) == [0]
-- clothing (hs 610910) from AO: SADC free trade area (origin AO, BW, KM, CD, SZ, LS, MG, MW,...: no charge (incomplete line)
#guard (tariff.charges (custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":24690,\"hs\":\"610910\",\"origin\":\"AO\",\"customsValue\":12345}]}")).map (·.due) == []
-- imported without hs: no charge (incomplete line)
#guard (tariff.charges (custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":24690,\"imported\":true}]}")).map (·.due) == []

-- Statutory First Schedule & Fourth Schedule Part I Import Surtax boundary checks (2025 vs 2026, Act No. 18 of 2025 App. I & IV):
-- 1. Fresh lamb carcasses 02041000 (CN, customsValue 10000): 2025 = 25 % MFN + 5 % surtax = 3000; 2026 = 40 % MFN + 10 % surtax = 5000
#guard (tariff.charges (custT "{\"id\":\"s1\",\"household\":{\"id\":\"s1\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02041000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [3000]
#guard (tariff26.charges (custT "{\"id\":\"s2\",\"year\":2026,\"household\":{\"id\":\"s2\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02041000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [5000]
-- 2. Whole turkeys 02072400 (US, customsValue 10000): 2025 = 25 % MFN + 5 % surtax = 3000; 2026 = 40 % MFN + 20 % surtax = 6000
#guard (tariff.charges (custT "{\"id\":\"s3\",\"household\":{\"id\":\"s3\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02072400\",\"origin\":\"US\",\"customsValue\":10000}]}")).map (·.due) == [3000]
#guard (tariff26.charges (custT "{\"id\":\"s4\",\"year\":2026,\"household\":{\"id\":\"s4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02072400\",\"origin\":\"US\",\"customsValue\":10000}]}")).map (·.due) == [6000]
-- 3. Turkey cuts 02072700 (US, customsValue 10000): 2025 = 25 % MFN + 10 % surtax = 3500; 2026 = 40 % MFN + 20 % surtax = 6000
#guard (tariff.charges (custT "{\"id\":\"s5\",\"household\":{\"id\":\"s5\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02072700\",\"origin\":\"US\",\"customsValue\":10000}]}")).map (·.due) == [3500]
#guard (tariff26.charges (custT "{\"id\":\"s6\",\"year\":2026,\"household\":{\"id\":\"s6\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02072700\",\"origin\":\"US\",\"customsValue\":10000}]}")).map (·.due) == [6000]
-- 4. Milk powder 04022940 (CN, customsValue 10000): 2025 = 15 % MFN + 0 % surtax = 1500; 2026 = 40 % MFN + 10 % surtax = 5000
#guard (tariff.charges (custT "{\"id\":\"s7\",\"household\":{\"id\":\"s7\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04022940\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [1500]
#guard (tariff26.charges (custT "{\"id\":\"s8\",\"year\":2026,\"household\":{\"id\":\"s8\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04022940\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [5000]
-- 5. Polyester staple fibres 55032000 (CN, customsValue 10000): 2025 = 5 % MFN + 0 % surtax = 500; 2026 = 25 % MFN + 10 % surtax = 3500
#guard (tariff.charges (custT "{\"id\":\"s9\",\"household\":{\"id\":\"s9\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"55032000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [500]
#guard (tariff26.charges (custT "{\"id\":\"s10\",\"year\":2026,\"household\":{\"id\":\"s10\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"55032000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [3500]
-- 6. Steel bars 72142090 (CN, customsValue 10000): 2025 = 15 % MFN + 30 % surtax (Act 24/2024 App. IV (c)) = 4500; 2026 = 25 % MFN + 30 % surtax = 5500
#guard (tariff.charges (custT "{\"id\":\"s11\",\"household\":{\"id\":\"s11\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"72142090\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [4500]
#guard (tariff26.charges (custT "{\"id\":\"s12\",\"year\":2026,\"household\":{\"id\":\"s12\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"72142090\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [5500]
-- 7. Other steel bars 72159000 (CN, customsValue 10000): 2025 = 0 % MFN + 10 % surtax = 1000; 2026 = 25 % MFN + 20 % surtax = 4500
#guard (tariff.charges (custT "{\"id\":\"s13\",\"household\":{\"id\":\"s13\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"72159000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [1000]
#guard (tariff26.charges (custT "{\"id\":\"s14\",\"year\":2026,\"household\":{\"id\":\"s14\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"72159000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [4500]
-- 8. Machinery 84198900 (CN, customsValue 10000): 2025 = 10 % MFN = 1000; 2026 = 0 % (free) = 0 (Act 18/2025 App. I (g))
#guard (tariff.charges (custT "{\"id\":\"s15\",\"household\":{\"id\":\"s15\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"84198900\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [1000]
#guard (tariff26.charges (custT "{\"id\":\"s16\",\"year\":2026,\"household\":{\"id\":\"s16\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"84198900\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [0]
-- 9. SADC origin (ZA) on new statutory line 02041000 stays incomplete unread (no charge)
#guard (tariff26.charges (custT "{\"id\":\"s17\",\"year\":2026,\"household\":{\"id\":\"s17\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02041000\",\"origin\":\"ZA\",\"customsValue\":10000}]}")).map (·.due) == []
-- 10. Boneless sheep meat 02042300 (CN, customsValue 10000): 2025 = 25 % MFN + 10 % surtax (Act 25/2022) = 3500; 2026 = 40 % MFN + 10 % surtax = 5000
#guard (tariff.charges (custT "{\"id\":\"s18\",\"household\":{\"id\":\"s18\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02042300\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [3500]
#guard (tariff26.charges (custT "{\"id\":\"s19\",\"year\":2026,\"household\":{\"id\":\"s19\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02042300\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [5000]
-- 11. Meat of reptiles 02085000 (CN, customsValue 10000): no Fourth Schedule surtax; 2025 = 25 % MFN = 2500; 2026 = 40 % MFN = 4000
#guard (tariff.charges (custT "{\"id\":\"s20\",\"household\":{\"id\":\"s20\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02085000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [2500]
#guard (tariff26.charges (custT "{\"id\":\"s21\",\"year\":2026,\"household\":{\"id\":\"s21\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"02085000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [4000]
-- 12. Yoghurt 04032000 (CN, customsValue 10000): 2025 = 25 % MFN + 5 % surtax = 3000; 2026 = 40 % MFN + 5 % surtax = 4500
#guard (tariff.charges (custT "{\"id\":\"s22\",\"household\":{\"id\":\"s22\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04032000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [3000]
#guard (tariff26.charges (custT "{\"id\":\"s23\",\"year\":2026,\"household\":{\"id\":\"s23\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04032000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [4500]
-- 13. Fresh cheese 04061000 (CN, customsValue 10000): 2025 = 25 % MFN + 10 % surtax (Act 11/2025) = 3500; 2026 = 40 % MFN + 10 % surtax = 5000
#guard (tariff.charges (custT "{\"id\":\"s24\",\"household\":{\"id\":\"s24\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04061000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [3500]
#guard (tariff26.charges (custT "{\"id\":\"s25\",\"year\":2026,\"household\":{\"id\":\"s25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04061000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [5000]
-- 14. Milk powder 04021090 (CN, customsValue 10000): 2025 = 15 % MFN + 10 % surtax (Act 11/2025 w.e.f. 19 Aug 2025) = 2500; 2026 = 40 % MFN + 10 % surtax = 5000
#guard (tariff.charges (custT "{\"id\":\"s26\",\"household\":{\"id\":\"s26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04021090\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [2500]
#guard (tariff26.charges (custT "{\"id\":\"s27\",\"year\":2026,\"household\":{\"id\":\"s27\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":20000,\"hs\":\"04021090\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [5000]
-- 15. Float glass 70051000 (CN, customsValue 10000): 2025 = 5 % MFN + 10 % surtax (Act 11/2025) = 1500; 2026 = 25 % MFN + 0 % surtax (deleted Act 18/2025 App. IV (b)) = 2500
#guard (tariff.charges (custT "{\"id\":\"s28\",\"household\":{\"id\":\"s28\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"70051000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [1500]
#guard (tariff26.charges (custT "{\"id\":\"s29\",\"year\":2026,\"household\":{\"id\":\"s29\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"70051000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [2500]
-- 16. Other float glass 70052900 (CN, customsValue 10000): 2025 = 15 % MFN + 10 % surtax = 2500; 2026 = 25 % MFN + 0 % surtax = 2500
#guard (tariff.charges (custT "{\"id\":\"s30\",\"household\":{\"id\":\"s30\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"70052900\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [2500]
#guard (tariff26.charges (custT "{\"id\":\"s31\",\"year\":2026,\"household\":{\"id\":\"s31\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"70052900\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [2500]
-- 17. Wired float glass 70053000 (CN, customsValue 10000): no Fourth Schedule surtax (deleted Act 25/2023 App. III (b)); 2025 = 15 % MFN = 1500; 2026 = 25 % MFN = 2500
#guard (tariff.charges (custT "{\"id\":\"s32\",\"household\":{\"id\":\"s32\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"70053000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [1500]
#guard (tariff26.charges (custT "{\"id\":\"s33\",\"year\":2026,\"household\":{\"id\":\"s33\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"70053000\",\"origin\":\"CN\",\"customsValue\":10000}]}")).map (·.due) == [2500]
-- 18. COMESA origin (KE) on new statutory line 70051000 stays incomplete unread (no charge)
#guard (tariff26.charges (custT "{\"id\":\"s34\",\"year\":2026,\"household\":{\"id\":\"s34\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"70051000\",\"origin\":\"KE\",\"customsValue\":10000}]}")).map (·.due) == []

end ZmGlobal
