import TaxKernel.Global

/-!
# TaxKernel.Global2.Iso3166 (L057, reviewer D5 2026-12-12)
The 249 ISO 3166-1 alpha-2 country codes and XK (Kosovo, the user-assigned code the models use) as a closed type, and a
country code read from the input (`CountryIn`: absent, a code, or text that is not one, kept to name it). A rule's
list of states (`StateTest.inStates`) holds codes, so a misspelt code no longer compiles.
-/
namespace TaxKernel.Global

inductive Iso3166 where
  | AD | AE | AF | AG | AI | AL | AM | AO | AQ | AR | AS | AT | AU | AW | AX | AZ | BA | BB | BD | BE
  | BF | BG | BH | BI | BJ | BL | BM | BN | BO | BQ | BR | BS | BT | BV | BW | BY | BZ | CA | CC | CD
  | CF | CG | CH | CI | CK | CL | CM | CN | CO | CR | CU | CV | CW | CX | CY | CZ | DE | DJ | DK | DM
  | DO | DZ | EC | EE | EG | EH | ER | ES | ET | FI | FJ | FK | FM | FO | FR | GA | GB | GD | GE | GF
  | GG | GH | GI | GL | GM | GN | GP | GQ | GR | GS | GT | GU | GW | GY | HK | HM | HN | HR | HT | HU
  | ID | IE | IL | IM | IN | IO | IQ | IR | IS | IT | JE | JM | JO | JP | KE | KG | KH | KI | KM | KN
  | KP | KR | KW | KY | KZ | LA | LB | LC | LI | LK | LR | LS | LT | LU | LV | LY | MA | MC | MD | ME
  | MF | MG | MH | MK | ML | MM | MN | MO | MP | MQ | MR | MS | MT | MU | MV | MW | MX | MY | MZ | NA
  | NC | NE | NF | NG | NI | NL | NO | NP | NR | NU | NZ | OM | PA | PE | PF | PG | PH | PK | PL | PM
  | PN | PR | PS | PT | PW | PY | QA | RE | RO | RS | RU | RW | SA | SB | SC | SD | SE | SG | SH | SI
  | SJ | SK | SL | SM | SN | SO | SR | SS | ST | SV | SX | SY | SZ | TC | TD | TF | TG | TH | TJ | TK
  | TL | TM | TN | TO | TR | TT | TV | TW | TZ | UA | UG | UM | US | UY | UZ | VA | VC | VE | VG | VI
  | VN | VU | WF | WS | YE | YT | ZA | ZM | ZW | XK
  deriving Repr, Inhabited, DecidableEq, Hashable

def Iso3166.code : Iso3166 → String
  | .AD => "AD"
  | .AE => "AE"
  | .AF => "AF"
  | .AG => "AG"
  | .AI => "AI"
  | .AL => "AL"
  | .AM => "AM"
  | .AO => "AO"
  | .AQ => "AQ"
  | .AR => "AR"
  | .AS => "AS"
  | .AT => "AT"
  | .AU => "AU"
  | .AW => "AW"
  | .AX => "AX"
  | .AZ => "AZ"
  | .BA => "BA"
  | .BB => "BB"
  | .BD => "BD"
  | .BE => "BE"
  | .BF => "BF"
  | .BG => "BG"
  | .BH => "BH"
  | .BI => "BI"
  | .BJ => "BJ"
  | .BL => "BL"
  | .BM => "BM"
  | .BN => "BN"
  | .BO => "BO"
  | .BQ => "BQ"
  | .BR => "BR"
  | .BS => "BS"
  | .BT => "BT"
  | .BV => "BV"
  | .BW => "BW"
  | .BY => "BY"
  | .BZ => "BZ"
  | .CA => "CA"
  | .CC => "CC"
  | .CD => "CD"
  | .CF => "CF"
  | .CG => "CG"
  | .CH => "CH"
  | .CI => "CI"
  | .CK => "CK"
  | .CL => "CL"
  | .CM => "CM"
  | .CN => "CN"
  | .CO => "CO"
  | .CR => "CR"
  | .CU => "CU"
  | .CV => "CV"
  | .CW => "CW"
  | .CX => "CX"
  | .CY => "CY"
  | .CZ => "CZ"
  | .DE => "DE"
  | .DJ => "DJ"
  | .DK => "DK"
  | .DM => "DM"
  | .DO => "DO"
  | .DZ => "DZ"
  | .EC => "EC"
  | .EE => "EE"
  | .EG => "EG"
  | .EH => "EH"
  | .ER => "ER"
  | .ES => "ES"
  | .ET => "ET"
  | .FI => "FI"
  | .FJ => "FJ"
  | .FK => "FK"
  | .FM => "FM"
  | .FO => "FO"
  | .FR => "FR"
  | .GA => "GA"
  | .GB => "GB"
  | .GD => "GD"
  | .GE => "GE"
  | .GF => "GF"
  | .GG => "GG"
  | .GH => "GH"
  | .GI => "GI"
  | .GL => "GL"
  | .GM => "GM"
  | .GN => "GN"
  | .GP => "GP"
  | .GQ => "GQ"
  | .GR => "GR"
  | .GS => "GS"
  | .GT => "GT"
  | .GU => "GU"
  | .GW => "GW"
  | .GY => "GY"
  | .HK => "HK"
  | .HM => "HM"
  | .HN => "HN"
  | .HR => "HR"
  | .HT => "HT"
  | .HU => "HU"
  | .ID => "ID"
  | .IE => "IE"
  | .IL => "IL"
  | .IM => "IM"
  | .IN => "IN"
  | .IO => "IO"
  | .IQ => "IQ"
  | .IR => "IR"
  | .IS => "IS"
  | .IT => "IT"
  | .JE => "JE"
  | .JM => "JM"
  | .JO => "JO"
  | .JP => "JP"
  | .KE => "KE"
  | .KG => "KG"
  | .KH => "KH"
  | .KI => "KI"
  | .KM => "KM"
  | .KN => "KN"
  | .KP => "KP"
  | .KR => "KR"
  | .KW => "KW"
  | .KY => "KY"
  | .KZ => "KZ"
  | .LA => "LA"
  | .LB => "LB"
  | .LC => "LC"
  | .LI => "LI"
  | .LK => "LK"
  | .LR => "LR"
  | .LS => "LS"
  | .LT => "LT"
  | .LU => "LU"
  | .LV => "LV"
  | .LY => "LY"
  | .MA => "MA"
  | .MC => "MC"
  | .MD => "MD"
  | .ME => "ME"
  | .MF => "MF"
  | .MG => "MG"
  | .MH => "MH"
  | .MK => "MK"
  | .ML => "ML"
  | .MM => "MM"
  | .MN => "MN"
  | .MO => "MO"
  | .MP => "MP"
  | .MQ => "MQ"
  | .MR => "MR"
  | .MS => "MS"
  | .MT => "MT"
  | .MU => "MU"
  | .MV => "MV"
  | .MW => "MW"
  | .MX => "MX"
  | .MY => "MY"
  | .MZ => "MZ"
  | .NA => "NA"
  | .NC => "NC"
  | .NE => "NE"
  | .NF => "NF"
  | .NG => "NG"
  | .NI => "NI"
  | .NL => "NL"
  | .NO => "NO"
  | .NP => "NP"
  | .NR => "NR"
  | .NU => "NU"
  | .NZ => "NZ"
  | .OM => "OM"
  | .PA => "PA"
  | .PE => "PE"
  | .PF => "PF"
  | .PG => "PG"
  | .PH => "PH"
  | .PK => "PK"
  | .PL => "PL"
  | .PM => "PM"
  | .PN => "PN"
  | .PR => "PR"
  | .PS => "PS"
  | .PT => "PT"
  | .PW => "PW"
  | .PY => "PY"
  | .QA => "QA"
  | .RE => "RE"
  | .RO => "RO"
  | .RS => "RS"
  | .RU => "RU"
  | .RW => "RW"
  | .SA => "SA"
  | .SB => "SB"
  | .SC => "SC"
  | .SD => "SD"
  | .SE => "SE"
  | .SG => "SG"
  | .SH => "SH"
  | .SI => "SI"
  | .SJ => "SJ"
  | .SK => "SK"
  | .SL => "SL"
  | .SM => "SM"
  | .SN => "SN"
  | .SO => "SO"
  | .SR => "SR"
  | .SS => "SS"
  | .ST => "ST"
  | .SV => "SV"
  | .SX => "SX"
  | .SY => "SY"
  | .SZ => "SZ"
  | .TC => "TC"
  | .TD => "TD"
  | .TF => "TF"
  | .TG => "TG"
  | .TH => "TH"
  | .TJ => "TJ"
  | .TK => "TK"
  | .TL => "TL"
  | .TM => "TM"
  | .TN => "TN"
  | .TO => "TO"
  | .TR => "TR"
  | .TT => "TT"
  | .TV => "TV"
  | .TW => "TW"
  | .TZ => "TZ"
  | .UA => "UA"
  | .UG => "UG"
  | .UM => "UM"
  | .US => "US"
  | .UY => "UY"
  | .UZ => "UZ"
  | .VA => "VA"
  | .VC => "VC"
  | .VE => "VE"
  | .VG => "VG"
  | .VI => "VI"
  | .VN => "VN"
  | .VU => "VU"
  | .WF => "WF"
  | .WS => "WS"
  | .YE => "YE"
  | .YT => "YT"
  | .ZA => "ZA"
  | .ZM => "ZM"
  | .ZW => "ZW"
  | .XK => "XK"

def Iso3166.all : List Iso3166 := [.AD, .AE, .AF, .AG, .AI, .AL, .AM, .AO, .AQ, .AR, .AS, .AT, .AU, .AW, .AX, .AZ, .BA, .BB, .BD, .BE, .BF, .BG, .BH, .BI, .BJ, .BL, .BM, .BN, .BO, .BQ, .BR, .BS, .BT, .BV, .BW, .BY, .BZ, .CA, .CC, .CD, .CF, .CG, .CH, .CI, .CK, .CL, .CM, .CN, .CO, .CR, .CU, .CV, .CW, .CX, .CY, .CZ, .DE, .DJ, .DK, .DM, .DO, .DZ, .EC, .EE, .EG, .EH, .ER, .ES, .ET, .FI, .FJ, .FK, .FM, .FO, .FR, .GA, .GB, .GD, .GE, .GF, .GG, .GH, .GI, .GL, .GM, .GN, .GP, .GQ, .GR, .GS, .GT, .GU, .GW, .GY, .HK, .HM, .HN, .HR, .HT, .HU, .ID, .IE, .IL, .IM, .IN, .IO, .IQ, .IR, .IS, .IT, .JE, .JM, .JO, .JP, .KE, .KG, .KH, .KI, .KM, .KN, .KP, .KR, .KW, .KY, .KZ, .LA, .LB, .LC, .LI, .LK, .LR, .LS, .LT, .LU, .LV, .LY, .MA, .MC, .MD, .ME, .MF, .MG, .MH, .MK, .ML, .MM, .MN, .MO, .MP, .MQ, .MR, .MS, .MT, .MU, .MV, .MW, .MX, .MY, .MZ, .NA, .NC, .NE, .NF, .NG, .NI, .NL, .NO, .NP, .NR, .NU, .NZ, .OM, .PA, .PE, .PF, .PG, .PH, .PK, .PL, .PM, .PN, .PR, .PS, .PT, .PW, .PY, .QA, .RE, .RO, .RS, .RU, .RW, .SA, .SB, .SC, .SD, .SE, .SG, .SH, .SI, .SJ, .SK, .SL, .SM, .SN, .SO, .SR, .SS, .ST, .SV, .SX, .SY, .SZ, .TC, .TD, .TF, .TG, .TH, .TJ, .TK, .TL, .TM, .TN, .TO, .TR, .TT, .TV, .TW, .TZ, .UA, .UG, .UM, .US, .UY, .UZ, .VA, .VC, .VE, .VG, .VI, .VN, .VU, .WF, .WS, .YE, .YT, .ZA, .ZM, .ZW, .XK]

def Iso3166.ofCode? (s : String) : Option Iso3166 := Iso3166.all.find? (·.code == s)

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
theorem Iso3166.code_ofCode? {s : String} {c : Iso3166} (h : Iso3166.ofCode? s = some c) : c.code = s := by
  unfold Iso3166.ofCode? at h
  have := List.find?_some h
  simpa using this

-- provenance: regression (every code reads back as itself; 250 distinct codes)
#guard Iso3166.all.all (fun c => Iso3166.ofCode? c.code == some c) && Iso3166.all.length == 250 &&
  (Iso3166.all.map Iso3166.code).eraseDups.length == 250

/-- A country code from the input: absent (no key or `""`), a code, or text that is not one. -/
inductive CountryIn where
  | absent
  | code (c : Iso3166)
  | bad (text : String)
  deriving Repr, Inhabited, DecidableEq

def CountryIn.ofString (s : String) : CountryIn :=
  if s = "" then .absent else match Iso3166.ofCode? s with | some c => .code c | none => .bad s

def CountryIn.text : CountryIn → String
  | .absent => "" | .code c => c.code | .bad s => s

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
theorem CountryIn.text_ofString (s : String) : (CountryIn.ofString s).text = s := by
  unfold CountryIn.ofString
  split
  · rename_i h; simp [CountryIn.text, h]
  · split
    · rename_i c hc; simp only [CountryIn.text]; exact Iso3166.code_ofCode? hc
    · rfl

end TaxKernel.Global
