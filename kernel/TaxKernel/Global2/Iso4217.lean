import TaxKernel.Global

/-!
# TaxKernel.Global2.Iso4217 (L057, reviewer D6 2026-12-12): ISO 4217 currency codes

The currency of an exchange rate, a tariff line or a vehicle tax in a foreign currency was a String compared with
text (`r.currency == cur`, `l.currency == ""`). It is now `Iso4217`: the alphabetic codes of the ISO 4217 list (active
codes, funds codes and the X-codes, with HRK, SLL and ZWL still found in rules of 2025-26). A code a rule names is
checked when the model compiles; an `"fxRates"` key that is not one is never looked up, so an amount in a currency
with no declared rate stays not computed and is reported (`fxRates.<code>`, grade C), never matched by text.
-/

namespace TaxKernel.Global

/-- An ISO 4217 alphabetic currency code. -/
inductive Iso4217 where
  | AED | AFN | ALL | AMD | ANG | AOA | ARS | AUD | AWG | AZN | BAM | BBD | BDT | BGN | BHD | BIF | BMD | BND | BOB | BOV
  | BRL | BSD | BTN | BWP | BYN | BZD | CAD | CDF | CHE | CHF | CHW | CLF | CLP | CNY | COP | COU | CRC | CUC | CUP | CVE
  | CZK | DJF | DKK | DOP | DZD | EGP | ERN | ETB | EUR | FJD | FKP | GBP | GEL | GHS | GIP | GMD | GNF | GTQ | GYD | HKD
  | HNL | HRK | HTG | HUF | IDR | ILS | INR | IQD | IRR | ISK | JMD | JOD | JPY | KES | KGS | KHR | KMF | KPW | KRW | KWD
  | KYD | KZT | LAK | LBP | LKR | LRD | LSL | LYD | MAD | MDL | MGA | MKD | MMK | MNT | MOP | MRU | MUR | MVR | MWK | MXN
  | MXV | MYR | MZN | NAD | NGN | NIO | NOK | NPR | NZD | OMR | PAB | PEN | PGK | PHP | PKR | PLN | PYG | QAR | RON | RSD
  | RUB | RWF | SAR | SBD | SCR | SDG | SEK | SGD | SHP | SLE | SLL | SOS | SRD | SSP | STN | SVC | SYP | SZL | THB | TJS
  | TMT | TND | TOP | TRY | TTD | TWD | TZS | UAH | UGX | USD | USN | UYI | UYU | UYW | UZS | VED | VES | VND | VUV | WST
  | XAF | XAG | XAU | XBA | XBB | XBC | XBD | XCD | XCG | XDR | XOF | XPD | XPF | XPT | XSU | XTS | XUA | XXX | YER | ZAR
  | ZMW | ZWG | ZWL
  deriving Repr, Inhabited, DecidableEq, Hashable

def Iso4217.code : Iso4217 → String
  | .AED => "AED"
  | .AFN => "AFN"
  | .ALL => "ALL"
  | .AMD => "AMD"
  | .ANG => "ANG"
  | .AOA => "AOA"
  | .ARS => "ARS"
  | .AUD => "AUD"
  | .AWG => "AWG"
  | .AZN => "AZN"
  | .BAM => "BAM"
  | .BBD => "BBD"
  | .BDT => "BDT"
  | .BGN => "BGN"
  | .BHD => "BHD"
  | .BIF => "BIF"
  | .BMD => "BMD"
  | .BND => "BND"
  | .BOB => "BOB"
  | .BOV => "BOV"
  | .BRL => "BRL"
  | .BSD => "BSD"
  | .BTN => "BTN"
  | .BWP => "BWP"
  | .BYN => "BYN"
  | .BZD => "BZD"
  | .CAD => "CAD"
  | .CDF => "CDF"
  | .CHE => "CHE"
  | .CHF => "CHF"
  | .CHW => "CHW"
  | .CLF => "CLF"
  | .CLP => "CLP"
  | .CNY => "CNY"
  | .COP => "COP"
  | .COU => "COU"
  | .CRC => "CRC"
  | .CUC => "CUC"
  | .CUP => "CUP"
  | .CVE => "CVE"
  | .CZK => "CZK"
  | .DJF => "DJF"
  | .DKK => "DKK"
  | .DOP => "DOP"
  | .DZD => "DZD"
  | .EGP => "EGP"
  | .ERN => "ERN"
  | .ETB => "ETB"
  | .EUR => "EUR"
  | .FJD => "FJD"
  | .FKP => "FKP"
  | .GBP => "GBP"
  | .GEL => "GEL"
  | .GHS => "GHS"
  | .GIP => "GIP"
  | .GMD => "GMD"
  | .GNF => "GNF"
  | .GTQ => "GTQ"
  | .GYD => "GYD"
  | .HKD => "HKD"
  | .HNL => "HNL"
  | .HRK => "HRK"
  | .HTG => "HTG"
  | .HUF => "HUF"
  | .IDR => "IDR"
  | .ILS => "ILS"
  | .INR => "INR"
  | .IQD => "IQD"
  | .IRR => "IRR"
  | .ISK => "ISK"
  | .JMD => "JMD"
  | .JOD => "JOD"
  | .JPY => "JPY"
  | .KES => "KES"
  | .KGS => "KGS"
  | .KHR => "KHR"
  | .KMF => "KMF"
  | .KPW => "KPW"
  | .KRW => "KRW"
  | .KWD => "KWD"
  | .KYD => "KYD"
  | .KZT => "KZT"
  | .LAK => "LAK"
  | .LBP => "LBP"
  | .LKR => "LKR"
  | .LRD => "LRD"
  | .LSL => "LSL"
  | .LYD => "LYD"
  | .MAD => "MAD"
  | .MDL => "MDL"
  | .MGA => "MGA"
  | .MKD => "MKD"
  | .MMK => "MMK"
  | .MNT => "MNT"
  | .MOP => "MOP"
  | .MRU => "MRU"
  | .MUR => "MUR"
  | .MVR => "MVR"
  | .MWK => "MWK"
  | .MXN => "MXN"
  | .MXV => "MXV"
  | .MYR => "MYR"
  | .MZN => "MZN"
  | .NAD => "NAD"
  | .NGN => "NGN"
  | .NIO => "NIO"
  | .NOK => "NOK"
  | .NPR => "NPR"
  | .NZD => "NZD"
  | .OMR => "OMR"
  | .PAB => "PAB"
  | .PEN => "PEN"
  | .PGK => "PGK"
  | .PHP => "PHP"
  | .PKR => "PKR"
  | .PLN => "PLN"
  | .PYG => "PYG"
  | .QAR => "QAR"
  | .RON => "RON"
  | .RSD => "RSD"
  | .RUB => "RUB"
  | .RWF => "RWF"
  | .SAR => "SAR"
  | .SBD => "SBD"
  | .SCR => "SCR"
  | .SDG => "SDG"
  | .SEK => "SEK"
  | .SGD => "SGD"
  | .SHP => "SHP"
  | .SLE => "SLE"
  | .SLL => "SLL"
  | .SOS => "SOS"
  | .SRD => "SRD"
  | .SSP => "SSP"
  | .STN => "STN"
  | .SVC => "SVC"
  | .SYP => "SYP"
  | .SZL => "SZL"
  | .THB => "THB"
  | .TJS => "TJS"
  | .TMT => "TMT"
  | .TND => "TND"
  | .TOP => "TOP"
  | .TRY => "TRY"
  | .TTD => "TTD"
  | .TWD => "TWD"
  | .TZS => "TZS"
  | .UAH => "UAH"
  | .UGX => "UGX"
  | .USD => "USD"
  | .USN => "USN"
  | .UYI => "UYI"
  | .UYU => "UYU"
  | .UYW => "UYW"
  | .UZS => "UZS"
  | .VED => "VED"
  | .VES => "VES"
  | .VND => "VND"
  | .VUV => "VUV"
  | .WST => "WST"
  | .XAF => "XAF"
  | .XAG => "XAG"
  | .XAU => "XAU"
  | .XBA => "XBA"
  | .XBB => "XBB"
  | .XBC => "XBC"
  | .XBD => "XBD"
  | .XCD => "XCD"
  | .XCG => "XCG"
  | .XDR => "XDR"
  | .XOF => "XOF"
  | .XPD => "XPD"
  | .XPF => "XPF"
  | .XPT => "XPT"
  | .XSU => "XSU"
  | .XTS => "XTS"
  | .XUA => "XUA"
  | .XXX => "XXX"
  | .YER => "YER"
  | .ZAR => "ZAR"
  | .ZMW => "ZMW"
  | .ZWG => "ZWG"
  | .ZWL => "ZWL"

def Iso4217.all : List Iso4217 := [.AED, .AFN, .ALL, .AMD, .ANG, .AOA, .ARS, .AUD, .AWG, .AZN, .BAM, .BBD, .BDT, .BGN, .BHD, .BIF, .BMD, .BND, .BOB, .BOV, .BRL, .BSD, .BTN, .BWP, .BYN, .BZD, .CAD, .CDF, .CHE, .CHF, .CHW, .CLF, .CLP, .CNY, .COP, .COU, .CRC, .CUC, .CUP, .CVE, .CZK, .DJF, .DKK, .DOP, .DZD, .EGP, .ERN, .ETB, .EUR, .FJD, .FKP, .GBP, .GEL, .GHS, .GIP, .GMD, .GNF, .GTQ, .GYD, .HKD, .HNL, .HRK, .HTG, .HUF, .IDR, .ILS, .INR, .IQD, .IRR, .ISK, .JMD, .JOD, .JPY, .KES, .KGS, .KHR, .KMF, .KPW, .KRW, .KWD, .KYD, .KZT, .LAK, .LBP, .LKR, .LRD, .LSL, .LYD, .MAD, .MDL, .MGA, .MKD, .MMK, .MNT, .MOP, .MRU, .MUR, .MVR, .MWK, .MXN, .MXV, .MYR, .MZN, .NAD, .NGN, .NIO, .NOK, .NPR, .NZD, .OMR, .PAB, .PEN, .PGK, .PHP, .PKR, .PLN, .PYG, .QAR, .RON, .RSD, .RUB, .RWF, .SAR, .SBD, .SCR, .SDG, .SEK, .SGD, .SHP, .SLE, .SLL, .SOS, .SRD, .SSP, .STN, .SVC, .SYP, .SZL, .THB, .TJS, .TMT, .TND, .TOP, .TRY, .TTD, .TWD, .TZS, .UAH, .UGX, .USD, .USN, .UYI, .UYU, .UYW, .UZS, .VED, .VES, .VND, .VUV, .WST, .XAF, .XAG, .XAU, .XBA, .XBB, .XBC, .XBD, .XCD, .XCG, .XDR, .XOF, .XPD, .XPF, .XPT, .XSU, .XTS, .XUA, .XXX, .YER, .ZAR, .ZMW, .ZWG, .ZWL]

def Iso4217.ofCode? (s : String) : Option Iso4217 := Iso4217.all.find? (·.code == s)

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
theorem Iso4217.code_ofCode? {s : String} {c : Iso4217} (h : Iso4217.ofCode? s = some c) : c.code = s := by
  unfold Iso4217.ofCode? at h
  have := List.find?_some h
  simpa using this

-- provenance: regression (every code reads back as itself; 183 distinct codes)
#guard Iso4217.all.all (fun c => Iso4217.ofCode? c.code == some c) && Iso4217.all.length == 183 &&
  (Iso4217.all.map Iso4217.code).eraseDups.length == 183

/-- An optional currency as text (`""`: the model's own currency). -/
def Iso4217.textOpt : Option Iso4217 → String
  | none => ""
  | some c => c.code

end TaxKernel.Global
