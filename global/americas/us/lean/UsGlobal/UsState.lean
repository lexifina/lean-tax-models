/-!
# UsGlobal.UsState (L057, reviewer D5 2026-12-12)
The jurisdiction a US state parameter record is for: the 50 states, DC and the 5 inhabited territories by USPS code.
The parameter records (`StateParams`, `SalesParams`, `PayrollParams`, `PropertyParams`, `EstateParams`, `ExciseParams`)
held the code as a String that the engines compared with literals (`p.state == "AR"`); a misspelt code matched nothing.
-/
namespace UsGlobal

inductive UsState where
  | AL | AK | AZ | AR | CA | CO | CT | DE | FL | GA | HI | ID | IL | IN | IA | KS | KY | LA | ME | MD | MA | MI | MN | MS | MO | MT | NE | NV | NH | NJ | NM | NY | NC | ND | OH | OK | OR | PA | RI | SC | SD | TN | TX | UT | VT | VA | WA | WV | WI | WY | DC | PR | VI | GU | AS | MP
  deriving Repr, Inhabited, DecidableEq, BEq, Hashable

def UsState.code : UsState → String
  | .AL => "AL"
  | .AK => "AK"
  | .AZ => "AZ"
  | .AR => "AR"
  | .CA => "CA"
  | .CO => "CO"
  | .CT => "CT"
  | .DE => "DE"
  | .FL => "FL"
  | .GA => "GA"
  | .HI => "HI"
  | .ID => "ID"
  | .IL => "IL"
  | .IN => "IN"
  | .IA => "IA"
  | .KS => "KS"
  | .KY => "KY"
  | .LA => "LA"
  | .ME => "ME"
  | .MD => "MD"
  | .MA => "MA"
  | .MI => "MI"
  | .MN => "MN"
  | .MS => "MS"
  | .MO => "MO"
  | .MT => "MT"
  | .NE => "NE"
  | .NV => "NV"
  | .NH => "NH"
  | .NJ => "NJ"
  | .NM => "NM"
  | .NY => "NY"
  | .NC => "NC"
  | .ND => "ND"
  | .OH => "OH"
  | .OK => "OK"
  | .OR => "OR"
  | .PA => "PA"
  | .RI => "RI"
  | .SC => "SC"
  | .SD => "SD"
  | .TN => "TN"
  | .TX => "TX"
  | .UT => "UT"
  | .VT => "VT"
  | .VA => "VA"
  | .WA => "WA"
  | .WV => "WV"
  | .WI => "WI"
  | .WY => "WY"
  | .DC => "DC"
  | .PR => "PR"
  | .VI => "VI"
  | .GU => "GU"
  | .AS => "AS"
  | .MP => "MP"

def UsState.all : List UsState := [.AL, .AK, .AZ, .AR, .CA, .CO, .CT, .DE, .FL, .GA, .HI, .ID, .IL, .IN, .IA, .KS, .KY, .LA, .ME, .MD, .MA, .MI, .MN, .MS, .MO, .MT, .NE, .NV, .NH, .NJ, .NM, .NY, .NC, .ND, .OH, .OK, .OR, .PA, .RI, .SC, .SD, .TN, .TX, .UT, .VT, .VA, .WA, .WV, .WI, .WY, .DC, .PR, .VI, .GU, .AS, .MP]

def UsState.ofCode? (s : String) : Option UsState := UsState.all.find? (·.code == s)

instance : ToString UsState := ⟨UsState.code⟩

-- provenance: regression (every code reads back as its state; 56 distinct codes)
#guard UsState.all.all (fun s => UsState.ofCode? s.code == some s) && UsState.all.length == 56 &&
  (UsState.all.map UsState.code).eraseDups.length == 56

end UsGlobal
