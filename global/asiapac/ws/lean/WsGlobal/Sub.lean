import TaxKernel.Global2.InputVocab

/-!
# WsGlobal.Sub (L057, reviewer D20 2026-12-13)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The tables declare their `sub` with a
constructor of `WsSub` (`.text`); the rules read the text once into `WsSub` with `ofText` and compare constructors:
`unstated` is the empty text, any other text not listed is `other`, kept as given, and meets no constructor, exactly as it
met no literal before. A consumption line whose `sub` is not declared is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace WsGlobal

inductive WsSub where
  | unstated
  | «2402.1000»
  | «2402.2000»
  | «2402.9000»
  | «2403.1010»
  | «2403.1090»
  | «2403.1910»
  | «2403.1920»
  | «2403.1930»
  | «2403.1940»
  | «2403.1990»
  | «chewingTobacco»
  | «cigar»
  | «otherSmokingTobacco»
  | «rollYourOwnTobacco»
  | «stickTobacco»
  | «twistOrStickTobacco»
  | «twistTobacco»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def WsSub.ofText : String → WsSub
  | "" => .unstated
  | "2402.1000" => .«2402.1000»
  | "2402.2000" => .«2402.2000»
  | "2402.9000" => .«2402.9000»
  | "2403.1010" => .«2403.1010»
  | "2403.1090" => .«2403.1090»
  | "2403.1910" => .«2403.1910»
  | "2403.1920" => .«2403.1920»
  | "2403.1930" => .«2403.1930»
  | "2403.1940" => .«2403.1940»
  | "2403.1990" => .«2403.1990»
  | "chewingTobacco" => .«chewingTobacco»
  | "cigar" => .«cigar»
  | "otherSmokingTobacco" => .«otherSmokingTobacco»
  | "rollYourOwnTobacco" => .«rollYourOwnTobacco»
  | "stickTobacco" => .«stickTobacco»
  | "twistOrStickTobacco" => .«twistOrStickTobacco»
  | "twistTobacco" => .«twistTobacco»
  | t => .other t

def WsSub.text : WsSub → String
  | .unstated => ""
  | .«2402.1000» => "2402.1000"
  | .«2402.2000» => "2402.2000"
  | .«2402.9000» => "2402.9000"
  | .«2403.1010» => "2403.1010"
  | .«2403.1090» => "2403.1090"
  | .«2403.1910» => "2403.1910"
  | .«2403.1920» => "2403.1920"
  | .«2403.1930» => "2403.1930"
  | .«2403.1940» => "2403.1940"
  | .«2403.1990» => "2403.1990"
  | .«chewingTobacco» => "chewingTobacco"
  | .«cigar» => "cigar"
  | .«otherSmokingTobacco» => "otherSmokingTobacco"
  | .«rollYourOwnTobacco» => "rollYourOwnTobacco"
  | .«stickTobacco» => "stickTobacco"
  | .«twistOrStickTobacco» => "twistOrStickTobacco"
  | .«twistTobacco» => "twistTobacco"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def WsSub.declared : WsSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def WsSub.vocab : List String := ["2402.1000", "2402.2000", "2402.9000", "2403.1010", "2403.1090", "2403.1910", "2403.1920", "2403.1930", "2403.1940", "2403.1990", "chewingTobacco", "cigar", "otherSmokingTobacco", "rollYourOwnTobacco", "stickTobacco", "twistOrStickTobacco", "twistTobacco"]

/-- L057 (reviewer D20): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "WsSub (the sub-categories this model's rules and tables name)"
    (fun t => (WsSub.ofText t).declared) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard WsSub.vocab.all (fun t => (WsSub.ofText t).text == t && (WsSub.ofText t).declared)
  && (WsSub.vocab.map WsSub.ofText).eraseDups.length == WsSub.vocab.length
  && WsSub.ofText "" == .unstated && WsSub.ofText "zz-not-a-sub-D20" == .other "zz-not-a-sub-D20"
  && !(WsSub.ofText "zz-not-a-sub-D20").declared

end WsGlobal
