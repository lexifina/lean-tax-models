import AuGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
namespace AuGlobal.AssetTreatmentConcepts
open TaxKernel TaxKernel.Global Lean
def disposalEnabled : Bool := true
def transferEnabled : Bool := false
def purchaseEnabled : Bool := false
def js (g : CanonGlobal) (key : String) : List Json := (arrField g.raw key).toList
def marked (j : Json) (key : String) : Bool := boolField j key
def anyMarked (g : CanonGlobal) (array key : String) : Bool := (js g array).any fun j => marked j key
def disposalActive (g : CanonGlobal) : Bool := disposalEnabled && anyMarked g "disposals" "incomeTaxExempt"
def transferActive (g : CanonGlobal) : Bool := transferEnabled && anyMarked g "transfers" "estateTaxExempt"
def purchaseActive (g : CanonGlobal) : Bool := purchaseEnabled && anyMarked g "purchases" "transactionTaxExempt"
def active (g : CanonGlobal) : Bool := disposalActive g || transferActive g || purchaseActive g
def adjustDisposal (d : Disposal) (j : Json) : Disposal := if disposalEnabled && marked j "incomeTaxExempt" then { d with proceeds := d.cost + d.costs } else d
def adjustTransfer (t : Transfer) (j : Json) : Transfer := if transferEnabled && marked j "estateTaxExempt" then { t with value := 0, assessed := 0 } else t
def adjustPurchase (p : Purchase) (j : Json) : Purchase := if purchaseEnabled && marked j "transactionTaxExempt" then { p with price := 0, assessed := 0 } else p
def alignD : List Disposal → List Json → List Disposal | x::xs,j::jj => adjustDisposal x j::alignD xs jj | xs,_ => xs
def alignT : List Transfer → List Json → List Transfer | x::xs,j::jj => adjustTransfer x j::alignT xs jj | xs,_ => xs
def alignP : List Purchase → List Json → List Purchase | x::xs,j::jj => adjustPurchase x j::alignP xs jj | xs,_ => xs
def adjustDisposalJ (j : Json) : Json := if disposalEnabled && marked j "incomeTaxExempt" then j.setObjVal! TaxKernel.K.«proceeds».name (toJson (TaxKernel.K.«cost».int j + TaxKernel.K.«costs».int j)) else j
def adjustTransferJ (j : Json) : Json := if transferEnabled && marked j "estateTaxExempt" then (j.setObjVal! TaxKernel.K.«value».name (toJson (0:Int))).setObjVal! TaxKernel.K.«assessed».name (toJson (0:Int)) else j
def adjustPurchaseJ (j : Json) : Json := if purchaseEnabled && marked j "transactionTaxExempt" then (j.setObjVal! TaxKernel.K.«price».name (toJson (0:Int))).setObjVal! TaxKernel.K.«assessed».name (toJson (0:Int)) else j
def adjusted (g : CanonGlobal) : CanonGlobal :=
 let dj:=js g "disposals";let tj:=js g "transfers";let pj:=js g "purchases"
 let r1:=g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr (dj.map adjustDisposalJ).toArray)
 let r2:=r1.setObjVal! TaxKernel.K.«transfers».name (Json.arr (tj.map adjustTransferJ).toArray)
 let r3:=r2.setObjVal! TaxKernel.K.«purchases».name (Json.arr (pj.map adjustPurchaseJ).toArray)
 {g with disposals:=alignD g.disposals dj,transfers:=alignT g.transfers tj,purchases:=alignP g.purchases pj,raw:=r3}
def affected (g : CanonGlobal) (c : Charge) : Bool :=
 (disposalActive g && (c.oecd==.pit || c.oecd==.cit)) || (transferActive g && c.oecd==.estate) || (purchaseActive g && c.oecd==.transactions)
def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      if active g then
        let original := f.run args g previous
        let changed := f.run args (adjusted g) previous
        original.filter (fun c => !affected g c) ++ changed.filter (affected g)
      else f.run args g previous }
def wrap (m : GlobalModel) : GlobalModel := {m with families:=m.families.map wrapFamily}
def dated (d : DatedModel) : DatedModel := {base:=wrap d.base,years:=d.years.map wrap}
end AuGlobal.AssetTreatmentConcepts
