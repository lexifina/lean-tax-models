import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Tunisia 2025: registration duties on property sales (4400) and on gifts and successions (4300)

Code des droits d'enregistrement et de timbre, DGELF edition 2025 (jibaya.tn, uploaded 29/04/2025,
`law/tn_cdet_2025.pdf` + `.txt`):
* art. 20, "Biens immeubles", 1): sales and all acts transferring for consideration the ownership, usufruct or bare
  ownership of immovable property: **5 %**; 4) building land for individual dwellings 1 / 2 / 3 / 5 % by area (up to
  120, 300, 600 m², above; not computed: area); 3) exchanges 2,5 %. Due from the buyer (art. 4 of the Code: the
  acquirer).
* art. 20, 16) donations and successions: between ascendants and descendants and between spouses 2,5 %; between
  brothers and sisters 5 %; uncles, aunts, nephews, nieces, great-uncles and cousins 25 %; relatives beyond the fourth
  degree and non-relatives 35 %.
* art. 23, 18 ter (Law 2006-69): gifts between ascendants and descendants and between spouses bear only the fixed duty
  (30 dinars), not the proportional duty (taken as 0).
* art. 51-I: on successions, an abatement of 5 000 dinars per living child, dependent ascendant and surviving spouse, at
  most 30 000 dinars per estate (applied as 5 000 per direct-line or spouse heir; the estate cap not applied).
Relations: spouse, child, grandchild, parent -> 2,5 %; sibling 5 %; nieceNephew and otherRelative 25 % (relatives
beyond the fourth degree would be 35 %); unrelated and charity 35 %. **Grade A** (statute text read).
-/

namespace TnGlobal
open TaxKernel TaxKernel.Global R5Common

def mutation : TransferDuty := { name := "droit d'enregistrement (mutation d'immeubles)", sched := Schedule.flat 500 }

-- provenance: property (well-formedness of the parameter record)
theorem mutation_valid : TaxKernel.Global.TransferDuty.wf mutation = true := by decide

def relClass : Relation → Nat
  | .spouse | .child | .grandchild | .parent => 0
  | .sibling => 1
  | .nieceNephew | .otherRelative => 2
  | _ => 3

def successions : InheritanceTax :=
  { name := "droits de mutation par décès", classOf := relClass,
    classes := [{ allowance := 5000, sched := Schedule.flat 250 }, { allowance := 0, sched := Schedule.flat 500 },
                { allowance := 0, sched := Schedule.flat 2500 }, { allowance := 0, sched := Schedule.flat 3500 }] }

-- provenance: property (well-formedness of the parameter record)
theorem successions_valid : TaxKernel.Global.InheritanceTax.wf successions = true := by decide

def donations : InheritanceTax :=
  { name := "droits de donation", classOf := relClass, exemptRelations := [.spouse, .child, .grandchild, .parent],
    classes := [{ allowance := 0, sched := Schedule.flat 250 }, { allowance := 0, sched := Schedule.flat 500 },
                { allowance := 0, sched := Schedule.flat 2500 }, { allowance := 0, sched := Schedule.flat 3500 }] }

-- provenance: property (well-formedness of the parameter record)
theorem donations_valid : TaxKernel.Global.InheritanceTax.wf donations = true := by decide

/-- CDET art. 22: minimum principal registration duty of TND 40.
Official DGELF edition updated 1 January 2025 (read 26 November 2026):
https://jibaya.tn/wp-content/uploads/2025/04/Code-des-Droits-dEnregistrement-et-de-Timbre-2025.pdf
This applies to positive ordinary non-close acquisitions. The interaction with
close-family fixed gifts and inheritance abatements remains separately unpriced. -/
def principalCharges (tax : InheritanceTax) (ts : List Transfer) (statute : String) : List Charge :=
  ts.flatMap fun t =>
    let cs := tax.charges [t] statute
    if t.statutoryValue > 0 && !([Relation.spouse, .child, .grandchild, .parent].contains t.relation) then
      cs.map fun c =>
        { c with
          gross := max 40 c.gross
          due := max 40 c.due
          statute := c.statute ++ "; CDET art. 22 (minimum TND 40)" }
    else cs

/-- Droit d'inscription foncière on the purchase of a registered property (2 Dec 2026). Loi n° 80-88 du 31 décembre
1980 art. 26 (as amended by loi n° 81-100 art. 25; printed in the 2025 edition of the Code des droits
d'enregistrement et de timbre, p. 135): «Le droit proportionnel perçu à l'occasion de toute inscription sur le livre
foncier, relative à la constitution ou à la mutation de tout droit réel immobilier ... est fixé sauf dispositions
légales contraires à un pour cent (1%) de la valeur du droit réel concerné avec un minimum de perception de (5)
dinars». The purchase is taken as one of property entered in the land register; exemptions and fixed-rate cases are
not inputs. -/
def inscriptionFonciere : TransferDuty := { name := "droit d'inscription foncière", sched := Schedule.flat 100 }

-- provenance: property (well-formedness of the parameter record)
theorem inscriptionFonciere_valid : TaxKernel.Global.TransferDuty.wf inscriptionFonciere = true := by decide

def inscriptionCharges (ps : List Purchase) : List Charge :=
  (inscriptionFonciere.charges ps "Loi n° 80-88 du 31 décembre 1980 art. 26 (1 % de la valeur du droit réel inscrit au livre foncier, minimum 5 dinars)").map
    fun c => if c.due > 0 && c.due < 5 then { c with due := 5 } else c

def transfers : Family :=
  { name := "4400 droits de mutation d'immeubles, 4300 donations et successions", covers := [.transactions, .estate],
    run := fun _ g _ =>
      mutation.charges g.purchases "CDET art. 20, biens immeubles 1) (5 %)"
      ++ inscriptionCharges g.purchases
      ++ principalCharges successions (g.transfers.filter (·.kind != .gift)) "CDET art. 20-16) (2,5 / 5 / 25 / 35 %), art. 51-I (5 000 dinars per direct-line or spouse heir)"
      ++ principalCharges donations (g.transfers.filter (·.kind == .gift)) "CDET art. 20-16) (5 / 25 / 35 %); art. 23-18 ter (direct line and spouses: fixed duty only)" }

def transfersUnsupported (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.kind == .land) then
    ["registration duty: building land for individual dwellings is 1-5 % by area (art. 20-4)); taken at 5 %"] else [])
  ++ (if !g.transfers.isEmpty then
    ["gift and succession duty: the 30 000-dinar estate cap of the art. 51 abatement, relatives beyond the fourth degree (35 %), the 30-dinar fixed duty on direct-line gifts and exempt beneficiaries not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mutation.amount { kind := .home, price := 300000 } == 15000
#guard successions.tax { kind := .inheritance, value := 105000, relation := .child } == 2500
#guard successions.tax { kind := .inheritance, value := 100000, relation := .sibling } == 5000
#guard donations.tax { kind := .gift, value := 100000, relation := .child } == 0
#guard donations.tax { kind := .gift, value := 100000, relation := .unrelated } == 35000

-- O3C literal pins: begin
-- provenance: statute (CDET successions/donations: nieces/nephews 25 %, unrelated 35 %, siblings 5 %: 25 % × 123456 = 30864; 35 % → 43209,6 → 43209; 5 % → 6172,8 → 6172)
#guard successions.tax { kind := .inheritance, value := 123456, relation := .nieceNephew } == 30864
#guard successions.tax { kind := .inheritance, value := 123456, relation := .unrelated } == 43209
#guard donations.tax { kind := .gift, value := 123456, relation := .sibling } == 6172
#guard donations.tax { kind := .gift, value := 123456, relation := .nieceNephew } == 30864
#guard donations.tax { kind := .gift, value := 123456, relation := .unrelated } == 43209
-- provenance: statute (Loi 80-88 art. 26: 1 % of the registered right: 1 % × 123457 = 1234,57 → 1234)
#guard inscriptionFonciere.amount { kind := .home, price := 123457 } == 1234
-- provenance: statute (CDET art. 22 minimum TND 40: sibling gift 5 % × 100 = 5 < 40 → 40)
#guard (principalCharges donations [{ kind := .gift, value := 100, relation := .sibling }] "s").map (fun c => (c.gross, c.due)) == [(40, 40)]
-- O3C literal pins: end

end TnGlobal
