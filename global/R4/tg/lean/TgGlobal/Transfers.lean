import R4Common

/-! # TG 2025: Transfers (P3-P7; generated from specs/pkgs/tg.json)

Droits de mutation à titre gratuit (successions, donations) (CGI art. 419 (tariff by share), art. 420 (10 000 000 F abatement), art. 414 (gifts: same tariff without abatements)): art. 419: "Les droits de mutation par décès sont fixés aux tarifs ci-après pour la part nette recueillie par chaque ayant droit": fractions 1-2 000 000, 2 000 001-5 000 000, 5 000 001-10 000 000, 10 000 001-50 000 000, above 50 000 000 F: direct line and spouses 2/4/6/8/10 %; brothers and sisters 8/10/12/15/18 %; 3rd-4th degree 12/14/17/20/22 %; beyond and non-relatives 25/30/35/40/45 % (column order checked on the pdftotext -layout page). art. 420: "un abattement de dix millions (10 000 000) de francs CFA sur la part du conjoint survivant, sur la part du ou des ascendants à charge du défunt et sur la part de chacun des enfants ... dans la limite maximum de six (06) enfants". art. 414: gifts are liquidated on the art. 419 tariff "sans application des abattements", reduced by 25 % for gifts by marriage contract and donations-partages. -/

namespace TgGlobal
open TaxKernel TaxKernel.Global

def successionBase : Family :=
  R4.estateBandFamily "Droits de mutation à titre gratuit (successions, donations)" [([.child, .spouse, .grandchild, .parent], [(2000000, 200), (5000000, 400), (10000000, 600), (50000000, 800)], 1000), ([.sibling], [(2000000, 800), (5000000, 1000), (10000000, 1200), (50000000, 1500)], 1800), ([.nieceNephew, .otherRelative], [(2000000, 1200), (5000000, 1400), (10000000, 1700), (50000000, 2000)], 2200)] ([(2000000, 2500), (5000000, 3000), (10000000, 3500), (50000000, 4000)], 4500) [.spouse, .child, .parent] 10000000 false "CGI art. 419 (tariff by share), art. 420 (10 000 000 F abatement), art. 414 (gifts: same tariff without abatements)"

/-- CGI art. 415, 2nd paragraph: « La perception est effectuée en ajoutant à la valeur des biens compris dans la
donation celle des biens qui ont fait l'objet de donations antérieures en considérant ceux de ces biens dont la
transmission n'a pas été encore assujettie au droit ... comme inclus dans les tranches les plus élevées »: a gift with
`prior` gifts of the same donor bears the duty on the total less the duty on the earlier gifts. -/
def succession : Family :=
  { successionBase with run := fun args g prev =>
      let dueOf (t : Transfer) (v : Int) : Int :=
        sumInts ((successionBase.run args { g with transfers := [{ t with value := v, assessed := -1, prior := [] }] } prev).map (·.due))
      (successionBase.run args g prev).map fun c =>
        match g.transfers.zipIdx.find? (fun (t, i) => t.kind == .gift && !t.prior.isEmpty && c.event == s!"transfer {i + 1} (gift)") with
        | some (t, _) =>
          let p := sumInts (t.prior.map (·.1))
          let d := dueOf t (t.statutoryValue + p) - dueOf t p
          { c with gross := d, due := d, credit := 0, statute := c.statute ++ "; art. 415: donations antérieures ajoutées (droit sur le cumul moins droit sur les donations antérieures)" }
        | none => c }

def successionT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 100000000, relation := .child }, { kind := .inheritance, value := 100000000, relation := .sibling }, { kind := .inheritance, value := 100000000, relation := .nieceNephew }, { kind := .inheritance, value := 100000000, relation := .unrelated }] }
#guard ((succession.run [] successionT []).map (·.due)) == [7660000, 16060000, 20510000, 41650000]

def transfersNotes (g : CanonGlobal) : List String :=
  (if !(g.transfers.isEmpty && g.assets.isEmpty) then ["CGI art. 419-420: otherRelative taken as 3rd-4th degree; the parent abatement assumes a dependent ascendant; the 25 % reduction for marriage-contract gifts not applied"] else [])

end TgGlobal
