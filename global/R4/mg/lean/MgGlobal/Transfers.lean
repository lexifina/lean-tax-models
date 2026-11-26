import R4Common

/-! # MG 2025: Transfers (P3-P7; generated from specs/pkgs/mg.json)

Droits de mutation à titre gratuit (CGI art. 02.03.25 (successions: fixed duties, collection suspended; gifts 5 %, direct descendants a fixed Ar 40 000) [text version: CGI, édition 2025 incorporating the LFI 2025 (Loi de finances initiale 2025)]): art. 02.03.25: "I - La mutation par décès en ligne directe ascendante et descendante et entre époux est soumise à un droit fixe de Ar 10 000,00 par héritier ... La perception des droits sur la déclaration de succession, sur les actes de partage issus d'une succession est suspendue. ... II - La mutation à titre gratuit entre vifs est soumise à un droit de 5p.100. Toutefois, il n'est dû qu'un droit fixe de Ar 40 000 par donataire pour la mutation en ligne directe descendante." -/

namespace MgGlobal
open TaxKernel TaxKernel.Global

def mutGratuitLegacy : Family :=
  R4.estateFlatFamily "Droits de mutation à titre gratuit" [] [(.child, 0), (.grandchild, 0)] 0 500 0 "CGI art. 02.03.25 (successions: fixed duties, collection suspended; gifts 5 %, direct descendants a fixed Ar 40 000) [text version: CGI, édition 2025 incorporating the LFI 2025 (Loi de finances initiale 2025)]"

/-- CGI LFI2025 Article02.03.25II: fixedMGA40000 per direct-descendant donee.
Official 2025 held code, authority https://www.impots.mg/; exact PDF download URL open. -/
def mutGratuit : Family :=
  { mutGratuitLegacy with
    run := fun args g prev =>
      if g.year != 2025 then mutGratuitLegacy.run args g prev else
      g.transfers.zipIdx.map fun (t, i) =>
        let descendantGift := t.kind == .gift && ([Relation.child, .grandchild].contains t.relation)
        charge .estate "Droits de mutation à titre gratuit" t.statutoryValue id
          (fun v => if descendantGift then 40000 else
            if t.kind == .gift then divR .down (500 * pos v) BP else 0)
          (event := s!"transfer {i + 1} ({if t.kind == .gift then "gift" else "inheritance"})")
          (statute := "CGI LFI2025 Article02.03.25I/II; https://www.impots.mg/") }

def descendantGiftT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 1000000, relation := .child }] }
#guard ((mutGratuit.run [] descendantGiftT []).map (·.due)) == [40000]
#guard ((mutGratuit.run [] { descendantGiftT with year := 2026 } []).map (·.due)) == [0]

def mutGratuitT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 1000000, relation := .unrelated }] }
#guard ((mutGratuit.run [] mutGratuitT []).map (·.due)) == [0]

def transfersNotes (g : CanonGlobal) : List String :=
  if g.year == 2025 then (if g.transfers.isEmpty then [] else ["CGI LFI2025 Art02.03.25I/II: ordinary inheritance collection suspended; gifts5%, direct-descendant gifts fixedMGA40000 per donee; whole-enterprise provisions require separate facts"]) else
  (if !(g.transfers.isEmpty && g.assets.isEmpty) then ["CGI art. 02.03.25: inheritances carry only fixed duties whose collection is suspended (0 here); gifts 5 %; the fixed Ar 40 000 per direct-descendant donee is not added"] else [])

end MgGlobal
