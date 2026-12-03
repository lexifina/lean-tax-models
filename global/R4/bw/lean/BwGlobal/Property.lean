import R4Common

/-! # BW 2025: Property (P3-P7; generated from specs/pkgs/bw.json)

Transfer duty on acquisitions of immovable property by citizens (5 % of the value above P1 500 000) (Transfer Duty Act Cap. 53:01 as amended by the Transfer Duty (Amendment) Act 2023 (in force 3 May 2023), per the BURS public notice (copy of 2023-05-09, citizen exemption threshold raised from P1 000 000 to P1 500 000) and the BURS declaration form 'Transfer of immovable property' (computation 'Citizen @ 5% ((value less P1M)*5%)'). Act text not read (official secondary). Liability: the transferee): BURS notice 2023: 'Increase in the exemption threshold on transfer of immovable property by citizens from P1,000,000 to P1,500,000'; 'Reduction on the rate of transfer duty by non-citizens from 30 per cent to a progressive rate of 10 per cent for the first P2,000,000 and 15 per cent on the excess'. -/

namespace BwGlobal
open TaxKernel TaxKernel.Global

def transferDuty : Family :=
  let citName := "Transfer duty on acquisitions of immovable property by citizens (5 % of the value above P1 500 000)"
  let citStat := "Transfer Duty Act Cap. 53:01 ss. 2(4)(a)(i), 20(1)(t) (as amended by Transfer Duty (Amendment) Act, 2023, Act 5 of 2023, ss. 2(b), 4(a)(i), effective 3 May 2023): citizen 5 % above P1 500 000 exemption"
  let ncName := "Transfer duty on acquisitions of immovable property by non-citizens (10 % up to P2 000 000, 15 % above)"
  let ncStat := "Transfer Duty Act Cap. 53:01 s. 2(4)(a)(ii) (as substituted by Transfer Duty (Amendment) Act, 2023, Act 5 of 2023, s. 2(b), effective 3 May 2023): non-citizen 10 % up to P2 000 000 and 15 % on excess over P2 000 000"
  let fhName := "Transfer duty on acquisitions of immovable property by citizens (first-home exemption)"
  let fhStat := "Transfer Duty Act Cap. 53:01 s. 20(1)(w) (inserted by Act 24 of 2019, s. 14(f)): citizen acquiring residential property or undeveloped plot for the first time as own home is exempt"
  { name := s!"4400 {citName}", covers := [.transactions],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let pjs := arrField g.raw "purchases"
      (g.purchases.zipIdx.filter (fun (p, _) => ([.home, .realEstate, .land] : List AssetKind).contains p.kind)).map
        fun (p, i) =>
          let pj := (pjs[i]?).getD .null
          let nonCit := boolField pj "bwNonCitizen"
          let firstHome := !nonCit && boolField pj "bwCitizenFirstHome" &&
            ([.home, .land] : List AssetKind).contains p.kind
          let base := max p.price p.assessed
          if nonCit then
            charge .transactions ncName base id (fun y => R4.bandDuty [(2000000, 1000)] 1500 true 0 y)
              (event := s!"purchase {i + 1}") (level := .central) (statute := ncStat)
          else if firstHome then
            charge .transactions fhName base (fun _ => 0) (fun _ => 0)
              (event := s!"purchase {i + 1}") (level := .central) (statute := fhStat)
          else
            charge .transactions citName base id (fun y => R4.bandDuty [(1500000, 0)] 500 true 0 y)
              (event := s!"purchase {i + 1}") (level := .central) (statute := citStat) }

def transferDutyT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }, { kind := .home, price := 2500000 }] }
#guard ((transferDuty.run [] transferDutyT []).map (·.due)) == [0, 50000]
def transferDutyX : CanonGlobal := { id := "h", entity := .company, household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }, { kind := .home, price := 2500000 }] }
#guard ((transferDuty.run [] transferDutyX []).map (·.due)) == []

def propertyNotes (g : CanonGlobal) : List String :=
  []

end BwGlobal
