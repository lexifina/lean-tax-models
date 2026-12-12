import BwGlobal.Model
import TaxKernel.WellFormed

/-!
# Botswana 2026/27: capital transfer tax on gifts received (4300)

2026-11-30. Capital Transfer Tax Act Cap. 53:02 (eLaws consolidation through Act 19 of 2019 and S.I. 17 of 2020,
held `exchange/law/BW/bw_elaws_cap53_02_20261130.html`; BURS copy `bw_burs_ctt_act_20261130.txt`):
* s. 2: "chargeable disposal" means "(a) any gratuitous disposal of property"; "tax year" means "any period of 12 months
  commencing on the first day of July".
* s. 3 (1): tax "shall be charged on the aggregate taxable value of all chargeable disposals made by a donor to a donee
  in any tax year at the rates specified in the First Schedule"; s. 7: "The person liable for capital transfer tax
  shall be the donee."
* s. 4 (1): not chargeable in respect of "(a) the value of any property which is disposed of ... (ii) to or for the
  benefit of the donor's spouse during the lifetime of the spouse"; "(e) so much of the aggregate value of all casual
  gifts of not more than P5 000 donated to any person in any tax year".
* First Schedule para 1, "Person (other company)": "First P100 000 2 per cent; Next P200 000 3 per cent; Next P200 000
  4 per cent; Balance 5 per cent".
A gift (`transfers`, kind gift) received by a household member from anyone but a spouse is charged; the first P5 000
of a person's gifts in the year is exempt (s. 4 (1) (e)). The contract names no donor, so a person's gift records are
read as one donor's disposals: the bands run over their sum and each record bears its marginal tax.
Inheritances are not computed here: s. 6 (a) deducts the first P100 000 of the distributable estate shared among the
beneficiaries, and neither the estate nor the shares are inputs.
-/

namespace BwGlobal.Y2026
open TaxKernel TaxKernel.Global

def cttSched : Schedule := Schedule.ofList [(0, 200), (100000, 300), (300000, 400), (500000, 500)]

-- provenance: property (well-formedness of the parameter record)
theorem cttSched_valid : TaxKernel.Schedule.wf cttSched = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cttSched.tax Rule.unitDown 100000 = 2000 ∧ cttSched.tax Rule.unitDown 300000 = 8000
#guard cttSched.tax Rule.unitDown 500000 = 16000 ∧ cttSched.tax Rule.unitDown 600000 = 21000

def cttGift (t : Transfer) : Bool := t.kind == .gift && t.relation != .spouse

/-- Taxable part of a person's cumulative gifts `x` after the s. 4 (1) (e) P5 000 casual-gift exemption. -/
def cttTaxable (x : Int) : Int := x - min x 5000

def ctt26 : Family :=
  { name := "4300 Capital transfer tax on gifts received (2026/27)", covers := [.estate],
    run := fun _ g _ => if g.entity == .company then [] else
      let ts := g.transfers.zipIdx
      ts.filterMap fun (t, k) =>
        if !cttGift t then none else
        let before := isum ((ts.filter fun (u, j) => j < k && u.person == t.person && cttGift u).map
          fun (u, _) => pos u.statutoryValue)
        let v := pos t.statutoryValue
        let lo := cttTaxable before
        let hi := cttTaxable (before + v)
        some (charge .estate "Capital transfer tax (gift received)" v (fun _ => hi - lo)
          (fun _ => cttSched.tax Rule.unitDown hi - cttSched.tax Rule.unitDown lo)
          (event := s!"transfer {k + 1}") (level := .central)
          (statute := "Capital Transfer Tax Act Cap. 53:02 ss. 3 (1), 4 (1) (a) (ii), (e), 7, First Schedule para 1 (2 / 3 / 4 / 5 %; first P5 000 of a donee's casual gifts in the tax year exempt)")) }

def cttNotes (g : CanonGlobal) : List String :=
  if g.transfers.any (fun t => t.kind == .inheritance && t.relation != .spouse) then
    ["capital transfer tax on an inheritance not computed: Cap. 53:02 s. 6 (a) deducts the first P100 000 of the distributable estate shared among the beneficiaries, and the estate and the shares are not inputs"]
  else []

-- P39 000 gift from an unrelated donor: (39 000 - 5 000) x 2 % = 680; P5 000: 0; a spouse's gift: none.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ctt26.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 39000, relation := .unrelated }] } []).map (·.due) == [680]
#guard (ctt26.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 5000, relation := .unrelated }] } []).map (·.due) == [0]
#guard (ctt26.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 39000, relation := .spouse }] } []).map (·.due) == []
-- two records of one person: 205 000 in all, 200 000 taxable: 2 000 + 3 000 = 5 000, the second record bears the margin
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ctt26.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 105000, relation := .unrelated }, { kind := .gift, value := 100000, relation := .child }] } []).map (·.due) == [2000, 3000]

end BwGlobal.Y2026
