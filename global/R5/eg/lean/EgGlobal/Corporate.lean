import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Egypt 2025: tax on the profits of juristic persons (1200)

Income Tax Law No 91 of 2005, art. 49 first paragraph as replaced by Presidential Decree-Law No 96 of 2015 (Official
Gazette 34 (cont.) of 20/8/2015, p. 4; ETA scan `sites/default/files/2024-03/law_no.96-2015.pdf`, an archived copy 2024-05-22,
`law/eta_law_no.96-2015.pdf`; page image checked): "يقرب وعاء الضريبة إلى أقرب عشرة جنيهات أقل، ويخضع للضريبة بسعر
(22.5%) من صافى الأرباح السنوية". Later amending laws checked for art. 49: Law 30/2023 (refers to art. 49, does not
replace it) and Law 7/2024 (does not touch it). Art. 49's other paragraphs (Suez Canal Authority, EGPC and the Central
Bank 40 %; oil exploration and production 40.55 %) are not computed (flag `art49Special`).
**Grade A**. Not computed: art. 56 bis dividend tax (10 %, 5 % for holdings over 25 % kept two years), the Law 6/2025 simplified regime for small enterprises (elective).
-/

namespace EgGlobal
open TaxKernel TaxKernel.Global R5Common

def it : CorpRegime := { name := "الضريبة على أرباح الأشخاص الاعتبارية", sched := Schedule.flat 2250 }

-- provenance: property (well-formedness of the parameter record)
theorem it_valid : TaxKernel.Global.CorpRegime.wf it = true := by decide

/-- ITL 91/2005 art. 29: “إذا ختم حساب إحدى السنوات بخسارة تخصم هذه الخسارة من أرباح السنة التالية ... حتى السنة الخامسة”.
Art. 51 applies commercial-profit rules to legal persons; art. 49 rounds the resulting taxable base down to EGP 10.
`lossesForward` is the input amount of eligible losses from the preceding five tax years; expiry, prior use,
and the article 50(7) exclusion for losses on listed securities must be checked before supplying that amount.
Law 91/2005 art. 55: “لا يسري حكم المادة 29 ... إذا طرأ تغيير في ملكية رأس مالها بنسبة تزيد على 50% ... على أن يصاحب ذلك تغيير النشاط”.
For share companies and partnerships limited by shares, this restriction applies where the shares are not listed on the Egyptian exchange.
Input flag `art55DisqualifyingChange` states that these joint conditions are met; without it the eligible balance is used. -/
def citBase (co : Company) : Int :=
  let eligible := if co.flags.contains "art55DisqualifyingChange" then 0 else co.lossesForward
  divR .down (it.taxableProfit { co with lossesForward := eligible }) 10 * 10

def profitsTax (co : Company) : Int := divR .down (citBase co * 2250) 10000

/-- Withholding on payments to non-residents. ITL 91/2005 art. 56 (Official Gazette 23 (follow-up) of 9 June 2005,
p. 34, page image checked; ETA an archived copy 2025-12-12 of `eta.gov.eg/sites/default/files/2024-03/law_no.91-2005.pdf`):
"تخضع للضريبة بسعر 20% المبالغ التي يدفعها … لغير المقيمين" incl. interest (1), royalties (2) and services (3); third
paragraph replaced by Law 30/2023. Art. 56 bis (Law 30/2023, OG 24 (follow-up) of 15 June 2023, p. 14, page image
checked): dividends to non-resident natural persons and to legal persons 10 %, 5 % where listed on the EGX. -/
def egWht : Wht :=
  { name := "الضريبة المستقطعة من المنبع",
    rules := [{ kind := .interest, rateBp := 2000, statute := "ITL 91/2005 art. 56(1) (20 %)" },
              { kind := .royalty, rateBp := 2000, statute := "ITL 91/2005 art. 56(2) (20 %)" },
              { kind := .services, rateBp := 2000, statute := "ITL 91/2005 art. 56(3) (20 %)" },
              { kind := .dividend, rateBp := 1000, statute := "ITL 91/2005 art. 56 bis (Law 30/2023) (10 %; 5 % if listed)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem egWht_valid : TaxKernel.Global.Wht.wf egWht = true := by decide

def corporate : Family :=
  { name := "1200 الضريبة على أرباح الأشخاص الاعتبارية", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      (if co.flags.contains "art49Special" then [] else [charge .cit it.name (chargeId := it.chargeId) (it.beforeLosses co) (fun _ => citBase co) (fun _ => profitsTax co)
        (statute := if co.lossesForward > 0 && co.flags.contains "art55DisqualifyingChange" then
          "ITL 91/2005 arts. 29, 49, 51, 55 (loss offset unavailable after qualifying ownership and activity change)"
        else if co.lossesForward > 0 then
          "ITL 91/2005 arts. 29, 49, 51 (eligible five-year loss offset; 22.5 %, Law 96/2015)" else
          "ITL 91/2005 art. 49 (22.5 %, Law 96/2015)")]) ++ egWht.charges co }

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g false true true true
  ++ (if g.entity == .company && g.company.flags.contains "art49Special" then ["art. 49 special rates (40 %, 40.55 %) not computed"] else [])
  ++ (if g.entity == .company && g.company.dividendsPaid ≠ 0 then ["dividend tax on dividends paid to residents (art. 46 bis / 56 bis) not computed (payments abroad: art. 56 bis 10 % computed)"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .dividend || p.kind == .royalty || p.kind == .interest) then ["withholding: 5 % for EGX-listed shares (art. 56 bis), industrial know-how royalties and long-term loans exempt (art. 56) not distinguished"] else [])

-- 1,000,009 -> 1,000,000 x 22.5 % = 225,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard profitsTax { profit := 1000009 } == 225000
#guard profitsTax { profit := 0 } == 0
#guard egWht.amount { kind := .services, amount := 100000 } == 20000
#guard egWht.amount { kind := .dividend, amount := 100000 } == 10000

end EgGlobal
