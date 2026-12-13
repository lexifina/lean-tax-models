import TaxKernel.Global2.Benefits
import XkGlobal.CxxConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# XK 2026: Universal Child Allowance (Shtesat për fëmijë)

## Statutory & Official Government Authority (in force throughout 2026)

1. **Initial redesign (effective August 2024)**: Government of the Republic of Kosovo,
   Economic Revival Package Measure 3.5 (announced 18.07.2024):
   - Official SQ: `https://kryeministri.rks-gov.net/blog/prezantohet-skema-e-re-e-shtesave-per-femije/`
   - Official EN: `https://kryeministri.rks-gov.net/en/blog/the-new-child-allowance-scheme-is-introduced/`
   - Quote (SQ): *"skemën e re të shtesave për fëmijë deri në moshën 16 vjet, e cila do të fillojë
     zbatimin nga muaji i ardhshëm, gusht 2024. Me skemën e re, për fëmijën e parë dhe të dytë,
     shtesat e reja do të jenë nga 20€ në muaj secili, ndërsa për nënat që kanë tre fëmijë e më
     shumë, shtesat do të jenë nga 30€ në muaj, për secilin prej fëmijëve – pra edhe për të parin
     edhe të dytin vlen shtesa 30€ në muaj."*
   - Quote (EN): *"So, for the first and second child, the new allowances will be from 20 euros per
     month each, while for mothers who have 3 children or more, the allowances will be from 30
     euros per month, for each of the children, so for both the first and the second, an additional
     30 euros per month applies. In other words, a mother with one child receives 20 euros per
     month, a mother with 2 children receives 40 euros per month, while a mother with 3 children
     receives 90 euros per month. For every child after the third, the same allowance of 30 euros
     per month applies."*

2. **50% increase in force for 2026 (effective November 2025)**: 273rd Meeting of the Government
   of the Republic of Kosovo (31.10.2025):
   - Official Decisions communiqué (SQ): `https://kryeministri.rks-gov.net/blog/mbledhja-e-273-te-e-qeverise/`
   - Quote (SQ): *"Ndarë mjete buxhetore në shumë prej dhjetë milionë euro (10,000,000.00), me
     qëllim rritjen e vlerës së Shtesave për Fëmijë për pesëdhjetë për qind (50 %) mbi vlerën
     aktuale, duke filluar nga muaji nëntor 2025."*
   - Official Prime Minister Address (SQ):
     `https://kryeministri.rks-gov.net/blog/adresimi-i-kryeministrit-kurti-ne-mbledhjen-e-273-te-te-qeverise/`
   - Quote (SQ): *"Nga muaji nëntor, shtesat për të gjithë fëmijët nga 0-16 vjeç, e që janë rreth
     400 mijë, do të rriten për 50%. Pra një nënë me dy fëmijë që këtë muaj ka marrë 40 euro, nga
     muaji i ardhshëm do të marrë 60 euro. Një nënë me 4 fëmijë që këtë muaj ka marrë 120 euro,
     nga muaji nëntor do të marrë 180 euro në muaj, e kështu me radhë."*

3. **Confirmation of 2026 in-force rates (before 1 January 2027 +25% change)**: 9th Meeting of the
   Government of the Republic of Kosovo (02.11.2026):
   - Official PM Address (SQ):
     `https://kryeministri.rks-gov.net/blog/adresimi-i-kryeministrit-kurti-ne-mbledhjen-e-nente-9-te-qeverise/`
   - Quote (SQ): *"Pra nga 1 janari 2027, shtesat për fëmijë rriten 25% ... Me fjalë tjera, një
     familje që ka dy fëmijë dhe tash i merr 60 euro, nga janari do t’i marrë 75 euro, kurse një
     familje që ka 4 fëmijë dhe tash merr 180 euro, nga janari do t’i marrë 225 euro."*

4. **PIT exemption**: Law No. 05/L-028 on Personal Income Tax (`LIGJI Nr. 05/L-028 PËR TATIMIN NË
   TË ARDHURAT PERSONALE`, Official Gazette Nr. 22 / 14.08.2015,
   `https://gzk.rks-gov.net/ActDetail.aspx?ActID=11014`, amended by Law No. 08/L-142, 23.08.2024):
   - Art. 8(1.13) (SQ): *"1.13. pagesat e pensioneve dhe asistencat sociale të paguara nga Qeveria
     e Kosovës;"*
   - Art. 8(1.13) (EN): *"1.13. pensions and social welfare assistance paid by the Government of
     Kosovo;"*
   - Art. 8(1.25): grants and subsidies received in accordance with their terms and conditions.

## 2026 Rates (whole EUR per year; national Republic of Kosovo scheme, no sub-national variation)
- 1–2 eligible children (age < 16): EUR 30/month = EUR 360/year per eligible child
  (1 child: EUR 360/year; 2 children: EUR 720/year).
- 3 or more eligible children (age < 16): EUR 45/month = EUR 540/year per eligible child for ALL
  eligible children including the 1st and 2nd
  (3 children: EUR 1,620/year; 4 children: EUR 2,160/year).

## Conditions
- Child age under 16 (0–15 inclusive): **modelled** (`HouseholdLine.childrenUnder 16`).
- Tiered monthly amount by count of eligible children (1–2 vs 3+): **modelled**.
- Universal / non-means-tested (no income or asset limit): **modelled**.
- Household entity only (company-only entities excluded): **modelled** (via `GlobalModel.withBenefits`).
- Kosovo residence (`taxResident` not explicitly `false`): **input flag** (defaults to resident when omitted).
- Kosovo citizenship, civil-registry birth record, and Kosovo bank account of parent: **not modelled**.
- PIT exemption (Law No. 05/L-028 Art. 8(1.13)): **modelled** (booked in `benefits`, excluded from PIT base).
-/

namespace XkGlobal.Y2026.ChildAllowance
open TaxKernel TaxKernel.Global Lean

/-- Annual rate per eligible child (EUR/year, 2026) when the household has 1 or 2 children under 16:
    EUR 30/month × 12 = EUR 360/year. -/
def rateUnder3 : Int := 360

/-- Annual rate per eligible child (EUR/year, 2026) when the household has 3 or more children under 16:
    EUR 45/month × 12 = EUR 540/year (applies to every eligible child including the 1st and 2nd). -/
def rate3Plus : Int := 540

/-- True when the input explicitly marks the household (or every adult in a non-empty `adults` array)
    as non-resident (`"taxResident": false`). Omitted `taxResident` defaults to resident. -/
def isExplicitNonResident (c : HouseholdLine) : Bool :=
  if XkGlobal.CxxConcepts.optBool c.raw [TaxKernel.K.«taxResident».name] == some false then true
  else
    let adults := (TaxKernel.K.«adults».arr c.raw).toList
    !adults.isEmpty && adults.all (fun a => XkGlobal.CxxConcepts.optBool a [TaxKernel.K.«taxResident».name] == some false)

/-- Annual universal child allowance (EUR) in tax year 2026, or `none` when no eligible children
    (age < 16) are present or the household is explicitly non-resident. -/
def annualAmount (c : HouseholdLine) : Option Int :=
  if isExplicitNonResident c then none
  else
    let n := c.childrenUnder 16
    if n == 0 then none
    else if n < 3 then some (Int.ofNat n * rateUnder3)
    else some (Int.ofNat n * rate3Plus)

/-- `BenefitRule` for `GlobalModel.withBenefits` on the 2026 XK model. -/
def rule : BenefitRule :=
  { name := "Shtesat për fëmijë (Child Allowance)"
    statute := "Government of the Republic of Kosovo, Economic Revival Package Measure 3.5 " ++
      "(18.07.2024 redesign; 273rd Government Meeting decision of 31.10.2025, +50% effective " ++
      "Nov 2025, in force 2026); PIT-exempt under Law No. 05/L-028 Art. 8(1.13)"
    amount := fun g => annualAmount g.household }

private def mkTestCanon (ages : List Nat) (raw : Json := Json.mkObj []) : HouseholdLine :=
  { id := "t", year := 2026, children := ages.map (fun a => { age := a }), raw := raw }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAmount (mkTestCanon []) == none
#guard annualAmount (mkTestCanon [5]) == some 360
#guard annualAmount (mkTestCanon [3, 15]) == some 720
#guard annualAmount (mkTestCanon [2, 7, 12]) == some 1620
#guard annualAmount (mkTestCanon [1, 4, 9, 14]) == some 2160
#guard annualAmount (mkTestCanon [16]) == none
#guard annualAmount (mkTestCanon [5, 10, 16]) == some 720
#guard annualAmount (mkTestCanon [5, 10, 15, 16]) == some 1620
#guard annualAmount (mkTestCanon [5] (Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", toJson (12000 : Int)), ("taxResident", toJson false)]])])) == none
#guard annualAmount (mkTestCanon [5] (Json.mkObj [("taxResident", toJson false)])) == none
#guard annualAmount (mkTestCanon [5] (Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", toJson (12000 : Int)), ("taxResident", toJson false)], Json.mkObj [("wages", toJson (8000 : Int))]])])) == some 360
#guard annualAmount (mkTestCanon [5] (Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", toJson (12000 : Int))]])])) == some 360

end XkGlobal.Y2026.ChildAllowance
