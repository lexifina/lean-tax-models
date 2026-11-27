import TaxKernel.Global
import R5Common

/-! # Ae: headings not levied (P7, cited absences; generated from the registry) -/

namespace AeGlobal
open TaxKernel TaxKernel.Global R5Common

def otherAbsent : List Absent := [
   { oecd := .wealth, why := "4200: no net wealth tax: Constitution of the UAE (1971, as amended 2009) art. 133: no federal tax may be imposed, amended or abolished except by law (Constitute Project English text); no federal law and no Dubai law (model emirate) levies it; federal tax laws read: Federal Decree-Law 8/2017 (VAT), 7/2017 (excise), 47/2022 (corporate tax); Dubai ECR 30/2013 (registration fees). convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .estate, why := "4300: no inheritance, estate or gift tax: Constitution of the UAE (1971, as amended 2009) art. 133: no federal tax may be imposed, amended or abolished except by law (Constitute Project English text); no federal law and no Dubai law (model emirate) levies it; federal tax laws read: Federal Decree-Law 8/2017 (VAT), 7/2017 (excise), 47/2022 (corporate tax); Dubai ECR 30/2013 (registration fees). convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." }]

/-- Optional chargeable-worker counts for individual Dubai-licensed establishments. -/
def dubaiLabourEstablishmentWorkers (g : CanonGlobal) : Option (List Int) :=
  match g.raw.getObjVal? "company" with
  | .ok co =>
    match co.getObjVal? "dubaiLaborHousingEstablishments" with
    | .ok (.arr establishments) =>
      some (establishments.toList.map fun e => intField e "workers" (-1))
    | _ => none
  | _ => none

/-- The marginal annual fee per establishment, capped at the statutory maximum.

Local Order 102/1996, Schedule, table heading «الرسم المستحق عن كل عامل (درهم)»:
«١ ولغاية ٥٠» = AED 300 per worker; «ما زاد على ٥٠ ولغاية ١٠٠» = AED 250;
«ما زاد على ١٠٠ ولغاية ٢٠٠» = AED 200; «ما زاد على ٢٠٠ ولغاية ٥٠٠» = AED 150;
«ما زاد على ٥٠٠» = AED 100. The footnote says «يؤخذ في الاعتبار عند احتساب الرسم
المقرر عن كل عامل في فئة معينة احتساب الرسم المقرر للفئة السابقة لها», so the prior
category totals are carried forward. Article 3 caps one establishment at AED 200,000:
«لا يتجاوز إجمالي مبلغ الرسم المستوفى عن العمال المستخدمين لدى المنشأة الواحدة عن
مائتي ألف درهم (= ٢٠٠,٠٠٠ درهم)».

Official Dubai Municipality document page:
https://www.dm.gov.ae/documents/local-order-no-102-of-1996-concerning-prescribing-a-labor-housing-fee-in-the-emirate-of-dubai/
(document date 12/12/2024, page captured 2026-11-26; SHA-256
d27c663d97fe9985d9e3bc7dd7be114ad3946e3e98ffe34f8c187f96488086d2) links the official Arabic
PDF at https://dmpmedia.dm.gov.ae/uploads/2024/12/%D8%A3%D9%85%D8%B1-%D9%85%D8%AD%D9%84%D9%8A-%D8%B1%D9%82%D9%85-102-%D9%84%D8%B3%D9%86%D8%A9-1996%D8%A8%D8%B4%D8%A3%D9%86-%D9%81%D8%B1%D8%B6-%D8%B1%D8%B3%D9%85-%D8%B3%D9%83%D9%86-%D8%B9%D9%85%D8%A7%D9%84-%D9%81%D9%8A-%D8%A5%D9%85%D8%A7%D8%B1%D8%A9-%D8%AF%D8%A8%D9%8A.pdf
(issued 11.5.1996; effective 1.6.1996 under Article 6); PDF SHA-256
5a0603b17a55f3c3b279ae7d12d087d70b27694afd739b69e174918b34e00638.
The official document entry dated 12/12/2024 supports 2025; the same official page still
serves the original order on 26.11.2026 for 2026. It shows no amendment or repeal notice but
is not an exhaustive amendment register.

Condition mapping: Article 1 residence/work in Dubai is asserted by each establishment's
worker count. Article 2's Dubai-licensed establishment and workers used by it are asserted by
the establishment-list input. The year-key output is the annual licensing-year fee collected
in advance; it is borne by the employer because Article 2 bars recovery from workers. The
Schedule and Article 3 cap are computed per establishment. Nationality is not a filter. This
feature represents company entities only; natural-person licensees and establishments outside
Dubai are not modelled. An absent list is incomplete; an empty list means no Dubai-licensed
establishments. Each `workers` value is the count assessed for that license year, not a
calendar-year average.
-/
def dubaiLabourHousingFee (workers : Int) : Int :=
  if workers <= 0 then 0
  else if workers <= 50 then workers * 300
  else if workers <= 100 then 15000 + (workers - 50) * 250
  else if workers <= 200 then 27500 + (workers - 100) * 200
  else if workers <= 500 then 47500 + (workers - 200) * 150
  else if 92500 + (workers - 500) * 100 > 200000 then 200000
  else 92500 + (workers - 500) * 100

def dubaiLabourHousingStatute : String :=
  "Dubai Municipality Local Order 102/1996 (Dubai Emirate local), arts. 1-3, 6; " ++
  "annual fee for qualifying workers of each Dubai-licensed establishment; collected in advance for each licensing year; " ++
  "2025-26 fee status: Dubai Municipality document page dated 12.12.2024 and still serving the original Arabic order on 26.11.2026; " ++
  "no amendment/repeal notice appears on that page (not a consolidated amendment register)."

def other : Family :=
  { name := "3000 Dubai labour-housing fee", covers := [.payroll],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      match dubaiLabourEstablishmentWorkers g with
      | none => []
      | some establishments =>
        establishments.zipIdx.filterMap fun (workers, i) =>
          if workers <= 0 then none else
          some (charge .payroll "Dubai Municipality labour-housing fee" workers pos dubaiLabourHousingFee
            (event := s!"Dubai licence year {g.year}, establishment {i + 1}; fee due in advance")
            (bearer := .employer) (statute := dubaiLabourHousingStatute)) }

def otherUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  match dubaiLabourEstablishmentWorkers g with
  | none =>
    ["3000 Dubai labour-housing fee: company.dubaiLaborHousingEstablishments absent; Dubai establishment scope and assessed worker counts are unknown (incomplete)"]
  | some establishments =>
    establishments.zipIdx.filterMap fun (workers, i) =>
      if workers < 0 then
        some s!"3000 Dubai labour-housing fee: establishment {i + 1} needs a non-negative workers count (incomplete)"
      else none

#guard dubaiLabourHousingFee 0 == 0
#guard dubaiLabourHousingFee 1 == 300
#guard dubaiLabourHousingFee 50 == 15000
#guard dubaiLabourHousingFee 51 == 15250
#guard dubaiLabourHousingFee 100 == 27500
#guard dubaiLabourHousingFee 101 == 27700
#guard dubaiLabourHousingFee 200 == 47500
#guard dubaiLabourHousingFee 201 == 47650
#guard dubaiLabourHousingFee 500 == 92500
#guard dubaiLabourHousingFee 501 == 92600
#guard dubaiLabourHousingFee 1575 == 200000
#guard dubaiLabourHousingFee 1576 == 200000

end AeGlobal
