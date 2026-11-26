import DeGlobal.AssessedEstate

/-!
Optional ordinary §16 assessment for expressly classified limited liability.
ErbStG §§2(1) Nr.3,10(1),(5) Nr.3,13d(1),16(1) Nr.1,(2),19.
https://www.gesetze-im-internet.de/erbstg_1974/__2.html
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__13d.html
https://www.gesetze-im-internet.de/erbstg_1974/__16.html
Historical §16 and §10 text read in the official ErbStH2020. Domestic property,
foreign property and earlier foreign acquisitions are stated valuations. The
classification of liability is supplied. Special support allowances under §17
and foreign credits are separate, not assumed absent in a complete estate.
-/
namespace DeGlobal.EstateLimited
open TaxKernel TaxKernel.Global Lean

def foreignHistory (r : Json) : Int :=
  isum ((arrField r "priorForeignGifts").toList.filter
    (fun p => intField p "yearsBefore" 11 <= 10) |>.map (fun p => pos (intField p "value")))

def allowance (r : Json) : Int :=
  let foreign := pos (intField r "foreignPropertyValue") + foreignHistory r
  let total := pos (intField r "domesticPropertyValue") + foreign
  if total == 0 then 0 else 500000 - divR .down (500000 * foreign) total

def taxable (raw r : Json) : Int :=
  let domestic := pos (intField r "domesticPropertyValue")
  let value := if boolField r "qualifiedDomesticResidentialProperty" false then
                 divR .down (domestic * 90) 100 else domestic
  let costs := if intField raw "deEstateLawYear" 2025 == 2020 then 10300 else 15000
  toMultiple .down 100 (pos (value - costs - allowance r))

def enabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && boolField g.raw "deEstateLimitedFacts" false &&
  (intField g.raw "deEstateLawYear" 2025 == 2020 || intField g.raw "deEstateLawYear" 2025 == 2025) &&
  !g.transfers.isEmpty && g.transfers.all (fun t => t.kind == .inheritance && t.relation == .spouse) &&
  (arrField g.raw "transfers").all (fun r =>
    strField r "deTaxLiability" == "limited2" && strField r "acquisitionScope" == "ordinary16" &&
    intField r "domesticPropertyValue" 0 > 0 && intField r "foreignPropertyValue" 0 >= 0)

def charges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (_,k) =>
    let r := (arrField g.raw "transfers").getD k Json.null
    charge .estate "Erbschaftsteuer" (pos (intField r "domesticPropertyValue"))
      (fun _ => taxable g.raw r) (AssessedEstate.tax 1)
      (event := s!"inheritance {k+1}")
      (statute := s!"ErbStG §§2(1) Nr.3,10(1),(5) Nr.3,13d(1),16(1) Nr.1,(2),19; legal year {intField g.raw "deEstateLawYear" 2025}; stated domestic/foreign values and prior foreign acquisitions; ordinary §16 assessment before §17 support and foreign credits")

end DeGlobal.EstateLimited
