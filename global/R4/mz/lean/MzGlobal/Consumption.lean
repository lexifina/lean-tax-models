import MzGlobal.Sub
import R4Common
import R4Common.K21
import TaxKernel.WellFormed

/-!
# Mozambique 2025: VAT (5111) and excises (5121) (generated from `R4/specs/mz.json` by `R4/tools/gen_country.py`)

No usable 2025 text for these headings: the IRPC law 19/2013 (registry fetch) and AT page dumps are held; the 2025 IRPC/IVA rates were not located. Lei 22/2022 and Lei 19/2022 (Boletim da República, 28-29 Dec 2022) fetched from www.at.gov.mz (`/api/documents?root=LEGISLAÇÃO` lists the library; files via `/api/webdav?path=...`), saved in `global/R4/fetch/mz8/` with SHA256SUMS. Pass 9 (IRPC): Lei n.º 34/2007 (Código do IRPC, BR I Série n.º 52) from the AT site's former download (an archived copy 2014-2018 captures of www.at.gov.mz/por/content/download/2131/16310, `R4/fetch/mz9/at_lei34_2007_cirpc.pdf`), Lei n.º 4/2012 (an archived copy of www.at.gov.mz/eng/content/download/1319/10270, page 5 read on the image), Lei n.º 19/2013 (`registry/afm_data/fetch/MZ/mz_irpc_lei19_2013.pdf`), the Comissão do Plano e Orçamento opinion n.º 09/2022 on the bill that became Lei n.º 20/2022 (parlamento.mz upload via an archived copy: amends only art. 61-62 for agriculture, aquaculture and urban transport to 31 Dec 2025), and BR I Série n.º 248 suplemento of 29 Dec 2025 (AT library: Lei n.º 12/2025 lists the amending laws 20/2009, 4/2012, 19/2013, 20/2022 and applies from 1 Jan 2026). SHA256SUMS in `R4/fetch/mz9/`.

Lei n.º 22/2022 (BR I série n.º 250, 28 Dec 2022) 'Altera os artigos 9, 10, 12, 15, 17, 20 e 21 do Código do Imposto sobre o Valor Acrescentado': "Artigo 17 (Taxa do imposto) 1. A taxa do imposto é de 16%." No later amendment of art. 17 is listed in the AT library.

art. 27: "2. O grau de teor alcoólico é expresso por litro de álcool puro a 100% ... 3. O valor do Imposto sobre Consumos Específicos é obtido através da multiplicação da taxa pela quantidade do bem ... na unidade de tributação prevista em litros, pela quantidade de álcool expressa em volume (ex: 5%=0,05, 42%=0,42)". Tabela de taxas (columns Taxa 2023 / 2024 / 2025, MT): "2203.00.10 - De malte ... 465/Litro Alc. 470/Litro Alc. 475/Litro Alc."; "2204.21.00 -- Em recipientes de capacidade não sup. a 2 litros ... 610/Litro Alc. 614/Litro Alc. 619/Litro Alc."; "2208.30.00 - Uísques ... 455/Litro Alc. 457/Litro Alc. 460/Litro Alc."; "2402.20.00 - Cigarros contendo tabaco ... 500/mil Unid 520/mil Unid 540/mil Unid".
-/

namespace MzGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Imposto sobre o Valor Acrescentado", standard := 1600, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := R4.vatFamily vatX "Código do IVA (Lei n.º 32/2007, republicado pela Lei n.º 13/2016) art. 17 (1) as amended by Lei n.º 22/2022: 16 %"

-- the standard rate as printed: 16 % inside a tax-inclusive 11600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11600 } == 1600
def accises : List R4.Exc :=
  [ { good := .beer, name := "ICE cervejas de malte", perUnitNum := 475000, perUnitDen := 1000, vatBp := 1600, onPureAlcohol := true, statute := "Código do ICE tabela 2203.00.10 (475 MT/l alc., 2025)" },
    { good := .wine, name := "ICE vinhos", perUnitNum := 619000, perUnitDen := 1000, vatBp := 1600, onPureAlcohol := true, statute := "Código do ICE tabela 2204.21.00 (619 MT/l alc., 2025)" },
    { good := .spirits, name := "ICE bebidas espirituosas", perUnitNum := 460000, perUnitDen := 1000, vatBp := 1600, onPureAlcohol := true, statute := "Código do ICE tabela 2208 (460 MT/l alc., 2025)" },
    { good := .cigarettes, name := "ICE cigarros", perUnitNum := 540, perUnitDen := 1000, vatBp := 1600, statute := "Código do ICE tabela 2402.20.00 (540 MT por mil, 2025)" } ]

def separateIceHeading (customs : CustomsX) : Option String :=
  (customs.hsRaw.code?).bind fun hs =>
    if ["21069011", "21069013", "21069040", "21069050",
        "23091000", "23099010", "23099020", "24029000",
        "24041100", "24041210", "24041290", "24041900", "24049110", "24049190", "24049200", "24049900",
        "27101229", "27101290", "27111100", "27111200", "27111300", "27111910",
        "33030000", "33049110", "33049190",
        "33041000", "33042000", "33043000", "33049910", "33049920", "33049930", "33049990",
        "33051000", "33052000", "33053000", "33059000", "33073000", "33074100", "33074900", "33079000",
        "36041000", "36049000", "39232920", "39233030", "39239090",
        "43031000", "43039000", "43040000",
        "67021000", "67029000",
        "67030000", "67041100", "67041900", "67042000", "67049000",
        "71011000", "71012100", "71012200",
        "71021000", "71023100", "71023900",
        "71031000", "71039100", "71039900",
        "71041000", "71042100", "71042900", "71049100", "71049900",
        "71070000", "71081100", "71081200", "71081300", "71090000",
        "71101100", "71101900", "71102100", "71102900", "71103100", "71103900",
        "71104100", "71104900", "71110000",
        "71131100", "71131900", "71132000", "71141100", "71141900", "71142000",
        "71159000", "71161000", "71162000", "71171100", "71171900", "71179000",
        "71181000", "71189000",
        "85171300", "85176220",
        "85287210", "85287290",
        "85434000",
        "87021010", "87021020",
        "87022000", "87023000",
        "87024000", "87024010", "87024020",
        "87029010", "87029020", "87029090",
        "87031010", "87031020",
        "87032110", "87032120", "87032210", "87032220",
        "87032330", "87032390", "87032430", "87032490",
        "87033110", "87033120", "87033230", "87033290", "87033330", "87033390",
        "87034000", "87035000", "87036000", "87037000",
        "87038000", "87038010", "87038020",
        "87039010", "87039020",
        "87042110", "87042120", "87042130", "87042140",
        "87043110", "87043120",
        "87113000", "87114000", "87115000", "87119000",
        "87161000",
        "88010010", "88010020", "88010030", "88010090",
        "89031100", "89031200", "89031900",
        "89032100", "89032200", "89032300", "89033100", "89033200", "89033300",
        "89039300", "89039900",
        "95042000", "95043000", "95044000", "95045000", "95049000",
        "97012100", "97012200", "97012900", "97019100", "97019200", "97019900",
        "97021000", "97029000", "97031000", "97039000",
        "97051000", "97052200", "97052900", "97053100", "97053900",
        "97061000", "97069000"].contains hs then some hs
    else ["2207", "2202", "2009", "24039900"].find? (fun heading => hsCovers heading hs)

def aromatisedWineHs (code : String) : Option String :=
  match code with
  | "22051000" => some "2205.10.00"
  | "22059000" => some "2205.90.00"
  | _ => none

structure ClassifiedPureAlcohol where
  hs : String
  good : Good
  name : String
  product : String
  minAbvBp : Int
  maxAbvBp : Int
  perPureLitre : Int
  additionalIncidence : String

def classifiedPureAlcohol (code : String) : Option ClassifiedPureAlcohol :=
  match code with
  | "22030010" => some ⟨"2203.00.10", .beer, "ICE cervejas de malte", "malt beer", 50, 10000, 475, ""⟩
  | "22030050" => some ⟨"2203.00.50", .beer, "ICE cervejas de cereais ou tubérculos e malte", "cereal or tuber and malt beer", 50, 10000, 475, ""⟩
  | "22030090" => some ⟨"2203.00.90", .beer, "ICE outras cervejas", "other beer", 50, 10000, 475, ""⟩
  | "22041000" => some ⟨"2204.10.00", .wine, "ICE vinhos espumantes e espumosos", "sparkling wine", 50, 10000, 619, ""⟩
  | "22042100" => some ⟨"2204.21.00", .wine, "ICE vinhos e mostos em recipientes até 2 l", "wine or must in containers up to 2 l", 50, 10000, 619, ""⟩
  | "22042200" => some ⟨"2204.22.00", .wine, "ICE vinhos e mostos em recipientes acima de 2 l até 10 l", "wine or must in containers over 2 l and up to 10 l", 50, 10000, 619, ""⟩
  | "22042990" => some ⟨"2204.29.90", .wine, "ICE outros vinhos e mostos", "other wine or must under HS 2204.29", 50, 10000, 619, ""⟩
  | "22082000" => some ⟨"2208.20.00", .spirits, "ICE aguardentes de vinho ou de bagaço de uvas", "grape wine or pomace spirit", 50, 10000, 460, ""⟩
  | "22083000" => some ⟨"2208.30.00", .spirits, "ICE uísques", "whisky", 50, 10000, 460, ""⟩
  | "22084000" => some ⟨"2208.40.00", .spirits, "ICE rum e tafiá", "rum or tafia", 50, 10000, 460, ""⟩
  | "22085000" => some ⟨"2208.50.00", .spirits, "ICE gin e genebra", "gin or genever", 50, 10000, 460, ""⟩
  | "22086000" => some ⟨"2208.60.00", .spirits, "ICE vodka", "vodka", 50, 10000, 460, ""⟩
  | "22087000" => some ⟨"2208.70.00", .spirits, "ICE licores", "liqueur", 50, 10000, 460, ""⟩
  | "22089010" => some ⟨"2208.90.10", .spirits, "ICE bebidas alcoólicas até 8,5% vol.", "low-strength alcoholic beverage", 50, 850, 435, ""⟩
  | "22089020" => some ⟨"2208.90.20", .spirits, "ICE bebidas do tipo espirituosas", "diluted spirit-type beverage", 850, 10000, 280, ", 23(2)"⟩
  | "22089090" => some ⟨"2208.90.90", .spirits, "ICE outras bebidas espirituosas", "other spirit beverage", 50, 10000, 460, ""⟩
  | _ => none

def classifiedAlcoholCode (customs : CustomsX) : Option String :=
  (customs.hsRaw.code?).bind fun hs =>
    if (aromatisedWineHs hs).isSome || (classifiedPureAlcohol hs).isSome then some hs
    else ["22030060", "22060000", "22042910"].find? (fun code => hsCovers code hs)

def classifiedIceDateSupported (year : Nat) (facts : SpendX) : Bool :=
  let day := dateKey facts.date.text
  if year == 2025 then
    facts.date == TaxKernel.Global.DateIn.absent || decide (20250101 ≤ day ∧ day ≤ 20251231)
  else year == 2026 && decide (20260115 ≤ day ∧ day ≤ 20261231)

inductive TobaccoSpecific where
  | perKg (amount : Int)
  | perThousandSticks (amount : Int)

structure ClassifiedTobacco where
  hs : String
  name : String
  product : String
  incidence : String
  specific : TobaccoSpecific

def classifiedTobacco (customs : CustomsX) : Option ClassifiedTobacco :=
  (customs.hsRaw.code?).bind fun hs =>
    let lines : List ClassifiedTobacco :=
      [⟨"2402.10.00", "ICE charutos e cigarrilhas", "cigar or cigarillo", "30(1)(a)", .perKg 550⟩,
       ⟨"2402.20.00", "ICE cigarros", "cigarettes containing tobacco", "30(1)(b)", .perThousandSticks 540⟩,
       ⟨"2403.10.00", "ICE tabaco para fumar", "smoking tobacco", "30(1)(c)", .perKg 640⟩,
       ⟨"2403.11.00", "ICE tabaco para cachimbo de água", "water-pipe tobacco", "30(1)(c)", .perKg 640⟩,
       ⟨"2403.19.00", "ICE outros tabacos para fumar", "other smoking tobacco", "30(1)(c)", .perKg 640⟩,
       ⟨"2403.91.00", "ICE tabaco homogeneizado ou reconstituído", "homogenized or reconstituted tobacco", "30(1)(d)", .perKg 640⟩]
    lines.find? fun line => match line.specific with
      | .perKg _ => hsCovers line.hs hs
      | .perThousandSticks _ => hsNormalize line.hs == some hs

def tobaccoOutcome (year : Nat) (spend : Spend) (facts : SpendX) (customs : CustomsX)
    (tariff : ClassifiedTobacco) : Except String Charge :=
  if !classifiedIceDateSupported year facts then .error "applicable dated rate not verified"
  else if MzGlobal.MzSub.ofText facts.sub == MzGlobal.MzSub.«mzArticle33ControlledDestruction» then
    .ok (charge .excise tariff.name 0 id (fun _ => 0) (event := facts.sub) (bearer := .consumer)
      (statute := "CICE art. 33(1)(e): destruction by decision and under control of the competent authorities"))
  else
    let extension := if year == 2026 then "; Lei n.º 7/2025, BR n.º 248, 2.º Suplemento, art. 1" else ""
    match tariff.specific with
    | .perThousandSticks rate =>
      if spend.good != .cigarettes || spend.quantity ≤ 0 then .error "positive cigarette count required"
      else
        let foreign := customs.origin != TaxKernel.Global.OriginIn.absent && !(customs.origin == TaxKernel.Global.OriginIn.domestic || customs.origin.isOneOf [TaxKernel.Global.Iso3166.MZ])
        let localReduction := !facts.imported && !foreign && MzGlobal.MzSub.ofText facts.sub == MzGlobal.MzSub.«mzArticle28CertifiedLocal»
        let statute := s!"CICE arts. {tariff.incidence}, 34 and annex HS {tariff.hs}: {rate} MT per thousand cigarettes"
        let qualification := if localReduction then "; CICE art. 28, qualified certified local production" else ""
        let rule : ExciseRule := {
          good := .cigarettes
          name := tariff.name
          perUnitNum := rate
          perUnitDen := if localReduction then 4000 else 1000
          statute := statute ++ extension ++ qualification }
        .ok (rule.toCharge year spend facts)
    | .perKg rate =>
      if !facts.imported || (customs.origin == TaxKernel.Global.OriginIn.domestic || customs.origin.isOneOf [TaxKernel.Global.Iso3166.MZ]) then
        .error "ordinary import not established; domestic or other valuation not modelled"
      else if customs.customsValue < 0 then .error "declared customs value required"
      else if facts.massG ≤ 0 then .error "positive mass in grams required"
      else
        let byMass := rate * facts.massG
        let byValue := 750 * customs.customsValue
        let usesValue := byMass ≤ byValue
        let base := if usesValue then customs.customsValue else facts.massG
        let event := s!"HS {tariff.hs}" ++ (if usesValue then " customs value" else " mass (g)")
        let statute := s!"CICE arts. 9, 11(1)(c), {tariff.incidence}, 34 and annex HS {tariff.hs}: greater of 75% customs value and {rate} MT/kg"
        .ok (charge .excise tariff.name base id (fun _ => divR .down (max byMass byValue) 1000) (event := event) (bearer := .consumer)
          (statute := statute ++ extension))

def classifiedTobaccoCharges (g : CanonGlobal) : List Charge :=
  (consumptionC g).filterMap fun (spend, facts, customs) =>
    (classifiedTobacco customs).bind fun tariff =>
    match tobaccoOutcome g.year spend facts customs tariff with
    | .ok result => some result
    | .error _ => none

def classifiedAlcoholIssue (year : Nat) (spend : Spend) (facts : SpendX) (code : String) : Option String :=
  if !classifiedIceDateSupported year facts then some "applicable dated rate not verified"
  else if code == "22089090" && spend.good != .spirits then
    some "spirit beverage status not established"
  else if code == "22042910" && decide (0 < spend.abvBp ∧ spend.abvBp < 50) then
    some "incidence below 0.5% vol. under CICE art. 23(2) not verified"
  else if spend.abvBp < 50 || spend.abvBp > 10000 then some "alcoholic strength absent or outside the applicable range"
  else if (classifiedPureAlcohol code).any (fun tariff =>
      spend.abvBp < tariff.minAbvBp || spend.abvBp > tariff.maxAbvBp) then
    some "alcoholic strength inconsistent with the declared tariff line"
  else if spend.quantity ≤ 0 then some "positive beverage volume required"
  else none

structure ClassifiedFuel where
  hs : String
  name : String
  product : String
  incidence : String
  annex : String
  centsPerLitre : Int

def classifiedFuel (customs : CustomsX) : Option ClassifiedFuel :=
  (customs.hsRaw.code?).bind fun hs =>
    let tariffs : List ClassifiedFuel :=
      [⟨"2710.12.31", "ICE gasolina de aviação", "aviation gasoline", "36(1)(b)", "Gasolinas de aviação — 4,67/Litro", 467⟩,
       ⟨"2710.12.40", "ICE carboreatores", "jet fuel", "36(1)(c)", "Carboreatores (jetfuel) — 1,02/Litro", 102⟩,
       ⟨"2710.19.21", "ICE carboreatores", "jet fuel", "36(1)(c)", "Carboreatores (jetfuel) — 1,02/Litro", 102⟩,
       ⟨"2710.19.25", "ICE querosene para iluminação", "lighting kerosene", "36(1)(h)", "Destinado a iluminação — Livre", 0⟩,
       ⟨"2710.19.29", "ICE outros querosenes", "other kerosene", "36(1)", "Querosene, Outros — 1,02/Litro", 102⟩,
       ⟨"2710.19.45", "ICE fuelóleo", "fuel oil", "36(1)(e)", "Fuelóleo, destinado a outros usos — 0,75/Litro", 75⟩,
       ⟨"2711.29.10", "ICE gás natural veicular", "vehicular natural gas", "36(1)(g)", "Gás natural veicular, destinado a ser utilizado como combustível automóvel — Livre", 0⟩]
    tariffs.find? (fun tariff => hsDigits tariff.hs == hs)

def fuelOutcome (year : Nat) (spend : Spend) (facts : SpendX) (tariff : ClassifiedFuel) : Except String Charge :=
  if !classifiedIceDateSupported year facts then .error "applicable dated rate not verified"
  else if tariff.centsPerLitre > 0 && spend.quantity ≤ 0 then .error "positive fuel volume in ml required"
  else
    let noIncidence := tariff.centsPerLitre == 0
    let base := if noIncidence then 0 else spend.quantity
    let event := s!"HS {tariff.hs}" ++ (if noIncidence then " no incidence" else " volume (ml)")
    let extension := if year == 2026 then "; Lei n.º 7/2025, BR n.º 248, 2.º Suplemento, art. 1" else ""
    let statute := s!"Lei n.º 19/2022, CICE arts. {tariff.incidence}, 38 and annex HS {tariff.hs}: {tariff.annex}" ++
      (if noIncidence then "; CICE art. 9(6): no incidence" else "") ++ extension
    .ok (charge .excise tariff.name base id (fun volume => divR .down (tariff.centsPerLitre * volume) 100000)
      (event := event) (bearer := .consumer) (statute := statute))

def classifiedFuelCharges (g : CanonGlobal) : List Charge :=
  (consumptionC g).filterMap fun (spend, facts, customs) =>
    (classifiedFuel customs).bind fun tariff =>
    match fuelOutcome g.year spend facts tariff with
    | .ok result => some result
    | .error _ => none

def nonIncidenceIceCharges (g : CanonGlobal) : List Charge :=
  (consumptionC g).filterMap fun (_, facts, customs) =>
    let tariff : Option (String × String × String) := match customs.hsRaw.code? with
      | some "33049110" => some ("3304.91.10", "ICE pós para bebés", "Pós para bebés")
      | some "85287210" => some ("8528.72.10", "ICE televisores a cores até 46 polegadas", "De dimensão não superior a 46 Polegadas")
      | _ => none
    tariff.bind fun (hs, name, description) =>
      if !classifiedIceDateSupported g.year facts then none
      else
        let extension := if g.year == 2026 then "; Lei n.º 7/2025, BR n.º 248, 2.º Suplemento, art. 1" else ""
        let statute := s!"Lei n.º 19/2022, CICE art. 9(6) and annex HS {hs}: {description} — Livre" ++ extension
        some (charge .excise name 0 id (fun _ => 0)
          (event := s!"HS {hs} no incidence") (bearer := .consumer) (statute := statute))

def ordinaryExciseLines (g : CanonGlobal) : List (Spend × SpendX) :=
  (consumptionC g).filterMap fun (spend, facts, customs) =>
    if (separateIceHeading customs).isSome || (classifiedAlcoholCode customs).isSome ||
        (classifiedTobacco customs).isSome || (classifiedFuel customs).isSome then none else some (spend, facts)

def separateIceNotes (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.filterMap fun ((spend, facts, customs), index) =>
    let passengerEvNote (hs : String) (inYear : Bool) :=
      let reason := if !inYear || !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying customs event and exemption status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} electric passenger vehicle (CICE arts. 11, 41, 43 and 44) is not assessed: {reason} (grade C)."
    let passengerHybridNote (hs : String) (classificationDisputed : Bool) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if classificationDisputed then "external charging classification conflicts in the statutory schedules"
        else if g.year == 2026 then "applicable hybrid tariff and qualifying vehicle event not verified"
        else "qualifying vehicle scope, customs event and exemption status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} hybrid passenger vehicle (CICE arts. 11, 41, 43 and 44) is not assessed: {reason} (grade C)."
    let passengerScopeNote (description missingFacts hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable ICE age class, tariff and qualifying vehicle event not verified"
        else missingFacts
      some s!"5121 ICE line {index + 1}: HS {hs} {description} passenger vehicle (CICE arts. 11 and 41–44) is not assessed: {reason} (grade C)."
    let conventionalScope := "qualifying ICE age and engine class, customs event and exemption status not established"
    let otherScope := "qualifying vehicle scope, ICE age class, customs event and exemption status not established"
    let passengerAgeNote := passengerScopeNote "spark-ignition" conventionalScope
    let dieselPassengerNote := passengerScopeNote "compression-ignition" conventionalScope
    let specialPassengerNote := passengerScopeNote "special-purpose" otherScope
    let residualPassengerNote := passengerScopeNote "residual" otherScope
    let doubleCabNote (hs description : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable double-cab class, tariff and qualifying vehicle event not verified"
        else "qualifying double-cab class, weight, engine and age, customs event and exemption status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} {description} double-cab goods vehicle (CICE arts. 11 and 41–44) is not assessed: {reason} (grade C)."
    let motorcycleNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable motorcycle class, tariff and qualifying vehicle event not verified"
        else "qualifying motorcycle scope and displacement, customs event and exemption status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared motorcycle tariff class (CICE arts. 11 and 41–44) is not assessed: {reason} (grade C)."
    let nonMotorAircraftNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable non-motor aircraft tariff and qualifying consumption release not verified"
        else "qualifying aircraft class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared non-motor aircraft tariff class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let recreationalVesselNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable recreational vessel tariff and qualifying consumption release not verified"
        else "qualifying vessel class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared recreational vessel tariff class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let handmadeArtNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable handmade art tariff and qualifying consumption release not verified"
        else "qualifying artwork class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared handmade art tariff class (CICE arts. 2–4, 6, 7, 9 and 11) is not assessed: {reason} (grade C)."
    let originalArtNote (hs artwork : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable original artwork tariff and qualifying consumption release not verified"
        else "qualifying original artwork class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared {artwork} tariff class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let collectorsAntiquesNote (hs kind : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable collector-item or antique tariff and qualifying consumption release not verified"
        else "qualifying collector-item or antique class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared {kind} tariff class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let gamingEquipmentNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable physical gaming equipment tariff and qualifying consumption release not verified"
        else "qualifying physical game class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared physical game tariff class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let electricBusNote (hs : String) (tariffYear : Nat) :=
      let reason :=
        if tariffYear != g.year || !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if tariffYear == 2026 then "verified annex lists Livre (no rate for this class)"
        else "qualifying vehicle scope and customs event not established"
      some s!"5121 ICE line {index + 1}: HS {hs} electric bus class (CICE arts. 9, 11, 41 and 44) is not assessed: {reason} (grade C)."
    let busScopeNote (hs description : String) (tariffVerified : Bool) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if !tariffVerified then "complete tariff and qualifying vehicle event not verified"
        else "qualifying vehicle scope, customs event and exemption status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} {description} of heading 87.02 (CICE arts. 11, 41, 43 and 44) is not assessed: {reason} (grade C)."
    let classifiedPreparationNote (hs description : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying consumption release and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} {description} (CICE arts. 4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let feedPreparationNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable feed preparation tariff and qualifying consumption release not verified"
        else "qualifying dog or cat feed class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared feed preparation tariff class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let packagingNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying packaging class, consumption release, packaging mass and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared plastic packaging tariff class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let beveragePreparationNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying beverage preparation, consumption release and added-sugar basis not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared nonalcoholic beverage preparation class (CICE arts. 6, 9 and 23–29) is not assessed: {reason} (grade C)."
    let compoundFoodNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying compound product class, consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS {hs} declared compound food preparation class (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    let liquefiedHydrocarbonNote (hs : String) :=
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "product designation, qualifying consumption release and excise measurement unit not verified"
      some s!"5121 ICE line {index + 1}: HS {hs} declared liquefied hydrocarbon class (CICE arts. 4, 6, 9, 36 and 38) is not assessed: {reason} (grade C)."
    match separateIceHeading customs with
    | some "2207" => some s!"5121 ICE line {index + 1}: HS 22.07 ethyl alcohol (CICE arts. 15–21) is not assessed (grade C)."
    | some "2202" => some s!"5121 ICE line {index + 1}: HS 22.02 nonalcoholic beverage (CICE arts. 23 and 27) is not assessed (grade C)."
    | some "2009" => some s!"5121 ICE line {index + 1}: HS 20.09 juice or must (CICE arts. 23 and 27) is not assessed (grade C)."
    | some "21069011" => beveragePreparationNote "2106.90.11"
    | some "21069013" => beveragePreparationNote "2106.90.13"
    | some "21069040" => compoundFoodNote "2106.90.40"
    | some "21069050" => compoundFoodNote "2106.90.50"
    | some "23091000" => feedPreparationNote "2309.10.00"
    | some "23099010" => feedPreparationNote "2309.90.10"
    | some "23099020" => feedPreparationNote "2309.90.20"
    | some "24029000" =>
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "product-level incidence not verified"
      some s!"5121 ICE line {index + 1}: HS 2402.90.00 residual cigars, cigarillos or cigarettes (CICE art. 30 and annex) are not assessed: {reason} (grade C)."
    | some "24039900" => some s!"5121 ICE line {index + 1}: HS 2403.99.00 residual tobacco products (CICE art. 30 and annex) are not assessed: product-level incidence not verified (grade C)."
    | some "24041100" => classifiedPreparationNote "2404.11.00" "non-combustion inhalation products containing tobacco or reconstituted tobacco"
    | some "24041210" => classifiedPreparationNote "2404.12.10" "nicotine cartridges, refills or preparations for electronic cigarettes"
    | some "24041290" => classifiedPreparationNote "2404.12.90" "other nicotine inhalation products of subheading 2404.12"
    | some "24041900" => classifiedPreparationNote "2404.19.00" "other non-combustion inhalation products of heading 24.04"
    | some "24049110" => classifiedPreparationNote "2404.91.10" "oral nicotine products intended to help tobacco cessation"
    | some "24049190" => classifiedPreparationNote "2404.91.90" "other oral products of subheading 2404.91"
    | some "24049200" => classifiedPreparationNote "2404.92.00" "percutaneous products of heading 24.04"
    | some "24049900" => classifiedPreparationNote "2404.99.00" "other non-inhalation products of heading 24.04"
    | some "27101229" => some s!"5121 ICE line {index + 1}: HS 2710.12.29 other special spirits (CICE arts. 6, 36 and 38 and annex) are not assessed: fuel and industrial use treatment not established (grade C)."
    | some "27101290" => some s!"5121 ICE line {index + 1}: HS 2710.12.90 other light oils (CICE arts. 6, 36 and 38 and annex) are not assessed: fuel and industrial use treatment not established (grade C)."
    | some "27111100" =>
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying consumption release and excise measurement unit not verified"
      some s!"5121 ICE line {index + 1}: HS 2711.11.00 declared liquefied natural gas class (CICE arts. 4, 6, 9, 36 and 38) is not assessed: {reason} (grade C)."
    | some "27111200" => liquefiedHydrocarbonNote "2711.12.00"
    | some "27111300" => liquefiedHydrocarbonNote "2711.13.00"
    | some "27111910" => some s!"5121 ICE line {index + 1}: HS 2711.19.10 domestic-use LPG mixture (CICE arts. 36 and 38 and annex) is not assessed: excise measurement unit not verified (grade C)."
    | some "33030000" =>
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying consumption release and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS 3303.00.00 perfume or toilet water (CICE arts. 4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    | some "33049110" =>
      if classifiedIceDateSupported g.year facts then none
      else some s!"5121 ICE line {index + 1}: HS 3304.91.10 baby powder (CICE art. 9 and annex) is not assessed: applicable dated tariff not verified (grade C)."
    | some "33049190" =>
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else "qualifying consumption release and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS 3304.91.90 other cosmetic powder (CICE arts. 4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    | some "33041000" => classifiedPreparationNote "3304.10.00" "lip makeup"
    | some "33042000" => classifiedPreparationNote "3304.20.00" "eye makeup"
    | some "33043000" => classifiedPreparationNote "3304.30.00" "manicure or pedicure preparation"
    | some "33049910" => classifiedPreparationNote "3304.99.10" "retail-packaged petroleum jelly"
    | some "33049920" => classifiedPreparationNote "3304.99.20" "skin lotion"
    | some "33049930" => classifiedPreparationNote "3304.99.30" "glycerine"
    | some "33049990" => classifiedPreparationNote "3304.99.90" "other beauty preparation"
    | some "33051000" => classifiedPreparationNote "3305.10.00" "hair preparation"
    | some "33052000" => classifiedPreparationNote "3305.20.00" "hair preparation"
    | some "33053000" => classifiedPreparationNote "3305.30.00" "hair preparation"
    | some "33059000" => classifiedPreparationNote "3305.90.00" "hair preparation"
    | some "33073000" => classifiedPreparationNote "3307.30.00" "bath preparation"
    | some "33074100" => classifiedPreparationNote "3307.41.00" "burning room preparation"
    | some "33074900" => classifiedPreparationNote "3307.49.00" "other room preparation"
    | some "33079000" => classifiedPreparationNote "3307.90.00" "other preparation of heading 33.07"
    | some "36041000" => classifiedPreparationNote "3604.10.00" "declared article class"
    | some "36049000" => classifiedPreparationNote "3604.90.00" "declared article class"
    | some "39232920" => packagingNote "3923.29.20"
    | some "39233030" => packagingNote "3923.30.30"
    | some "39239090" => packagingNote "3923.90.90"
    | some "43031000" => classifiedPreparationNote "4303.10.00" "fur apparel or clothing accessory"
    | some "43039000" => classifiedPreparationNote "4303.90.00" "other fur article of heading 43.03"
    | some "43040000" => classifiedPreparationNote "4304.00.00" "artificial fur or article thereof"
    | some "67021000" => classifiedPreparationNote "6702.10.00" "artificial flowers, foliage or fruit of plastic"
    | some "67029000" => classifiedPreparationNote "6702.90.00" "artificial flowers, foliage or fruit of other materials"
    | some "67030000" => classifiedPreparationNote "6703.00.00" "prepared material for wigs or similar articles"
    | some "67041100" => classifiedPreparationNote "6704.11.00" "complete synthetic-textile wig"
    | some "67041900" => classifiedPreparationNote "6704.19.00" "other synthetic-textile article of heading 67.04"
    | some "67042000" => classifiedPreparationNote "6704.20.00" "hair article of heading 67.04"
    | some "67049000" => classifiedPreparationNote "6704.90.00" "article of other materials of heading 67.04"
    | some "71011000" => classifiedPreparationNote "7101.10.00" "natural pearls"
    | some "71012100" => classifiedPreparationNote "7101.21.00" "unworked cultured pearls"
    | some "71012200" => classifiedPreparationNote "7101.22.00" "worked cultured pearls"
    | some "71021000" => classifiedPreparationNote "7102.10.00" "unsorted diamonds"
    | some "71023100" => classifiedPreparationNote "7102.31.00" "rough or simply sawn, cleaved or bruted nonindustrial diamonds"
    | some "71023900" => classifiedPreparationNote "7102.39.00" "other nonindustrial diamonds"
    | some "71031000" => classifiedPreparationNote "7103.10.00" "rough or simply sawn or shaped non-diamond gemstones"
    | some "71039100" => classifiedPreparationNote "7103.91.00" "otherwise worked rubies, sapphires or emeralds"
    | some "71039900" => classifiedPreparationNote "7103.99.00" "other otherwise worked non-diamond gemstones"
    | some "71041000" => classifiedPreparationNote "7104.10.00" "piezoelectric quartz of heading 71.04"
    | some "71042100" => classifiedPreparationNote "7104.21.00" "rough or simply sawn or shaped synthetic or reconstructed diamonds"
    | some "71042900" => classifiedPreparationNote "7104.29.00" "other rough or simply sawn or shaped synthetic or reconstructed stones"
    | some "71049100" => classifiedPreparationNote "7104.91.00" "other synthetic or reconstructed diamonds"
    | some "71049900" => classifiedPreparationNote "7104.99.00" "remaining synthetic or reconstructed stones of heading 71.04"
    | some "71070000" => classifiedPreparationNote "7107.00.00" "unwrought or semi-manufactured base metal clad with silver"
    | some "71081100" => classifiedPreparationNote "7108.11.00" "nonmonetary gold powder"
    | some "71081200" => classifiedPreparationNote "7108.12.00" "other unwrought nonmonetary gold"
    | some "71081300" => classifiedPreparationNote "7108.13.00" "other semi-manufactured nonmonetary gold"
    | some "71090000" => classifiedPreparationNote "7109.00.00" "unwrought or semi-manufactured base metal or silver clad with gold"
    | some "71101100" => classifiedPreparationNote "7110.11.00" "unwrought or powdered platinum"
    | some "71101900" => classifiedPreparationNote "7110.19.00" "other platinum of heading 71.10"
    | some "71102100" => classifiedPreparationNote "7110.21.00" "unwrought or powdered palladium"
    | some "71102900" => classifiedPreparationNote "7110.29.00" "other palladium of heading 71.10"
    | some "71103100" => classifiedPreparationNote "7110.31.00" "unwrought or powdered rhodium"
    | some "71103900" => classifiedPreparationNote "7110.39.00" "other rhodium of heading 71.10"
    | some "71104100" => classifiedPreparationNote "7110.41.00" "unwrought or powdered iridium, osmium or ruthenium"
    | some "71104900" => classifiedPreparationNote "7110.49.00" "other iridium, osmium or ruthenium of heading 71.10"
    | some "71110000" => classifiedPreparationNote "7111.00.00" "unwrought or semi-manufactured base metal, silver or gold clad with platinum"
    | some "71131100" => classifiedPreparationNote "7113.11.00" "silver jewellery or parts"
    | some "71131900" => classifiedPreparationNote "7113.19.00" "jewellery or parts of other precious metals"
    | some "71132000" => classifiedPreparationNote "7113.20.00" "jewellery or parts of base metal clad with precious metal"
    | some "71141100" => classifiedPreparationNote "7114.11.00" "silver goldsmiths' wares or parts"
    | some "71141900" => classifiedPreparationNote "7114.19.00" "goldsmiths' wares or parts of other precious metals"
    | some "71142000" => classifiedPreparationNote "7114.20.00" "goldsmiths' wares or parts of base metal clad with precious metal"
    | some "71159000" => classifiedPreparationNote "7115.90.00" "other articles of precious metal or metal clad with precious metal of heading 71.15"
    | some "71161000" => classifiedPreparationNote "7116.10.00" "articles of natural or cultured pearls"
    | some "71162000" => classifiedPreparationNote "7116.20.00" "articles of precious, semiprecious, synthetic or reconstructed stones"
    | some "71171100" => classifiedPreparationNote "7117.11.00" "base-metal cuff links and other studs of heading 71.17"
    | some "71171900" => classifiedPreparationNote "7117.19.00" "other base-metal imitation jewellery"
    | some "71179000" => classifiedPreparationNote "7117.90.00" "remaining imitation jewellery of heading 71.17"
    | some "71181000" => classifiedPreparationNote "7118.10.00" "non-gold coins that are not legal tender"
    | some "71189000" => classifiedPreparationNote "7118.90.00" "other coins of heading 71.18"
    | some "85171300" => classifiedPreparationNote "8517.13.00" "smartphones"
    | some "85176220" => classifiedPreparationNote "8517.62.20" "smartwatches"
    | some "85287210" =>
      if classifiedIceDateSupported g.year facts then none
      else some s!"5121 ICE line {index + 1}: HS 8528.72.10 colour television receiver not exceeding 46 inches (CICE art. 9 and annex) is not assessed: applicable dated tariff not verified (grade C)."
    | some "85287290" => classifiedPreparationNote "8528.72.90" "other colour television receivers of subheading 8528.72"
    | some "85434000" => classifiedPreparationNote "8543.40.00" "electronic cigarettes and similar personal electric vaporisers"
    | some "87021010" => busScopeNote "8702.10.10" "diesel four-wheel-drive vehicle" true
    | some "87021020" => busScopeNote "8702.10.20" "diesel four-wheel-drive vehicle" (g.year == 2025)
    | some "87022000" => busScopeNote "8702.20.00" "hybrid vehicle" true
    | some "87023000" => busScopeNote "8702.30.00" "hybrid vehicle" true
    | some "87024000" => electricBusNote "8702.40.00" 2025
    | some "87024010" => electricBusNote "8702.40.10" 2026
    | some "87024020" => electricBusNote "8702.40.20" 2026
    | some "87029010" => busScopeNote "8702.90.10" "other four-wheel-drive vehicle" (g.year == 2025)
    | some "87029020" => busScopeNote "8702.90.20" "other four-wheel-drive vehicle" (g.year == 2025)
    | some "87029090" => busScopeNote "8702.90.90" "other vehicle" (g.year == 2025)
    | some "87031010" => specialPassengerNote "8703.10.10"
    | some "87031020" => specialPassengerNote "8703.10.20"
    | some "87032110" => passengerAgeNote "8703.21.10"
    | some "87032120" => passengerAgeNote "8703.21.20"
    | some "87032210" => passengerAgeNote "8703.22.10"
    | some "87032220" => passengerAgeNote "8703.22.20"
    | some "87032330" => passengerAgeNote "8703.23.30"
    | some "87032390" => passengerAgeNote "8703.23.90"
    | some "87032430" => passengerAgeNote "8703.24.30"
    | some "87032490" => passengerAgeNote "8703.24.90"
    | some "87033110" => dieselPassengerNote "8703.31.10"
    | some "87033120" => dieselPassengerNote "8703.31.20"
    | some "87033230" => dieselPassengerNote "8703.32.30"
    | some "87033290" => dieselPassengerNote "8703.32.90"
    | some "87033330" => dieselPassengerNote "8703.33.30"
    | some "87033390" => dieselPassengerNote "8703.33.90"
    | some "87034000" => passengerHybridNote "8703.40.00" false
    | some "87035000" => passengerHybridNote "8703.50.00" false
    | some "87036000" => passengerHybridNote "8703.60.00" true
    | some "87037000" => passengerHybridNote "8703.70.00" true
    | some "87038000" => passengerEvNote "8703.80.00" (g.year == 2025)
    | some "87038010" => passengerEvNote "8703.80.10" (g.year == 2026)
    | some "87038020" => passengerEvNote "8703.80.20" (g.year == 2026)
    | some "87039010" => residualPassengerNote "8703.90.10"
    | some "87039020" => residualPassengerNote "8703.90.20"
    | some "87042110" => doubleCabNote "8704.21.10" "compression-ignition"
    | some "87042120" => doubleCabNote "8704.21.20" "compression-ignition"
    | some "87042130" => doubleCabNote "8704.21.30" "compression-ignition"
    | some "87042140" => doubleCabNote "8704.21.40" "compression-ignition"
    | some "87043110" => doubleCabNote "8704.31.10" "spark-ignition"
    | some "87043120" => doubleCabNote "8704.31.20" "spark-ignition"
    | some "87113000" => motorcycleNote "8711.30.00"
    | some "87114000" => motorcycleNote "8711.40.00"
    | some "87115000" => motorcycleNote "8711.50.00"
    | some "87119000" => motorcycleNote "8711.90.00"
    | some "87161000" =>
      let reason := if !classifiedIceDateSupported g.year facts then "applicable dated tariff not verified"
        else if g.year == 2026 then "applicable caravan-trailer tariff and qualifying consumption release not verified"
        else "qualifying consumption release, valuation basis and industrial-use status not established"
      some s!"5121 ICE line {index + 1}: HS 8716.10.00 caravan-type trailer (CICE arts. 2–4, 6, 9 and 11) is not assessed: {reason} (grade C)."
    | some "88010010" => nonMotorAircraftNote "8801.00.10"
    | some "88010020" => nonMotorAircraftNote "8801.00.20"
    | some "88010030" => nonMotorAircraftNote "8801.00.30"
    | some "88010090" => nonMotorAircraftNote "8801.00.90"
    | some "89031100" => recreationalVesselNote "8903.11.00"
    | some "89031200" => recreationalVesselNote "8903.12.00"
    | some "89031900" => recreationalVesselNote "8903.19.00"
    | some "89032100" => recreationalVesselNote "8903.21.00"
    | some "89032200" => recreationalVesselNote "8903.22.00"
    | some "89032300" => recreationalVesselNote "8903.23.00"
    | some "89033100" => recreationalVesselNote "8903.31.00"
    | some "89033200" => recreationalVesselNote "8903.32.00"
    | some "89033300" => recreationalVesselNote "8903.33.00"
    | some "89039300" => recreationalVesselNote "8903.93.00"
    | some "89039900" => recreationalVesselNote "8903.99.00"
    | some "95042000" => gamingEquipmentNote "9504.20.00"
    | some "95043000" => gamingEquipmentNote "9504.30.00"
    | some "95044000" => gamingEquipmentNote "9504.40.00"
    | some "95045000" => gamingEquipmentNote "9504.50.00"
    | some "95049000" => gamingEquipmentNote "9504.90.00"
    | some "97012100" => handmadeArtNote "9701.21.00"
    | some "97012200" => handmadeArtNote "9701.22.00"
    | some "97012900" => handmadeArtNote "9701.29.00"
    | some "97019100" => handmadeArtNote "9701.91.00"
    | some "97019200" => handmadeArtNote "9701.92.00"
    | some "97019900" => handmadeArtNote "9701.99.00"
    | some "97021000" => originalArtNote "9702.10.00" "original print"
    | some "97029000" => originalArtNote "9702.90.00" "original print"
    | some "97031000" => originalArtNote "9703.10.00" "original sculpture"
    | some "97039000" => originalArtNote "9703.90.00" "original sculpture"
    | some "97051000" => collectorsAntiquesNote "9705.10.00" "collectors' piece"
    | some "97052200" => collectorsAntiquesNote "9705.22.00" "collectors' piece"
    | some "97052900" => collectorsAntiquesNote "9705.29.00" "collectors' piece"
    | some "97053100" => collectorsAntiquesNote "9705.31.00" "collectors' piece"
    | some "97053900" => collectorsAntiquesNote "9705.39.00" "collectors' piece"
    | some "97061000" => collectorsAntiquesNote "9706.10.00" "antique"
    | some "97069000" => collectorsAntiquesNote "9706.90.00" "antique"
    | _ => match classifiedTobacco customs with
      | some tariff => match tobaccoOutcome g.year spend facts customs tariff with
        | .ok _ => none
        | .error issue =>
          let articles := match tariff.specific with
            | .perKg _ => "11, 30 and 34"
            | .perThousandSticks _ => "30 and 34"
          some s!"5121 ICE line {index + 1}: HS {tariff.hs} {tariff.product} (CICE arts. {articles}) is not assessed: {issue} (grade C)."
      | none => match classifiedFuel customs with
        | some tariff => match fuelOutcome g.year spend facts tariff with
          | .ok _ => none
          | .error issue => some s!"5121 ICE line {index + 1}: HS {tariff.hs} {tariff.product} (CICE arts. 36 and 38) is not assessed: {issue} (grade C)."
        | none => (classifiedAlcoholCode customs).bind fun code =>
          let product := match code with
            | "22030060" => "HS 2203.00.60 opaque beer"
            | "22042910" => "HS 2204.29.10 diluted wine-type beverage"
            | "22051000" => "HS 2205.10.00 aromatised grape wine"
            | "22059000" => "HS 2205.90.00 aromatised grape wine"
            | _ => if let some tariff := classifiedPureAlcohol code then s!"HS {tariff.hs} {tariff.product}"
                   else "HS 2206.00.00 other fermented beverage"
          (classifiedAlcoholIssue g.year spend facts code).map fun issue =>
            s!"5121 ICE line {index + 1}: {product} (CICE art. 23 and annex) is not assessed: {issue} (grade C)."
/-! Lei 19/2022, CICE arts. 26-28,33-34,38-39 and 2025 annex.
Official AT source: https://www.at.gov.mz/api/documents?root=LEGISLA%C3%87%C3%83O
The published file is "Lei 19-2022 prova o Código do Imposto sobre Consumos
Específicos e revoga a Lei n.º 17_2017, de 28 de Dezembro.".
Qualified subtypes certify the statutory facts, including the required official
certification or supervision. One subtype selects one relief; reliefs are not combined.
Lei 7/2025 art. 5 makes the repeal of art. 27(4) effective only on 1 January 2026. -/
def fuel25 : List ExciseRule :=
  [{ good := .petrol, name := "ICE gasolina para motor", perUnitNum := 771, perUnitDen := 100,
     statute := "CICE art. 38 and annex 2710.12.39, 2025: 7.71 MT/litre" },
   { good := .diesel, name := "ICE gasóleo", perUnitNum := 427, perUnitDen := 100,
     statute := "CICE art. 38 and annex 2710.19.39, 2025: 4.27 MT/litre" }]

def relief25 (s : Spend) (x : SpendX) : Int :=
  let alcohol := s.good == .beer || s.good == .wine || s.good == .spirits
  if alcohol && MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle26CustomsDestruction» then 0
  else if s.good == .cigarettes && MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle33ControlledDestruction» then 0
  else if !x.imported && (alcohol || s.good == .cigarettes) &&
      MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle28CertifiedLocal» then 25
  else if !x.imported && alcohol && MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle27Year1» then 70
  else if !x.imported && alcohol && MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle27Year2» then 80
  else if !x.imported && alcohol && MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle27Year3» then 90
  else if s.good == .diesel && MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle39VerifiedAgriculture» then 50
  else 100

def classifiedAlcoholCharges (g : CanonGlobal) : List Charge :=
  (consumptionC g).filterMap fun (spend, facts, customs) =>
    (classifiedAlcoholCode customs).bind fun code =>
    if (classifiedAlcoholIssue g.year spend facts code).isSome then none else
    let opaqueBeer := code == "22030060"
    let dilutedWine := code == "22042910"
    let aromatisedWine := aromatisedWineHs code
    let pureAlcohol := classifiedPureAlcohol code
    let product := { spend with good := if opaqueBeer then .beer else (pureAlcohol.map (·.good)).getD .wine }
    let imported := facts.imported || (customs.origin != TaxKernel.Global.OriginIn.absent && customs.origin != (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.MZ) && customs.origin != TaxKernel.Global.OriginIn.domestic)
    let production := { facts with imported := imported }
    let relief := relief25 product production
    let factor := if g.year == 2026 && (relief == 70 || relief == 80 || relief == 90) then 100 else relief
    let extension := if g.year == 2026 then "; Lei n.º 7/2025, BR n.º 248, 2.º Suplemento, art. 1" else ""
    let qualification := if factor == 100 then "" else "; CICE arts. 26–28, qualified subtype " ++ facts.sub
    let tariff := if opaqueBeer then " and annex HS 2203.00.60 (5.50 MT per litre of beer)"
      else if dilutedWine then ", 23(2) and annex HS 2204.29.10 (470 MT per litre of pure alcohol)"
      else if let some hs := aromatisedWine then s!", art. 27 and annex HS {hs} (619 MT per litre of pure alcohol)"
      else if let some line := pureAlcohol then
        s!"{line.additionalIncidence}, art. 27 and annex HS {line.hs} ({line.perPureLitre} MT per litre of pure alcohol)"
      else " and annex HS 2206.00.00 (475 MT per litre of pure alcohol)"
    let rule : ExciseRule := {
      good := product.good
      name := if opaqueBeer then "ICE cervejas opacas" else if dilutedWine then "ICE bebidas do tipo vinho"
        else if aromatisedWine.isSome then "ICE vinhos aromatizados"
        else if let some line := pureAlcohol then line.name else "ICE outras bebidas fermentadas"
      perUnitNum := (if opaqueBeer then 11 else if dilutedWine then 470 else if aromatisedWine.isSome then 619
        else if let some line := pureAlcohol then line.perPureLitre else 475) * factor
      perUnitDen := if opaqueBeer then 200 else 100
      onPureAlcohol := !opaqueBeer
      statute := "CICE art. 23(1)(b)" ++ tariff ++ extension ++ qualification }
    some (rule.toCharge g.year product production)

def charges25 (g : CanonGlobal) : List Charge :=
  classifiedAlcoholCharges g ++ classifiedTobaccoCharges g ++ classifiedFuelCharges g ++ nonIncidenceIceCharges g ++ (ordinaryExciseLines g).flatMap fun (s, x) =>
    let factor := relief25 s x
    let rules : List ExciseRule := ((accises.map R4.Exc.toRule) ++ fuel25).map fun r =>
      { r with perUnitNum := r.perUnitNum * factor, perUnitDen := r.perUnitDen * 100, statute := r.statute ++ (if factor == 100 then "" else "; CICE arts. 26-28,33,39, explicitly qualified subtype " ++ x.sub) }
    (rules.filter (fun r => r.appliesTo g.year s x)).map (fun r => r.toCharge g.year s x)

def excise : Family :=
  { (R4.exciseFamily "Imposto sobre Consumos Específicos" accises) with
    run := fun args g prev => if g.year == 2025 then charges25 g
      else (R4.exciseFamily "Imposto sobre Consumos Específicos" accises).run args g prev }
-- Código do ICE tabela 2203.00.10 (475 MT/l alc., 2025): 10000 paid for 1 unit(s) at 5 % vol → 23
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .beer, name := "ICE cervejas de malte", perUnitNum := 475000, perUnitDen := 1000, vatBp := 1600, onPureAlcohol := true, statute := "Código do ICE tabela 2203.00.10 (475 MT/l alc., 2025)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [23]
-- Código do ICE tabela 2204.21.00 (619 MT/l alc., 2025): 10000 paid for 1 unit(s) at 12 % vol → 74
#guard (R4.exciseCharges [{ good := .wine, name := "ICE vinhos", perUnitNum := 619000, perUnitDen := 1000, vatBp := 1600, onPureAlcohol := true, statute := "Código do ICE tabela 2204.21.00 (619 MT/l alc., 2025)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [74]
-- Código do ICE tabela 2208 (460 MT/l alc., 2025): 10000 paid for 1 unit(s) at 40 % vol → 184
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .spirits, name := "ICE bebidas espirituosas", perUnitNum := 460000, perUnitDen := 1000, vatBp := 1600, onPureAlcohol := true, statute := "Código do ICE tabela 2208 (460 MT/l alc., 2025)" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [184]
-- Código do ICE tabela 2402.20.00 (540 MT por mil, 2025): 10000 paid for 1 unit(s) at 0 % vol → 0
#guard (R4.exciseCharges [{ good := .cigarettes, name := "ICE cigarros", perUnitNum := 540, perUnitDen := 1000, vatBp := 1600, statute := "Código do ICE tabela 2402.20.00 (540 MT por mil, 2025)" }] [{ good := .cigarettes, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [0]

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  separateIceNotes g ++ ["art. 9 exemptions (health services, education, financial services, basic foods, ...) and art. 10 reduced regimes are not applied: only the amended paragraphs were read", "soft drinks are taxed per gram of added sugar per 100 ml (2202.99.10: 0,0147 MT in 2025): the basket carries no sugar content, not applied", "opaque beer (5,50 MT/l) requires a separate product classification; 2025 petrol and diesel use CICE art. 38; qualified 2025 relief subtypes implement arts. 26-28,33,39"]

end MzGlobal
