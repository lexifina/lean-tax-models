import MkGlobal.Main
/-! Exact-value pins (agent O8C, 13 Dec 2026) for 2026 rate literals in MK PIT sub-models.
Texts: mk/law (north-macedonia-law @0a26f824), see ARCHIVE_INDEX.tsv. PIT Act 241/2018, art. 11 as replaced by
274/2022 art. 1 (in force 1 Jan 2023, no later amendment): «по стапка од 10%», «игри на среќа ... 15%». -/
namespace MkGlobal.PinsO8c
open Lean TaxKernel TaxKernel.Global
def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
def m0 : GlobalModel := { code := "MK", currency := "MKD", pit := fun _ _ => Json.null, year := 2026 }
def run (w : DatedModel → DatedModel) (s : String) : List Int × List String :=
  let dm := w { base := { m0 with year := 2025 }, years := [m0] }
  match dm.forYear 2026 with
  | some m => let g := gl s; ((m.computeGlobal [] g).charges.map (·.due), m.unsupported [] g)
  | none => ([], ["no year"])
def inc (r : String) : String := "{\"id\":\"t\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"resident\":true}]},\"incomes\":[{\"person\":0,\"payerResident\":true,\"withheld\":0," ++ r ++ "}]}"
def gam (n : Nat) : String := "{\"id\":\"t\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"lottery\",\"winnings\":" ++ toString n ++ ",\"date\":\"2026-05-02\"}]}"
def rent (n : Nat) : String := "{\"id\":\"t\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"resident\":true}]},\"incomes\":[{\"kind\":\"rent\",\"person\":0,\"amount\":" ++ toString n ++ ",\"date\":\"2026-05-02\",\"payerResident\":true,\"amountBasis\":\"gross\",\"currency\":\"MKD\",\"propertyCountry\":\"MK\",\"grossIncludesTenantCosts\":true,\"withheld\":0,\"payerKeepsBooks\":true,\"rentClass\":\"furnishedLease\",\"premisesUse\":\"residential\"}]}"
def rr (w c : String) : String := inc ("\"kind\":\"royalty\",\"amount\":123400,\"rightsClass\":\"" ++ c ++ "\",\"rightType\":\"patent\",\"rightsCapacity\":\"original\",\"workClass\":\"" ++ w ++ "\",\"date\":\"2026-05-02\"")
def pr (n : Nat) : String := inc ("\"kind\":\"practiceCompensation\",\"amount\":" ++ toString n ++ ",\"paymentClass\":\"studentInstruction\",\"payer\":\"institution\",\"amountBasis\":\"gross\",\"includedInPayroll\":false,\"payerRef\":\"U1\",\"trainingMonth\":\"2026-05\",\"date\":\"2026-05-02\"")
-- provenance: statute (mk_2022_sv274-61525_art-001.md d2621e89 «15%» games of chance; art-067 cff0b936 «не го надминува износот од 5.000 денари»: 123460·15/100 = 18519)
#guard (run MkGlobal.Gambling.dated (gam 123460)).1 = [0, 0, 0, 18519]
-- provenance: statute (art-067 cff0b936: 5000 does not exceed 5.000 denars, exempt)
#guard (run MkGlobal.Gambling.dated (gam 5000)).1 = [0, 0, 0]
-- provenance: statute (art-001 d2621e89 15 %, whole winnings above threshold: 5020·15/100 = 753)
#guard (run MkGlobal.Gambling.dated (gam 5020)).1 = [0, 0, 0, 753]
-- provenance: statute (art-053 a4b5f98d «опремени станбени ... 15% од доходот» costs; 10 % rate: 123400·85/100 = 104890, ·10/100 = 10489)
#guard (run MkGlobal.RentalReceipts.dated (rent 123400)).1 = [0, 0, 0, 10489]
-- provenance: statute (art-001 d2621e89 «10%»; interest on loan: 123450·10/100 = 12345)
#guard (run MkGlobal.Interest.dated (inc "\"kind\":\"interest\",\"interestClass\":\"loan\",\"amount\":123450,\"date\":\"2026-05-02\"")).1 = [0, 0, 0, 12345]
-- provenance: statute (art-044 97368bb3 «нормираните трошоци во висина од 80%»: 123450·20/100 = 24690, ·10/100 = 2469)
#guard (run MkGlobal.FarmReceipts.dated (inc "\"kind\":\"agriculturalProduce\",\"amount\":123450,\"ownProduction\":true,\"article20Business\":false,\"saleChannel\":\"bookkeepingBuyer\",\"date\":\"2026-05-02\"")).1 = [0, 0, 0, 2469]
-- provenance: statute (art-073 d105a14b costs «50%»: 123460·50/100 = 61730, ·10/100 = 6173)
#guard (run MkGlobal.RecoverableWaste.dated (inc "\"kind\":\"recoverableSolidWaste\",\"amount\":123460,\"saleChannel\":\"bookkeepingBuyer\",\"buyerWastePermitCoversSale\":true,\"lawfullyAcquiredWaste\":true,\"date\":\"2026-05-02\"")).1 = [0, 0, 0, 6173]
-- provenance: statute (art-040 adefd44e point 1: 50 % costs for sculpture: 123400·50/100·10/100 = 6170)
#guard (run MkGlobal.RightsIncome.dated (rr "sculpture" "copyright")).1 = [0, 0, 0, 6170]
-- provenance: statute (art-040 point 2: 40 % costs, musical works: 123400·60/100·10/100 = 7404)
#guard (run MkGlobal.RightsIncome.dated (rr "musicalWork" "copyright")).1 = [0, 0, 0, 7404]
-- provenance: statute (art-040 point 3: 30 % costs, scientific works: 123400·70/100·10/100 = 8638)
#guard (run MkGlobal.RightsIncome.dated (rr "scientificWork" "copyright")).1 = [0, 0, 0, 8638]
-- provenance: statute (art-040 point 4: 20 % costs, translations: 123400·80/100·10/100 = 9872)
#guard (run MkGlobal.RightsIncome.dated (rr "translation" "copyright")).1 = [0, 0, 0, 9872]
-- provenance: statute (art-050 ec857847 (1) 10 % normed costs, industrial property: 123400·90/100·10/100 = 11106)
#guard (run MkGlobal.RightsIncome.dated (rr "x" "industrialProperty")).1 = [0, 0, 0, 11106]
-- provenance: statute (PIT Act 241/2018 art. 12 point 14) mk_2018_sv241-43203_art-012.md 9e6eba5a «до 8.000 денари месечно»: (12340−8000)·10/100 = 434)
#guard (run MkGlobal.PracticeReceipts.dated (pr 12340)).1 = [0, 0, 0, 434]
-- provenance: statute (same point 14: 8000 is within «до 8.000 денари», no tax)
#guard (run MkGlobal.PracticeReceipts.dated (pr 8000)).1 = [0, 0, 0]
-- provenance: official-example (ujp_licno_osloboduvanje_2026.html sha f0329182…: personal allowance for 2026 «131.184» denars)
theorem taxReduction_2026 : MkTax26.taxReduction = 131184 := rfl
end MkGlobal.PinsO8c
