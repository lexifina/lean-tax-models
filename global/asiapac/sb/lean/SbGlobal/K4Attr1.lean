import TaxKernel.Global2

/-!
# SB 1: Goods tax (5112), generated (2026-11-23)

Kind `table_by_class`, input `attr`. Goods Tax Act Cap. 122 and the Second Schedule Amendment Order 2019 (L.N. 73/2019); IRD lists no later order.
2025: Goods Tax Act Cap. 122 s. 69 (rate in the Second Schedule, amendable by Ministerial order) with the Goods Tax (Second Schedule) (Amendment) Order 2019 (L.N. 73 of 28.8.2019): imported goods 15 %, prescribed locally manufactured goods 10 %, rice 5 %; the sale value of imported goods is 130 % of the customs value plus customs duty (s. 30 of the reprint as in force 5.2.2024). Both years: IRD's tax legislation page lists no goods tax order after 2019 and Parliament's Acts lists for 2025 and 2026 hold no tax Act (screen), so the 2019 table applies in 2025 and 2026. (texts read).
2026: Goods Tax Act Cap. 122 s. 69 (rate in the Second Schedule, amendable by Ministerial order) with the Goods Tax (Second Schedule) (Amendment) Order 2019 (L.N. 73 of 28.8.2019): imported goods 15 %, prescribed locally manufactured goods 10 %, rice 5 %; the sale value of imported goods is 130 % of the customs value plus customs duty (s. 30 of the reprint as in force 5.2.2024). Both years: IRD's tax legislation page lists no goods tax order after 2019 and Parliament's Acts lists for 2025 and 2026 hold no tax Act (screen), so the 2019 table applies in 2025 and 2026. (texts read).
Parameters:
* goods tax rates: imported 15 % / local prescribed 10 % / rice 5 % (2025) -> imported 15 % / local prescribed 10 % / rice 5 % (2026); Goods Tax Act Cap. 122 Second Schedule (Order 2019)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace SbGlobal.K4Attr1
open TaxKernel TaxKernel.Global

def name : String := "5112 Goods tax (K4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List OriginLevy :=
  [{ tax := "Goods tax", goods := [.food], subs := ["rice"], rateNum := 5, statute := "Goods Tax Act Cap. 122 s. 69, Second Schedule (Goods Tax (Second Schedule) (Amendment) Order 2019, L.N. 73/2019) item 3: rice 5 %, inside the price" },
   { tax := "Goods tax", goods := [.food, .nonAlcoholic, .beer, .wine, .spirits, .cigarettes, .tobaccoOther, .clothing, .petrol, .diesel, .heatingOil, .gas, .medicines, .books, .newspapers], origin := some true, rateNum := 15, statute := "Goods Tax Act Cap. 122 s. 69, Second Schedule (Goods Tax (Second Schedule) (Amendment) Order 2019, L.N. 73/2019) item 1: imported goods 15 % of the sale value (130 % of the customs value plus duty); the shelf price is taken as the goods-tax-inclusive sale value" },
   { tax := "Goods tax", goods := [.food, .nonAlcoholic, .beer, .wine, .spirits, .cigarettes, .tobaccoOther, .clothing, .petrol, .diesel, .heatingOil, .gas, .medicines, .books, .newspapers], origin := some false, rateNum := 10, unpriced := some "which locally manufactured goods are prescribed (Second Schedule item 2, 10 %) is not read", statute := "Goods Tax Act Cap. 122 s. 69, Second Schedule (Goods Tax (Second Schedule) (Amendment) Order 2019, L.N. 73/2019) item 2" }]

def family25 : Family := { originFamily name levies25 with name := name }
def notes25 (g : CanonGlobal) : List String := originNotes levies25 g

def levies26 : List OriginLevy :=
  [{ tax := "Goods tax", goods := [.food], subs := ["rice"], rateNum := 5, statute := "Goods Tax Act Cap. 122 s. 69, Second Schedule (Goods Tax (Second Schedule) (Amendment) Order 2019, L.N. 73/2019) item 3: rice 5 %, inside the price" },
   { tax := "Goods tax", goods := [.food, .nonAlcoholic, .beer, .wine, .spirits, .cigarettes, .tobaccoOther, .clothing, .petrol, .diesel, .heatingOil, .gas, .books, .newspapers, .recreation, .other], origin := some true, rateNum := 15, statute := "Goods Tax Act Cap. 122 s. 13 (e), s. 21 (1), s. 69, Second Schedule (Goods Tax (Second Schedule) (Amendment) Order 2019, L.N. 73/2019) item 1: imported goods 15 % of the sale value (130 % of the customs value plus duty); the shelf price is taken as the goods-tax-inclusive sale value; drugs and medicines exempt (s. 37, First Schedule item 1); 2026: in force, the VAT Bill 2025 (which would repeal Cap. 122) was not enacted (Island Sun 14.7.2025; Solomon Islands Government, VAT consultations, Sept 2026)" },
   { tax := "Goods tax", goods := [.food, .nonAlcoholic, .beer, .wine, .spirits, .cigarettes, .tobaccoOther, .clothing, .petrol, .diesel, .heatingOil, .gas, .books, .newspapers, .recreation, .other], origin := some false, rateNum := 10, unpriced := some "which locally manufactured goods are prescribed (Second Schedule item 2, 10 %) is not read", statute := "Goods Tax Act Cap. 122 s. 69, Second Schedule (Goods Tax (Second Schedule) (Amendment) Order 2019, L.N. 73/2019) item 2" }]

def family26 : Family := { originFamily name levies26 with name := name }

-- rc 1 Dec 2026: an imported 'other' good is taxed at 15 %, medicines are exempt (First Schedule item 1)
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":11500,\"imported\":true}]}") == [1500]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"medicines\",\"amount\":11500,\"imported\":true}]}") == []
def notes26 (g : CanonGlobal) : List String := originNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"rice\",\"amount\":10500}]}") == [500]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"rice\",\"amount\":10500}]}") == [500]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11500,\"imported\":true}]}") == [1500]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11500,\"imported\":true}]}") == [1500]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":2300,\"quantity\":1000,\"abvBp\":480}],\"importedGoods\":[\"beer\"]}") == [300]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":2300,\"quantity\":1000,\"abvBp\":480}],\"importedGoods\":[\"beer\"]}") == [300]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11000,\"imported\":false}]}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11000,\"imported\":false}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11000,\"imported\":false}]}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11000,\"imported\":false}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":11000}],\"localGoods\":[\"food\"]}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":11000}],\"localGoods\":[\"food\"]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":11000}],\"localGoods\":[\"food\"]}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":11000}],\"localGoods\":[\"food\"]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11500}]}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11500}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11500}]}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":11500}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"rent\",\"amount\":50000,\"imported\":true},{\"good\":\"transport\",\"amount\":20000}]}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"rent\",\"amount\":50000,\"imported\":true},{\"good\":\"transport\",\"amount\":20000}]}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"rice\",\"amount\":21000},{\"good\":\"clothing\",\"amount\":23000,\"imported\":true},{\"good\":\"food\",\"amount\":5000}]}") == [1000, 3000]
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"rice\",\"amount\":21000},{\"good\":\"clothing\",\"amount\":23000,\"imported\":true},{\"good\":\"food\",\"amount\":5000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"rice\",\"amount\":21000},{\"good\":\"clothing\",\"amount\":23000,\"imported\":true},{\"good\":\"food\",\"amount\":5000}]}") == [1000, 3000]
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"rice\",\"amount\":21000},{\"good\":\"clothing\",\"amount\":23000,\"imported\":true},{\"good\":\"food\",\"amount\":5000}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end SbGlobal.K4Attr1
