namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Russia (Налоговый кодекс РФ, часть вторая; Федеральный закон 422-ФЗ; consultant.ru) -/

def npd (a : Json) : Bool := flag a "simplifiedRegime" && str a "businessActivity" != "goods" && num a "businessRevenue" ≤ 2400000

def rules25 : List Rule := [
  { key := "terminationPayment", who := .adult, name := "НДФЛ с выходного пособия сверх трехкратного среднемесячного заработка",
    statute := "НК РФ ст. 217 п. 3 (выходное пособие освобождается в сумме, не превышающей трехкратный размер среднего месячного заработка); ст. 422 п. 1 пп. 2 (страховые взносы с превышения)",
    taxable := fun a _ => pos (num a "terminationPayment" - 3 * (num a "wages" / 12)), acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "НДФЛ с доходов от предпринимательской деятельности",
    statute := "НК РФ ст. 210, 221, 227 (доходы за вычетом профессиональных вычетов); ст. 430 (страховые взносы индивидуального предпринимателя: фиксированный размер и 1 % с дохода свыше 300 000 руб.), ст. 221 п. 1 (взносы в составе профессионального вычета)",
    taxable := fun a _ => if npd a then 0 else pos (num a "businessRevenue" - num a "businessCosts"), acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "Налог на профессиональный доход",
    statute := "Федеральный закон 422-ФЗ ст. 4 (доходы до 2,4 млн руб. в год), ст. 10 (4 % с доходов от физических лиц; 6 % от организаций)",
    taxable := fun a _ => if npd a then num a "businessRevenue" else 0, acts := [.flat "Налог на профессиональный доход (4 %)" 400] },
  { key := "employerHousingValue", who := .adult, name := "Оплата жилья работодателем (доход в натуральной форме)",
    statute := "НК РФ ст. 211 п. 2 пп. 1 (оплата за налогоплательщика жилья является доходом в натуральной форме); ст. 420",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "childInvestmentIncome", who := .child, name := "НДФЛ ребенка с процентов по вкладам",
    statute := "НК РФ ст. 207 (налогоплательщики), ст. 214.2 (необлагаемая сумма: 1 млн руб. на ключевую ставку)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "НДФЛ ребенка с заработной платы",
    statute := "НК РФ ст. 207, 208",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
