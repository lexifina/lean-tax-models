namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Korea (소득세법; law.go.kr) -/

def rules25 : List Rule := [
  { key := "tuitionPaid", who := .household, name := "교육비 세액공제",
    statute := "소득세법 제59조의4 제3항 (교육비의 15 %: 취학 전 아동과 초중고생 1명당 300만원, 대학생 1명당 900만원 한도), 제59조의4 제9항 (특별세액공제를 신청하지 않은 근로소득자의 표준세액공제 13만원 대신 적용)",
    taxable := fun h _ => pos (min (num h "tuitionPaid") (9000000 * max 1 (arr h "children").length) - 866667),
    acts := [.credit "교육비 세액공제 (표준세액공제 13만원 차감)" 1500 (-1) false] },
  { key := "childInvestmentIncome", who := .child, name := "자녀의 이자소득 (본인 과세)",
    statute := "소득세법 제2조 (거주자), 제14조 제3항 (금융소득 2천만원 이하 분리과세 14 %), 제129조",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "자녀의 근로소득 (본인 과세)",
    statute := "소득세법 제2조, 제20조",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employeeShareBenefit", who := .adult, name := "주식매수선택권 행사이익",
    statute := "소득세법 제20조 제1항 (근로소득), 같은 법 시행령 제38조 제1항 제17호 (주식매수선택권 행사이익)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] } ]

def rules26 : List Rule := rules25

/-- 소득세법 시행령 제167조 제3항: 시가와 거래가액의 차액이 3억원 이상이거나 시가의 5 % 이상이면 시가. -/
def krConnected (d : Json) : Option Json × Int :=
  if !flag d "buyerConnected" || !has d "marketValueAtDisposal" then (some d, 0) else
  let mv := num d "marketValueAtDisposal"
  let p := num d "proceeds"
  if mv - p ≥ 300000000 || mv - p ≥ bp mv 500 then (some (setI d "proceeds" mv), 0) else (some d, 0)

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "특수관계인에 대한 저가양도 (부당행위계산의 부인)",
    statute := "소득세법 제101조 제1항, 같은 법 시행령 제167조 제3항 (시가와의 차액이 3억원 이상이거나 시가의 5 % 이상이면 시가로 계산)",
    rw := krConnected },
  { key := "acquiredBy", name := "상속·증여받은 자산의 취득가액",
    statute := "소득세법 제97조 제1항, 같은 법 시행령 제163조 제9항 (상속개시일·증여일 현재 평가액); 제97조의2 (배우자로부터 증여받은 자산을 10년 이내 양도: 증여자의 취득가액, 10년 이내로 봄)",
    rw := basisRw true true false } ]

def disp26 : List DispRule := disp25

end __NS__
