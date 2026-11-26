namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Korea (소득세법; law.go.kr) -/

def rules25 : List Rule := [
  { key := "tuitionPaid", who := .household, name := "교육비 세액공제",
    statute := "소득세법 제59조의4 제3항 (교육비의 15 %: 본인 한도 없음, 취학 전 아동·초중고생 1명당 300만원, 대학생 1명당 900만원 한도), 제9항 (표준세액공제 13만원 대신 적용); 지방세특례제한법 제167조의2 제1항 (개인지방소득세 10 % 추가 세액공제)",
    taxable := fun h _ =>
      let ks := arr h "children"
      let cap := if ks.isEmpty then num h "tuitionPaid"
        else isum (ks.map (fun c => if num c "age" ≥ 18 then 9000000 else 3000000))
      pos (min (pos (num h "tuitionPaid")) cap - 866667),
    acts := [.credit "교육비 세액공제 (지방소득세 포함, 표준세액공제 차감)" 1650 (-1) false] },
  { key := "childInvestmentIncome", who := .child, name := "자녀의 이자소득 (본인 과세)",
    statute := "소득세법 제2조 (거주자), 제14조 제3항 (금융소득 2천만원 이하 분리과세 14 %), 제129조",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "자녀의 근로소득 (본인 과세)",
    statute := "소득세법 제2조, 제20조",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employeeShareBenefit", who := .adult, name := "주식매수선택권 행사이익",
    statute := "소득세법 제20조 제1항, 같은 법 시행령 제38조 제1항 제17호 (근무기간 중 행사이익은 근로소득); 국민연금법 제3조; 국민건강보험법 시행령 제33조",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .income] } ]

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

/-! The net value of a home meeting the ten-year cohabitation, single-home and heir conditions. -/
def transfer25 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Qualifying cohabited home value",
    statute := "Inheritance Tax and Gift Tax Act art. 23-2(1) (100 percent of qualifying inherited home value, net of secured debt, up to KRW 600 million; ten years of cohabitation in a single-home household)",
    rw := fun _ xs =>
      let (ys, _) := xs.foldl (fun (acc, left) j =>
        let eligible := str j "kind" == "inheritance" &&
          (str j "relation" == "child" || str j "relation" == "grandchild")
        let cut := if eligible then min left (min (pos (num j "qualifyingHomeValue")) (pos (num j "value"))) else 0
        let j' := if cut == 0 then j else setI j "value" (num j "value" - cut)
        let j' := if cut > 0 && has j "assessed" then setI j' "assessed" (pos (num j "assessed" - cut)) else j'
        (acc ++ [j'], left - cut))
        (([] : List Json), 600000000)
      ys } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end __NS__
