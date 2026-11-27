namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Viet Nam (2025: Law on PIT 04/2007/QH12, Circular 40/2021/TT-BTC, Circular 111/2013/TT-BTC; 2026: Law on PIT 109/2025/QH15, Law 09/2026/QH16, Decrees 68/2026/NĐ-CP, 141/2026/NĐ-CP, 253/2026/NĐ-CP; congbao.chinhphu.vn) -/

def vnClass (a : Json) : String :=
  let vnLocalClass := str a "vnBusinessActivity"
  if vnLocalClass != "" then vnLocalClass else str a "businessActivity"

/- 2025 consolidated PIT Law 103/VBHN-VPQH art. 10(3):
"Phân phối, cung cấp hàng hóa: 0,5%"; "Dịch vụ, xây dựng không bao thầu nguyên vật liệu: 2%";
"Sản xuất, vận tải, dịch vụ có gắn với hàng hóa, xây dựng có bao thầu nguyên vật liệu: 1,5%";
"Hoạt động kinh doanh khác: 1%". These correspond to 50/200/150/100 basis points below. -/
def vnRate25 (a : Json) : Int :=
  match vnClass a with
  | "goods" => 50
  | "services" | "profession" => 200
  | "productionTransport" => 150
  | "other" => 100
  | _ => 0

/- 2026 PIT Law 109/2025 art. 7(3)(đ): "Hoạt động cung cấp sản phẩm và dịch vụ nội dung
thông tin số về giải trí, trò chơi điện tử, phim số, ảnh số, nhạc số, quảng cáo số: thuế suất 5%".
Decree 141/2026 art. 1(1) substitutes "01 tỷ đồng"; Law 109 art. 7(3) limits the elective
turnover route to annual revenue "đến 03 tỷ đồng". -/
def vnRate26 (a : Json) : Int :=
  if vnClass a == "digitalContent" then 500 else vnRate25 a

def vnHasCosts (a : Json) : Bool :=
  match a.getObjVal? "businessCosts" with
  | .ok (.num _) => num a "businessCosts" >= 0
  | _ => false

def vnCite (y26 : Bool) (c25 c26 : String) : String := if y26 then c26 else c25

def vn26Turnover (a : Json) : Bool :=
  let r := num a "businessRevenue"
  r > 1000000000 && r ≤ 3000000000 && flag a "simplifiedRegime"

def vn26ProfitRate (r : Int) : Int :=
  if r ≤ 3000000000 then 1500 else if r ≤ 50000000000 then 1700 else 2000

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "PIT of a household business on revenue",
    statute := "Consolidated PIT Law 103/VBHN-VPQH (2025) art. 10(1)-(3): annual business revenue by stated activity; 0.5% goods, 2% services, 1.5% production/transport and services with goods, 1% other; pre-existing VND 100 million threshold retained pending 2025 VAT/circular verification",
    taxable := fun a _ => let r := num a "businessRevenue"; if r > 100000000 then bp r (vnRate25 a) else 0,
    acts := [.flat "PIT on household business revenue" 10000] },
  { key := "employerHousingValue", who := .adult, name := "Housing provided by the employer",
    statute := "Circular 111/2013/TT-BTC art. 2 (2) (đ) (rent of housing paid by the employer is taxable up to 15 % of total taxable employment income excluding housing)",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 1500), acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's interest",
    statute := "Law on PIT 04/2007/QH12 art. 4 (7) (interest on deposits at credit institutions is exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own PIT on wages",
    statute := "Law on PIT 04/2007/QH12 art. 2, art. 3 (2)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "PIT of a household business on revenue above VND 1 billion",
    statute := "PIT Law 109/2025/QH15 art. 7(3); Law 09/2026/QH16 art. 1; Decree 141/2026/NĐ-CP arts. 1(1), 3: from 1 Jan 2026, elected turnover method only above VND 1 billion and up to VND 3 billion; 0.5% goods, 2% services, 1.5% production/transport and attached-goods services, 5% listed digital content, 1% other on the excess revenue",
    taxable := fun a _ => let r := num a "businessRevenue"; if vn26Turnover a then bp (pos (r - 1000000000)) (vnRate26 a) else 0,
    acts := [.flat "PIT on household business revenue" 10000] },
  { key := "businessRevenue", who := .adult, name := "PIT of an individual business on net profit",
    statute := "Law on PIT 109/2025/QH15 art. 7 (2); Decree 141/2026/NĐ-CP art. 1 (1) (revenue above VND 1 billion on profit method or above VND 3 billion: 15 % up to VND 3 bn, 17 % to VND 50 bn, 20 % above)",
    taxable := fun a _ => let r := num a "businessRevenue";
      if r > 1000000000 && !vn26Turnover a && vnHasCosts a then bp (pos (r - num a "businessCosts")) (vn26ProfitRate r) else 0,
    acts := [.flat "PIT on business profit" 10000] },
  { key := "employerHousingValue", who := .adult, name := "Housing provided by the employer",
    statute := "Decree 253/2026/NĐ-CP art. 5 (2) (h) (rent of housing paid by the employer is taxable up to 15 % of total taxable employment income excluding housing)",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 1500), acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's interest",
    statute := "Law on PIT 109/2025/QH15 art. 4 (6) (interest on deposits at credit institutions is exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own PIT on wages",
    statute := "Law on PIT 109/2025/QH15 art. 2, art. 3 (2)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def disp25 : List DispRule := []
def disp26 : List DispRule := []

/-- A business input without its statutory class or required 2026 profit facts is unpriced. -/
def vnInputNotes (y26 : Bool) (g : CanonGlobal) : List String :=
  let adults := arr (hhJ g) "adults"
  let missingClass := adults.any fun a =>
    let r := num a "businessRevenue"
    if y26 then vn26Turnover a && vnRate26 a == 0
    else r > 100000000 && vnRate25 a == 0
  let missingCosts := y26 && adults.any (fun a =>
    num a "businessRevenue" > 1000000000 && !vn26Turnover a && !vnHasCosts a)
  let invalidElection := y26 && adults.any (fun a =>
    num a "businessRevenue" > 3000000000 && flag a "simplifiedRegime")
  (if missingClass then ["1100 incomplete: businessRevenue requires a statutory business activity class"] else []) ++
  (if missingCosts then ["1100 incomplete: 2026 business profit needs numeric businessCosts or an explicit eligible turnover-method election"] else []) ++
  (if invalidElection then ["1100 incomplete: 2026 turnover-method election is unavailable above VND 3 billion annual revenue"] else [])

def withInputNotes (y26 : Bool) (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ vnInputNotes y26 g }

def dated (d : DatedModel) : DatedModel :=
  let d' := wrapDated rules25 rules26 disp25 disp26 d
  { base := withInputNotes false (d'.base),
    years := (d'.years).map (fun m => withInputNotes ((m.year.toNat?.getD 2026) >= 2026) m) }

def model (m : GlobalModel) : GlobalModel := withInputNotes false (wrap rules25 disp25 m)

end __NS__
