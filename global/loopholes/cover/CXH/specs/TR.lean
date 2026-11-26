namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Türkiye (Gelir Vergisi Kanunu 193; 1475 sayılı İş Kanunu md. 14; mevzuat.gov.tr) -/

def trRules (tavan : Int) : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Ticari kazanç (gerçek usul)",
    statute := "GVK md. 37, 38 (ticari kazanç: hasılat eksi giderler), md. 103",
    taxable := fun a _ => if flag a "simplifiedRegime" then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Basit usulde vergilendirilen ticari kazanç istisnası",
    statute := "GVK md. 46-51 (basit usul şartları), Mükerrer md. 20/A (basit usule tabi mükelleflerin kazançları gelir vergisinden müstesnadır)",
    taxable := fun a _ => if flag a "simplifiedRegime" then num a "businessRevenue" else 0, acts := [] },
  { key := "terminationPayment", who := .adult, name := "Kıdem tazminatının istisnayı aşan kısmı",
    statute := "GVK md. 25/7 ve 1475 sayılı İş Kanunu md. 14 (kanuni kıdem tazminatı, her hizmet yılı için devlet memurlarına ödenen en yüksek emekli ikramiyesini aşmamak üzere istisnadır; 1/1/2025 tavanı 46.655,43 TL, 1/1/2026 tavanı 64.948,77 TL; yılın ikinci yarısındaki tavan uygulanmaz)",
    taxable := fun a _ => pos (num a "terminationPayment" - tavan * num a "serviceYears"), acts := [.add "wages" .pit] },
  { key := "employerHousingValue", who := .adult, name := "İşverence sağlanan konut (ayni ücret)",
    statute := "GVK md. 61, 63 (konut tedariki suretiyle sağlanan menfaatler emsal kirasına göre değerlenir; md. 23/9 100 m2'ye kadar işverene ait konut istisnası uygulanmaz)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "childEarnings", who := .child, name := "Çocuğun kendi ücret geliri vergisi",
    statute := "GVK md. 1, md. 61 (küçük çocuğa işletmeden ödenen ücretler gider kabul edilmez, md. 41/2)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules25 : List Rule := trRules 46655
def rules26 : List Rule := trRules 64948
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
