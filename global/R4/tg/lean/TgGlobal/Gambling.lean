import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear

namespace TgGlobal.Gambling
open TaxKernel TaxKernel.Global

def taxName : String := "Taxe sur les produits des jeux de hasard"

def operatorRole : RecCond := .textOr TaxKernel.K.«role» ["operator"] "player"

def operatorLevy (gameClasses : List String) (baseKey : String) : RecordLevy :=
  { list := .gambling, oecd := .goodsOther, tax := taxName, kinds := RecList.gambling.kinds,
    conds := [operatorRole, .text TaxKernel.K.«organizerCountry» ["TG"],
      .text TaxKernel.K.«operatorClass» ["gamingClub", "gamingHouse", "casino", "nationalLottery"],
      .text TaxKernel.K.«class» gameClasses],
    base := .field baseKey, above := 0, rate := { bands := [{ rateNum := 7 }], rateDen := 100 },
    statute := "CGI arts. 230–233 : 7 % de la marge brute pour les paris à la cote fixe ; 7 % des recettes brutes pour les paris mutuels et les autres jeux mis à la disposition du public" }

def operatorLevies : List RecordLevy :=
  [operatorLevy ["fixedOdds"] "grossMargin", operatorLevy ["pariMutuel", "otherGames"] "grossReceipts"]

def operatorNotes (g : CanonGlobal) : List String :=
  match readRecs g.raw .gambling with
  | .absent => []
  | .bad _ => recordLevyNotes operatorLevies g
  | .list records =>
    recordLevyNotes operatorLevies g ++ records.zipIdx.filterMap fun (record, index) =>
      if operatorRole.eval .gambling record (index + 1) == .holds &&
        operatorLevies.all (fun levy => levy.condsRes record (index + 1) == .fails) then
        some s!"5120 {taxName}: gambling {index + 1}: organizer country, operator class or game class outside modelled scope"
      else none

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [recordLevyFamily taxName operatorLevies],
    unsupported := fun args g => m.unsupported args g ++ operatorNotes g }

def wrap (d : DatedModel) : DatedModel :=
  let wrapYear (m : GlobalModel) := if m.year == 2026 then wrapModel m else m
  { d with base := wrapModel d.base, years := d.years.map wrapYear }

end TgGlobal.Gambling
