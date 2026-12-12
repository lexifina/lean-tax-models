import Lean.Data.Json
import TaxKernel.Keys

namespace GermanMinijob
open Lean

inductive Status where
  | insured | exempt | missing | conflict
  deriving BEq

def status (year : Int) (person : Json) : Status :=
  let insured := person.getObjValD TaxKernel.K.«minijobPensionInsured».name
  -- SGB VI §§6(1b),168(1) Nr.1b: a confirmed exemption and a confirmed absence of exemption have opposite effects.
  if year == 2025 || year == 2026 then
    match person.getObjValD TaxKernel.K.«minijobPensionExempt».name with
    | .bool exempt => if insured == Json.bool exempt then .conflict else if exempt then .exempt else .insured
    | _ => if insured == Json.bool true || (insured == Json.null && person.getObjValD TaxKernel.K.«minijobRegularCommercial».name == Json.bool true) then .insured else .missing
  else if insured == Json.bool true then .insured else .missing

def normalize (year : Int) (person : Json) : Json :=
  if (year == 2025 || year == 2026) && (person.getObjValD TaxKernel.K.«minijobPensionExempt».name != Json.null ||
      person.getObjValD TaxKernel.K.«minijobRegularCommercial».name == Json.bool true) then
    person.setObjVal! TaxKernel.K.«minijobPensionInsured».name (.bool (status year person == .insured))
  else person

def missingNote := "Minijob employee pension not determined without confirmed minijobPensionInsured status"
def conflictNote := "Minijob employee pension not determined: conflicting insurance and exemption facts"

def notes (year : Int) (workers : List Json) : List String :=
  (if workers.any (fun person => status year person == .missing) then [missingNote] else []) ++
  (if workers.any (fun person => status year person == .conflict) then [conflictNote] else [])

end GermanMinijob
