import TaxKernel.Basic

namespace NoGlobal.OwnerIncome
open TaxKernel

def ordinaryBase (totalBase netOwnerIncome : Int) : Int :=
  totalBase - min totalBase (pos netOwnerIncome)

def stateTicks (ordinaryRate totalBase ordinary : Int) : Int :=
  ticksOf ordinaryRate ordinary + ticksOf 2200 (totalBase - ordinary)

end NoGlobal.OwnerIncome
