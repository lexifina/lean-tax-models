import KpGlobal.Pit

/-!
# DPRK corporate taxation: held official historical scope text

The Korean-government Unification Legal Database holds the consolidated Law on Taxation of Foreign-invested Enterprises and Foreigners dated 2020-10-08 (official record and held-file hash in `asiapac/kp/law/unilaw_kp_foreign_tax_2020-10-08.source.md`). Article 6 states `이 법은 우리 나라 령역에서 경제거래를 하거나 소득을 얻는 외국투자기업(외국투자은행 포함)과 외국인(해외동포 포함)에게 적용한다.` Article 7 states `...조약에서 이 법과 다르게 정한 사항이 있을 경우에는 그에 따른다.` The stated scope is foreign-invested enterprises (including banks) and foreign persons (including overseas Koreans) transacting or earning income in DPRK territory, subject to different treaty terms.

In this 2020 text, article 10 gives 25% of closing profit: `기업소득세의 세률은 결산리윤의 25%로 한다.` Article 16 gives 14% to enterprises created in a special economic zone: `특수경제지대에 창설된 외국투자기업에 대한 기업소득세의 세률은 결산리윤의 14%로`; it gives 10% to encouraged sectors, including high technology, infrastructure construction and scientific research: `첨단기술부문, 하부구조건설부문, 과학연구부문 같은 장려부문의 기업소득세의 세률은 결산리윤의 10%로 낮추어준다.` Article 16 does not name Rason in that provision. These quoted rates belong only to the held 2020 text; its record does not establish force in 2025 or 2026.

The model has no foreign-invested-enterprise, foreign-person, treaty, special-zone, sector, income-base or relief inputs, and this module computes no corporate tax. Those statutory conditions and each model gap are mapped in the cited source note. No historical amount is applied.
-/

namespace KpGlobal.Corporate
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 0

end KpGlobal.Corporate
