-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case18 : Table := ⟨16, [], [5], [(7,1,10148125221),(13,1,2939998817),(11,2,4110460666),(19,1,6547017381),(17,2,1713714594)]⟩


set_option maxRecDepth 5000 in
theorem b18_0 : block case18.cost 0 11 = 544311494435 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_1 : block case18.cost 2048 11 = 23784648631 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_2 : block case18.cost 4096 11 = 13494578318 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_3 : block case18.cost 6144 11 = 8478155230 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_4 : block case18.cost 8192 11 = 6824120067 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_5 : block case18.cost 10240 11 = 4487585993 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_6 : block case18.cost 12288 11 = 4115531056 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_7 : block case18.cost 14336 11 = 3285725720 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_8 : block case18.cost 16384 11 = 2857119519 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_9 : block case18.cost 18432 11 = 2125166302 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_10 : block case18.cost 20480 11 = 1943443654 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_11 : block case18.cost 22528 11 = 1715333207 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_12 : block case18.cost 24576 11 = 1405235822 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_13 : block case18.cost 26624 11 = 1232597148 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_14 : block case18.cost 28672 11 = 1214953119 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_15 : block case18.cost 30720 11 = 959494990 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_16 : block case18.cost 32768 11 = 863439053 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_17 : block case18.cost 34816 11 = 657169229 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_18 : block case18.cost 36864 11 = 750124540 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_19 : block case18.cost 38912 11 = 557320747 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_20 : block case18.cost 40960 11 = 488874131 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_21 : block case18.cost 43008 11 = 379164084 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_22 : block case18.cost 45056 11 = 367845640 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_23 : block case18.cost 47104 11 = 310223392 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_24 : block case18.cost 49152 11 = 257366885 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_25 : block case18.cost 51200 11 = 229737249 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_26 : block case18.cost 53248 11 = 170686640 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_27 : block case18.cost 55296 11 = 153984681 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_28 : block case18.cost 57344 11 = 106245642 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_29 : block case18.cost 59392 11 = 67626590 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_30 : block case18.cost 61440 11 = 42507364 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b18_31 : block case18.cost 63488 11 = 13864292 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total18 : block case18.cost 0 16 = 627651363370 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b18_0 b18_1) (joinBlocks b18_2 b18_3)) (joinBlocks (joinBlocks b18_4 b18_5) (joinBlocks b18_6 b18_7))) (joinBlocks (joinBlocks (joinBlocks b18_8 b18_9) (joinBlocks b18_10 b18_11)) (joinBlocks (joinBlocks b18_12 b18_13) (joinBlocks b18_14 b18_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b18_16 b18_17) (joinBlocks b18_18 b18_19)) (joinBlocks (joinBlocks b18_20 b18_21) (joinBlocks b18_22 b18_23))) (joinBlocks (joinBlocks (joinBlocks b18_24 b18_25) (joinBlocks b18_26 b18_27)) (joinBlocks (joinBlocks b18_28 b18_29) (joinBlocks b18_30 b18_31)))))

theorem cert18 : case18.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case18) (a := 50) (K := 1999) (d := 16) (v := 627651363370)
    rfl total18 (by decide +kernel)

end NoThreeCount
