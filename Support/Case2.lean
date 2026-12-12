-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case2 : Table := ⟨16, [13], [5,11], [(7,1,7107901808)]⟩


set_option maxRecDepth 5000 in
theorem b2_0 : block case2.cost 0 11 = 540366793460 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_1 : block case2.cost 2048 11 = 34275163647 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_2 : block case2.cost 4096 11 = 17820752967 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_3 : block case2.cost 6144 11 = 11727375831 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_4 : block case2.cost 8192 11 = 9070108878 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_5 : block case2.cost 10240 11 = 6505724212 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_6 : block case2.cost 12288 11 = 5268598858 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_7 : block case2.cost 14336 11 = 4499694061 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_8 : block case2.cost 16384 11 = 3865530493 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_9 : block case2.cost 18432 11 = 2990827090 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_10 : block case2.cost 20480 11 = 2502463365 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_11 : block case2.cost 22528 11 = 2335710967 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_12 : block case2.cost 24576 11 = 1860051739 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_13 : block case2.cost 26624 11 = 1648272820 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_14 : block case2.cost 28672 11 = 1623349504 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_15 : block case2.cost 30720 11 = 1333365021 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_16 : block case2.cost 32768 11 = 1220004698 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_17 : block case2.cost 34816 11 = 999010581 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_18 : block case2.cost 36864 11 = 963359300 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_19 : block case2.cost 38912 11 = 811732440 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_20 : block case2.cost 40960 11 = 684609689 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_21 : block case2.cost 43008 11 = 528203061 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_22 : block case2.cost 45056 11 = 489081856 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_23 : block case2.cost 47104 11 = 436484773 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_24 : block case2.cost 49152 11 = 370529919 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_25 : block case2.cost 51200 11 = 319218562 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_26 : block case2.cost 53248 11 = 240347679 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_27 : block case2.cost 55296 11 = 201585554 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_28 : block case2.cost 57344 11 = 143218895 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_29 : block case2.cost 59392 11 = 98994424 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_30 : block case2.cost 61440 11 = 59216677 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b2_31 : block case2.cost 63488 11 = 17887999 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total2 : block case2.cost 0 16 = 655277269020 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b2_0 b2_1) (joinBlocks b2_2 b2_3)) (joinBlocks (joinBlocks b2_4 b2_5) (joinBlocks b2_6 b2_7))) (joinBlocks (joinBlocks (joinBlocks b2_8 b2_9) (joinBlocks b2_10 b2_11)) (joinBlocks (joinBlocks b2_12 b2_13) (joinBlocks b2_14 b2_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b2_16 b2_17) (joinBlocks b2_18 b2_19)) (joinBlocks (joinBlocks b2_20 b2_21) (joinBlocks b2_22 b2_23))) (joinBlocks (joinBlocks (joinBlocks b2_24 b2_25) (joinBlocks b2_26 b2_27)) (joinBlocks (joinBlocks b2_28 b2_29) (joinBlocks b2_30 b2_31)))))

theorem cert2 : case2.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case2) (a := 50) (K := 1999) (d := 16) (v := 655277269020)
    rfl total2 (by decide +kernel)

end NoThreeCount
