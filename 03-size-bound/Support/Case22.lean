-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case22 : Table := ⟨16, [], [11], [(5,2,9043492719),(7,1,10148125221),(13,1,2939998817),(19,1,6547017381)]⟩


set_option maxRecDepth 5000 in
theorem b22_0 : block case22.cost 0 11 = 541878936342 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_1 : block case22.cost 2048 11 = 21795960111 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_2 : block case22.cost 4096 11 = 11715178691 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_3 : block case22.cost 6144 11 = 7356322177 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_4 : block case22.cost 8192 11 = 5609991006 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_5 : block case22.cost 10240 11 = 4412266136 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_6 : block case22.cost 12288 11 = 3334177146 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_7 : block case22.cost 14336 11 = 2955915686 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_8 : block case22.cost 16384 11 = 2567800982 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_9 : block case22.cost 18432 11 = 1878004429 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_10 : block case22.cost 20480 11 = 1629139596 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_11 : block case22.cost 22528 11 = 1501172531 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_12 : block case22.cost 24576 11 = 1289820724 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_13 : block case22.cost 26624 11 = 1128461702 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_14 : block case22.cost 28672 11 = 1125852790 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_15 : block case22.cost 30720 11 = 893419762 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_16 : block case22.cost 32768 11 = 776467718 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_17 : block case22.cost 34816 11 = 644011579 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_18 : block case22.cost 36864 11 = 628081780 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_19 : block case22.cost 38912 11 = 489837490 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_20 : block case22.cost 40960 11 = 437437356 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_21 : block case22.cost 43008 11 = 343100299 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_22 : block case22.cost 45056 11 = 346704988 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_23 : block case22.cost 47104 11 = 281331630 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_24 : block case22.cost 49152 11 = 238845941 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_25 : block case22.cost 51200 11 = 210424161 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_26 : block case22.cost 53248 11 = 142108777 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_27 : block case22.cost 55296 11 = 128792827 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_28 : block case22.cost 57344 11 = 101153539 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_29 : block case22.cost 59392 11 = 61155253 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_30 : block case22.cost 61440 11 = 41399970 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b22_31 : block case22.cost 63488 11 = 12568661 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total22 : block case22.cost 0 16 = 615955841780 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b22_0 b22_1) (joinBlocks b22_2 b22_3)) (joinBlocks (joinBlocks b22_4 b22_5) (joinBlocks b22_6 b22_7))) (joinBlocks (joinBlocks (joinBlocks b22_8 b22_9) (joinBlocks b22_10 b22_11)) (joinBlocks (joinBlocks b22_12 b22_13) (joinBlocks b22_14 b22_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b22_16 b22_17) (joinBlocks b22_18 b22_19)) (joinBlocks (joinBlocks b22_20 b22_21) (joinBlocks b22_22 b22_23))) (joinBlocks (joinBlocks (joinBlocks b22_24 b22_25) (joinBlocks b22_26 b22_27)) (joinBlocks (joinBlocks b22_28 b22_29) (joinBlocks b22_30 b22_31)))))

theorem cert22 : case22.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case22) (a := 50) (K := 1999) (d := 16) (v := 615955841780)
    rfl total22 (by decide +kernel)

end NoThreeCount
