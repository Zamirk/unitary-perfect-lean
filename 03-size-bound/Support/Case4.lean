-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case4 : Table := ⟨15, [19], [5,11], [(7,1,10132866432),(13,1,2924740028)]⟩


set_option maxRecDepth 5000 in
theorem b4_0 : block case4.cost 0 11 = 533097221763 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_1 : block case4.cost 2048 11 = 28822566058 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_2 : block case4.cost 4096 11 = 15320902862 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_3 : block case4.cost 6144 11 = 9526940736 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_4 : block case4.cost 8192 11 = 6967346612 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_5 : block case4.cost 10240 11 = 4492018327 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_6 : block case4.cost 12288 11 = 3678710027 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_7 : block case4.cost 14336 11 = 2885917179 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_8 : block case4.cost 16384 11 = 2303294989 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_9 : block case4.cost 18432 11 = 1517245496 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_10 : block case4.cost 20480 11 = 1184378483 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_11 : block case4.cost 22528 11 = 944853951 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_12 : block case4.cost 24576 11 = 625862835 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_13 : block case4.cost 26624 11 = 419079043 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_14 : block case4.cost 28672 11 = 263734730 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b4_15 : block case4.cost 30720 11 = 77227898 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total4 : block case4.cost 0 15 = 612127300989 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b4_0 b4_1) (joinBlocks b4_2 b4_3)) (joinBlocks (joinBlocks b4_4 b4_5) (joinBlocks b4_6 b4_7))) (joinBlocks (joinBlocks (joinBlocks b4_8 b4_9) (joinBlocks b4_10 b4_11)) (joinBlocks (joinBlocks b4_12 b4_13) (joinBlocks b4_14 b4_15))))

theorem cert4 : case4.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case4) (a := 50) (K := 1999) (d := 15) (v := 612127300989)
    rfl total4 (by decide +kernel)

end NoThreeCount
