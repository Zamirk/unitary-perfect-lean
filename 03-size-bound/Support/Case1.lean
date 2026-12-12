-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case1 : Table := ⟨15, [7], [5], [(13,1,5452410772)]⟩


set_option maxRecDepth 5000 in
theorem b1_0 : block case1.cost 0 11 = 527642049268 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_1 : block case1.cost 2048 11 = 34475894637 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_2 : block case1.cost 4096 11 = 18113140163 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_3 : block case1.cost 6144 11 = 11492287233 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_4 : block case1.cost 8192 11 = 8305390094 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_5 : block case1.cost 10240 11 = 5437989879 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_6 : block case1.cost 12288 11 = 4434983065 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_7 : block case1.cost 14336 11 = 3511485489 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_8 : block case1.cost 16384 11 = 2713220734 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_9 : block case1.cost 18432 11 = 1897035202 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_10 : block case1.cost 20480 11 = 1504634601 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_11 : block case1.cost 22528 11 = 1111595713 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_12 : block case1.cost 24576 11 = 779918201 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_13 : block case1.cost 26624 11 = 515824859 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_14 : block case1.cost 28672 11 = 298771413 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b1_15 : block case1.cost 30720 11 = 90513834 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total1 : block case1.cost 0 15 = 622324734385 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b1_0 b1_1) (joinBlocks b1_2 b1_3)) (joinBlocks (joinBlocks b1_4 b1_5) (joinBlocks b1_6 b1_7))) (joinBlocks (joinBlocks (joinBlocks b1_8 b1_9) (joinBlocks b1_10 b1_11)) (joinBlocks (joinBlocks b1_12 b1_13) (joinBlocks b1_14 b1_15))))

theorem cert1 : case1.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case1) (a := 50) (K := 1999) (d := 15) (v := 622324734385)
    rfl total1 (by decide +kernel)

end NoThreeCount
