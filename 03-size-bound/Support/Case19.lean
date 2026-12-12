-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case19 : Table := ⟨15, [7], [], [(5,2,9028233930)]⟩


set_option maxRecDepth 5000 in
theorem b19_0 : block case19.cost 0 11 = 509384911119 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_1 : block case19.cost 2048 11 = 30523461802 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_2 : block case19.cost 4096 11 = 14540213470 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_3 : block case19.cost 6144 11 = 9230913062 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_4 : block case19.cost 8192 11 = 6580865098 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_5 : block case19.cost 10240 11 = 4808236019 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_6 : block case19.cost 12288 11 = 3561547280 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_7 : block case19.cost 14336 11 = 2821576975 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_8 : block case19.cost 16384 11 = 2184135716 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_9 : block case19.cost 18432 11 = 1627688689 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_10 : block case19.cost 20480 11 = 1182536792 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_11 : block case19.cost 22528 11 = 897387360 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_12 : block case19.cost 24576 11 = 610198059 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_13 : block case19.cost 26624 11 = 458442178 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_14 : block case19.cost 28672 11 = 241431746 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b19_15 : block case19.cost 30720 11 = 75106253 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total19 : block case19.cost 0 15 = 588728651618 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b19_0 b19_1) (joinBlocks b19_2 b19_3)) (joinBlocks (joinBlocks b19_4 b19_5) (joinBlocks b19_6 b19_7))) (joinBlocks (joinBlocks (joinBlocks b19_8 b19_9) (joinBlocks b19_10 b19_11)) (joinBlocks (joinBlocks b19_12 b19_13) (joinBlocks b19_14 b19_15))))

theorem cert19 : case19.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case19) (a := 50) (K := 1999) (d := 15) (v := 588728651618)
    rfl total19 (by decide +kernel)

end NoThreeCount
