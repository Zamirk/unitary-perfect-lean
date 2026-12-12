-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case20 : Table := ⟨15, [13], [], [(5,2,9028233930),(7,1,5452410772)]⟩


set_option maxRecDepth 5000 in
theorem b20_0 : block case20.cost 0 11 = 521382835599 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_1 : block case20.cost 2048 11 = 26166334934 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_2 : block case20.cost 4096 11 = 12525474819 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_3 : block case20.cost 6144 11 = 7590829602 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_4 : block case20.cost 8192 11 = 5343778145 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_5 : block case20.cost 10240 11 = 4158059177 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_6 : block case20.cost 12288 11 = 2891871599 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_7 : block case20.cost 14336 11 = 2336865491 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_8 : block case20.cost 16384 11 = 1854233054 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_9 : block case20.cost 18432 11 = 1288585943 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_10 : block case20.cost 20480 11 = 945459083 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_11 : block case20.cost 22528 11 = 751430198 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_12 : block case20.cost 24576 11 = 500938877 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_13 : block case20.cost 26624 11 = 356137423 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_14 : block case20.cost 28672 11 = 213373056 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b20_15 : block case20.cost 30720 11 = 62283029 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total20 : block case20.cost 0 15 = 588368490029 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b20_0 b20_1) (joinBlocks b20_2 b20_3)) (joinBlocks (joinBlocks b20_4 b20_5) (joinBlocks b20_6 b20_7))) (joinBlocks (joinBlocks (joinBlocks b20_8 b20_9) (joinBlocks b20_10 b20_11)) (joinBlocks (joinBlocks b20_12 b20_13) (joinBlocks b20_14 b20_15))))

theorem cert20 : case20.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case20) (a := 50) (K := 1999) (d := 15) (v := 588368490029)
    rfl total20 (by decide +kernel)

end NoThreeCount
