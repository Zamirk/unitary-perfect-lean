-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case13 : Table := ⟨15, [37], [5,11], [(7,1,10132866432),(13,1,2924740028),(19,1,2598436401),(17,2,2640568881),(31,1,1581403662)]⟩


set_option maxRecDepth 5000 in
theorem b13_0 : block case13.cost 0 11 = 530891893215 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_1 : block case13.cost 2048 11 = 23667940344 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_2 : block case13.cost 4096 11 = 13377379524 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_3 : block case13.cost 6144 11 = 7813495698 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_4 : block case13.cost 8192 11 = 6109033217 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_5 : block case13.cost 10240 11 = 3896846695 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_6 : block case13.cost 12288 11 = 3229376380 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_7 : block case13.cost 14336 11 = 2493564981 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_8 : block case13.cost 16384 11 = 1954415350 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_9 : block case13.cost 18432 11 = 1376587081 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_10 : block case13.cost 20480 11 = 1009893072 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_11 : block case13.cost 22528 11 = 839466309 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_12 : block case13.cost 24576 11 = 538018272 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_13 : block case13.cost 26624 11 = 359791564 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_14 : block case13.cost 28672 11 = 237073769 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b13_15 : block case13.cost 30720 11 = 62298617 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total13 : block case13.cost 0 15 = 597857074088 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b13_0 b13_1) (joinBlocks b13_2 b13_3)) (joinBlocks (joinBlocks b13_4 b13_5) (joinBlocks b13_6 b13_7))) (joinBlocks (joinBlocks (joinBlocks b13_8 b13_9) (joinBlocks b13_10 b13_11)) (joinBlocks (joinBlocks b13_12 b13_13) (joinBlocks b13_14 b13_15))))

theorem cert13 : case13.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case13) (a := 50) (K := 1999) (d := 15) (v := 597857074088)
    rfl total13 (by decide +kernel)

end NoThreeCount
