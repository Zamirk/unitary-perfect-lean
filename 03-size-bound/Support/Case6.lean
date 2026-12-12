-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case6 : Table := ⟨15, [37], [5,11,17], [(7,1,10132866432),(13,1,2924740028),(19,1,2598436401),(31,1,1581403662)]⟩


set_option maxRecDepth 5000 in
theorem b6_0 : block case6.cost 0 11 = 539633594666 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_1 : block case6.cost 2048 11 = 25371786937 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_2 : block case6.cost 4096 11 = 13843492406 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_3 : block case6.cost 6144 11 = 8231415251 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_4 : block case6.cost 8192 11 = 6421591357 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_5 : block case6.cost 10240 11 = 4147395087 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_6 : block case6.cost 12288 11 = 3371666287 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_7 : block case6.cost 14336 11 = 2715681804 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_8 : block case6.cost 16384 11 = 2112031083 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_9 : block case6.cost 18432 11 = 1417389374 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_10 : block case6.cost 20480 11 = 1087433884 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_11 : block case6.cost 22528 11 = 875631752 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_12 : block case6.cost 24576 11 = 572888844 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_13 : block case6.cost 26624 11 = 369122176 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_14 : block case6.cost 28672 11 = 253872876 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b6_15 : block case6.cost 30720 11 = 65804058 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total6 : block case6.cost 0 15 = 610490797842 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b6_0 b6_1) (joinBlocks b6_2 b6_3)) (joinBlocks (joinBlocks b6_4 b6_5) (joinBlocks b6_6 b6_7))) (joinBlocks (joinBlocks (joinBlocks b6_8 b6_9) (joinBlocks b6_10 b6_11)) (joinBlocks (joinBlocks b6_12 b6_13) (joinBlocks b6_14 b6_15))))

theorem cert6 : case6.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case6) (a := 50) (K := 1999) (d := 15) (v := 610490797842)
    rfl total6 (by decide +kernel)

end NoThreeCount
