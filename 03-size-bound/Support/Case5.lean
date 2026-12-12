-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case5 : Table := ⟨15, [31], [5,11,17], [(7,1,10132866432),(13,1,2924740028),(19,1,6531758592)]⟩


set_option maxRecDepth 5000 in
theorem b5_0 : block case5.cost 0 11 = 529115199006 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_1 : block case5.cost 2048 11 = 26318659858 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_2 : block case5.cost 4096 11 = 14194741725 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_3 : block case5.cost 6144 11 = 8789565680 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_4 : block case5.cost 8192 11 = 6664937788 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_5 : block case5.cost 10240 11 = 4266378793 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_6 : block case5.cost 12288 11 = 3497276811 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_7 : block case5.cost 14336 11 = 2715681804 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_8 : block case5.cost 16384 11 = 2164533270 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_9 : block case5.cost 18432 11 = 1458942607 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_10 : block case5.cost 20480 11 = 1123415669 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_11 : block case5.cost 22528 11 = 900048399 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_12 : block case5.cost 24576 11 = 591610362 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_13 : block case5.cost 26624 11 = 380842039 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_14 : block case5.cost 28672 11 = 253872876 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b5_15 : block case5.cost 30720 11 = 69366001 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total5 : block case5.cost 0 15 = 602505072688 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b5_0 b5_1) (joinBlocks b5_2 b5_3)) (joinBlocks (joinBlocks b5_4 b5_5) (joinBlocks b5_6 b5_7))) (joinBlocks (joinBlocks (joinBlocks b5_8 b5_9) (joinBlocks b5_10 b5_11)) (joinBlocks (joinBlocks b5_12 b5_13) (joinBlocks b5_14 b5_15))))

theorem cert5 : case5.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case5) (a := 50) (K := 1999) (d := 15) (v := 602505072688)
    rfl total5 (by decide +kernel)

end NoThreeCount
