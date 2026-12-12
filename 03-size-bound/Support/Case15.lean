-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case15 : Table := ⟨15, [19], [5], [(7,1,10132866432),(13,1,2924740028),(11,2,4095201877)]⟩


set_option maxRecDepth 5000 in
theorem b15_0 : block case15.cost 0 11 = 520302269704 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_1 : block case15.cost 2048 11 = 25925317355 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_2 : block case15.cost 4096 11 = 13770751420 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_3 : block case15.cost 6144 11 = 8611110976 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_4 : block case15.cost 8192 11 = 6278603853 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_5 : block case15.cost 10240 11 = 4032987790 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_6 : block case15.cost 12288 11 = 3401656527 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_7 : block case15.cost 14336 11 = 2670997844 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_8 : block case15.cost 16384 11 = 2060461138 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_9 : block case15.cost 18432 11 = 1324002933 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_10 : block case15.cost 20480 11 = 1103953679 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_11 : block case15.cost 22528 11 = 835000495 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_12 : block case15.cost 24576 11 = 564701079 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_13 : block case15.cost 26624 11 = 379896213 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_14 : block case15.cost 28672 11 = 234534006 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b15_15 : block case15.cost 30720 11 = 68782769 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total15 : block case15.cost 0 15 = 591565027781 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b15_0 b15_1) (joinBlocks b15_2 b15_3)) (joinBlocks (joinBlocks b15_4 b15_5) (joinBlocks b15_6 b15_7))) (joinBlocks (joinBlocks (joinBlocks b15_8 b15_9) (joinBlocks b15_10 b15_11)) (joinBlocks (joinBlocks b15_12 b15_13) (joinBlocks b15_14 b15_15))))

theorem cert15 : case15.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case15) (a := 50) (K := 1999) (d := 15) (v := 591565027781)
    rfl total15 (by decide +kernel)

end NoThreeCount
