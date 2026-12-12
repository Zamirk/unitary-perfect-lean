-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case24 : Table := ⟨15, [], [], [(5,2,6387665049),(7,1,10132866432),(13,1,2924740028),(11,2,2640568881),(19,1,6531758592)]⟩


set_option maxRecDepth 5000 in
theorem b24_0 : block case24.cost 0 11 = 542926684366 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_1 : block case24.cost 2048 11 = 19162634143 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_2 : block case24.cost 4096 11 = 9723393641 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_3 : block case24.cost 6144 11 = 6016882083 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_4 : block case24.cost 8192 11 = 4328239488 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_5 : block case24.cost 10240 11 = 3095449014 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_6 : block case24.cost 12288 11 = 2309023829 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_7 : block case24.cost 14336 11 = 1909112211 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_8 : block case24.cost 16384 11 = 1473565105 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_9 : block case24.cost 18432 11 = 913640334 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_10 : block case24.cost 20480 11 = 787206447 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_11 : block case24.cost 22528 11 = 590442491 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_12 : block case24.cost 24576 11 = 431738136 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_13 : block case24.cost 26624 11 = 272043989 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_14 : block case24.cost 28672 11 = 170827626 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b24_15 : block case24.cost 30720 11 = 48167553 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total24 : block case24.cost 0 15 = 594159050456 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b24_0 b24_1) (joinBlocks b24_2 b24_3)) (joinBlocks (joinBlocks b24_4 b24_5) (joinBlocks b24_6 b24_7))) (joinBlocks (joinBlocks (joinBlocks b24_8 b24_9) (joinBlocks b24_10 b24_11)) (joinBlocks (joinBlocks b24_12 b24_13) (joinBlocks b24_14 b24_15))))

theorem cert24 : case24.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case24) (a := 50) (K := 1999) (d := 15) (v := 594159050456)
    rfl total24 (by decide +kernel)

end NoThreeCount
