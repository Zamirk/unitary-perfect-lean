-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case16 : Table := ⟨15, [31], [5,17], [(7,1,10132866432),(13,1,2924740028),(11,2,4095201877),(19,1,6531758592)]⟩


set_option maxRecDepth 5000 in
theorem b16_0 : block case16.cost 0 11 = 516320246947 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_1 : block case16.cost 2048 11 = 24137768365 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_2 : block case16.cost 4096 11 = 12831540814 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_3 : block case16.cost 6144 11 = 7873735920 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_4 : block case16.cost 8192 11 = 6049688368 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_5 : block case16.cost 10240 11 = 3807348256 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_6 : block case16.cost 12288 11 = 3220223311 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_7 : block case16.cost 14336 11 = 2500762469 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_8 : block case16.cost 16384 11 = 1949530428 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_9 : block case16.cost 18432 11 = 1265700044 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_10 : block case16.cost 20480 11 = 1074939548 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_11 : block case16.cost 22528 11 = 790194943 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_12 : block case16.cost 24576 11 = 530448606 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_13 : block case16.cost 26624 11 = 341659209 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_14 : block case16.cost 28672 11 = 224672152 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b16_15 : block case16.cost 30720 11 = 62731880 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total16 : block case16.cost 0 15 = 582981191260 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b16_0 b16_1) (joinBlocks b16_2 b16_3)) (joinBlocks (joinBlocks b16_4 b16_5) (joinBlocks b16_6 b16_7))) (joinBlocks (joinBlocks (joinBlocks b16_8 b16_9) (joinBlocks b16_10 b16_11)) (joinBlocks (joinBlocks b16_12 b16_13) (joinBlocks b16_14 b16_15))))

theorem cert16 : case16.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case16) (a := 50) (K := 1999) (d := 15) (v := 582981191260)
    rfl total16 (by decide +kernel)

end NoThreeCount
