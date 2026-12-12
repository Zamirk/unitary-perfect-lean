-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case21 : Table := ⟨15, [19], [11], [(5,2,4959914612),(7,1,10132866432),(13,1,2924740028)]⟩


set_option maxRecDepth 5000 in
theorem b21_0 : block case21.cost 0 11 = 524958593043 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_1 : block case21.cost 2048 11 = 22550618190 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_2 : block case21.cost 4096 11 = 11730831380 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_3 : block case21.cost 6144 11 = 7002862149 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_4 : block case21.cost 8192 11 = 4861887889 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_5 : block case21.cost 10240 11 = 3668008967 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_6 : block case21.cost 12288 11 = 2629497411 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_7 : block case21.cost 14336 11 = 2159931714 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_8 : block case21.cost 16384 11 = 1750893640 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_9 : block case21.cost 18432 11 = 1142850290 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_10 : block case21.cost 20480 11 = 864463230 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_11 : block case21.cost 22528 11 = 706744688 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_12 : block case21.cost 24576 11 = 482540916 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_13 : block case21.cost 26624 11 = 332387977 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_14 : block case21.cost 28672 11 = 200820504 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b21_15 : block case21.cost 30720 11 = 59034026 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total21 : block case21.cost 0 15 = 585101966014 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b21_0 b21_1) (joinBlocks b21_2 b21_3)) (joinBlocks (joinBlocks b21_4 b21_5) (joinBlocks b21_6 b21_7))) (joinBlocks (joinBlocks (joinBlocks b21_8 b21_9) (joinBlocks b21_10 b21_11)) (joinBlocks (joinBlocks b21_12 b21_13) (joinBlocks b21_14 b21_15))))

theorem cert21 : case21.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case21) (a := 50) (K := 1999) (d := 15) (v := 585101966014)
    rfl total21 (by decide +kernel)

end NoThreeCount
