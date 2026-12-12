-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case12 : Table := ⟨15, [31], [5,11], [(7,1,10132866432),(13,1,2924740028),(19,1,6531758592),(17,2,2640568881)]⟩


set_option maxRecDepth 5000 in
theorem b12_0 : block case12.cost 0 11 = 520373497555 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_1 : block case12.cost 2048 11 = 24614813265 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_2 : block case12.cost 4096 11 = 13728628843 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_3 : block case12.cost 6144 11 = 8371646127 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_4 : block case12.cost 8192 11 = 6264306680 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_5 : block case12.cost 10240 11 = 3960099262 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_6 : block case12.cost 12288 11 = 3354986904 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_7 : block case12.cost 14336 11 = 2493564981 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_8 : block case12.cost 16384 11 = 2006917537 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_9 : block case12.cost 18432 11 = 1418140314 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_10 : block case12.cost 20480 11 = 1045874857 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_11 : block case12.cost 22528 11 = 863882956 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_12 : block case12.cost 24576 11 = 556739790 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_13 : block case12.cost 26624 11 = 371511427 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_14 : block case12.cost 28672 11 = 237073769 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b12_15 : block case12.cost 30720 11 = 65860560 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total12 : block case12.cost 0 15 = 589727544827 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b12_0 b12_1) (joinBlocks b12_2 b12_3)) (joinBlocks (joinBlocks b12_4 b12_5) (joinBlocks b12_6 b12_7))) (joinBlocks (joinBlocks (joinBlocks b12_8 b12_9) (joinBlocks b12_10 b12_11)) (joinBlocks (joinBlocks b12_12 b12_13) (joinBlocks b12_14 b12_15))))

theorem cert12 : case12.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case12) (a := 50) (K := 1999) (d := 15) (v := 589727544827)
    rfl total12 (by decide +kernel)

end NoThreeCount
