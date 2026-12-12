-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case7 : Table := ⟨15, [43], [5,11,17], [(7,1,10132866432),(13,1,2924740028),(19,1,6531758592),(31,1,1581403662),(37,1,1320145179)]⟩


set_option maxRecDepth 5000 in
theorem b7_0 : block case7.cost 0 11 = 529456732291 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_1 : block case7.cost 2048 11 = 25088073844 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_2 : block case7.cost 4096 11 = 13347062835 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_3 : block case7.cost 6144 11 = 8021950419 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_4 : block case7.cost 8192 11 = 6261708766 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_5 : block case7.cost 10240 11 = 3916254215 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_6 : block case7.cost 12288 11 = 3286768626 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_7 : block case7.cost 14336 11 = 2679302482 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_8 : block case7.cost 16384 11 = 2057316539 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_9 : block case7.cost 18432 11 = 1375853821 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_10 : block case7.cost 20480 11 = 1072604875 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_11 : block case7.cost 22528 11 = 862132098 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_12 : block case7.cost 24576 11 = 564350598 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_13 : block case7.cost 26624 11 = 363700042 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_14 : block case7.cost 28672 11 = 242253102 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b7_15 : block case7.cost 30720 11 = 64223416 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total7 : block case7.cost 0 15 = 598660287969 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b7_0 b7_1) (joinBlocks b7_2 b7_3)) (joinBlocks (joinBlocks b7_4 b7_5) (joinBlocks b7_6 b7_7))) (joinBlocks (joinBlocks (joinBlocks b7_8 b7_9) (joinBlocks b7_10 b7_11)) (joinBlocks (joinBlocks b7_12 b7_13) (joinBlocks b7_14 b7_15))))

theorem cert7 : case7.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case7) (a := 50) (K := 1999) (d := 15) (v := 598660287969)
    rfl total7 (by decide +kernel)

end NoThreeCount
