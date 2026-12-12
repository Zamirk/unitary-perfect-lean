-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case23 : Table := ⟨15, [19], [], [(5,2,4959914612),(7,1,10132866432),(13,1,2924740028),(11,2,4068319318)]⟩


set_option maxRecDepth 5000 in
theorem b23_0 : block case23.cost 0 11 = 515022086233 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_1 : block case23.cost 2048 11 = 20671139180 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_2 : block case23.cost 4096 11 = 10528658295 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_3 : block case23.cost 6144 11 = 6548431817 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_4 : block case23.cost 8192 11 = 4406911583 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_5 : block case23.cost 10240 11 = 3266719185 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_6 : block case23.cost 12288 11 = 2443577489 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_7 : block case23.cost 14336 11 = 2013396790 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_8 : block case23.cost 16384 11 = 1559612883 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_9 : block case23.cost 18432 11 = 971943223 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_10 : block case23.cost 20480 11 = 801366877 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_11 : block case23.cost 22528 11 = 635248043 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_12 : block case23.cost 24576 11 = 448432934 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_13 : block case23.cost 26624 11 = 299944870 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_14 : block case23.cost 28672 11 = 176581469 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b23_15 : block case23.cost 30720 11 = 51204204 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total23 : block case23.cost 0 15 = 569845255075 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b23_0 b23_1) (joinBlocks b23_2 b23_3)) (joinBlocks (joinBlocks b23_4 b23_5) (joinBlocks b23_6 b23_7))) (joinBlocks (joinBlocks (joinBlocks b23_8 b23_9) (joinBlocks b23_10 b23_11)) (joinBlocks (joinBlocks b23_12 b23_13) (joinBlocks b23_14 b23_15))))

theorem cert23 : case23.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case23) (a := 50) (K := 1999) (d := 15) (v := 569845255075)
    rfl total23 (by decide +kernel)

end NoThreeCount
