-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case3 : Table := ⟨15, [13], [5], [(7,1,7092643019),(11,2,4095201877)]⟩


set_option maxRecDepth 5000 in
theorem b3_0 : block case3.cost 0 11 = 523294572529 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_1 : block case3.cost 2048 11 = 29369268501 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_2 : block case3.cost 4096 11 = 14600096984 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_3 : block case3.cost 6144 11 = 9270983054 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_4 : block case3.cost 8192 11 = 6747732647 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_5 : block case3.cost 10240 11 = 4642427746 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_6 : block case3.cost 12288 11 = 3571210636 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_7 : block case3.cost 14336 11 = 2911483716 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_8 : block case3.cost 16384 11 = 2218888054 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_9 : block case3.cost 18432 11 = 1510204443 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_10 : block case3.cost 20480 11 = 1184603812 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_11 : block case3.cost 22528 11 = 913601657 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_12 : block case3.cost 24576 11 = 599936042 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_13 : block case3.cost 26624 11 = 403645659 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_14 : block case3.cost 28672 11 = 251375348 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b3_15 : block case3.cost 30720 11 = 73699194 := by
  rw [block_pool,pool15]
  decide +kernel

theorem total3 : block case3.cost 0 15 = 601563730022 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b3_0 b3_1) (joinBlocks b3_2 b3_3)) (joinBlocks (joinBlocks b3_4 b3_5) (joinBlocks b3_6 b3_7))) (joinBlocks (joinBlocks (joinBlocks b3_8 b3_9) (joinBlocks b3_10 b3_11)) (joinBlocks (joinBlocks b3_12 b3_13) (joinBlocks b3_14 b3_15))))

theorem cert3 : case3.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case3) (a := 50) (K := 1999) (d := 15) (v := 601563730022)
    rfl total3 (by decide +kernel)

end NoThreeCount
