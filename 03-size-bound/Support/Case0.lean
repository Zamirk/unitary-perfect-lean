-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case0 : Table := ⟨14, [7,13], [5], []⟩


set_option maxRecDepth 5000 in
theorem b0_0 : block case0.cost 0 11 = 475795880348 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b0_1 : block case0.cost 2048 11 = 34958949331 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b0_2 : block case0.cost 4096 11 = 15913547153 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b0_3 : block case0.cost 6144 11 = 8973660511 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b0_4 : block case0.cost 8192 11 = 5578307724 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b0_5 : block case0.cost 10240 11 = 2935094220 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b0_6 : block case0.cost 12288 11 = 1552243618 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b0_7 : block case0.cost 14336 11 = 462042261 := by
  rw [block_pool,pool7]
  decide +kernel

theorem total0 : block case0.cost 0 14 = 546169725166 :=
  (joinBlocks (joinBlocks (joinBlocks b0_0 b0_1) (joinBlocks b0_2 b0_3)) (joinBlocks (joinBlocks b0_4 b0_5) (joinBlocks b0_6 b0_7)))

theorem cert0 : case0.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case0) (a := 50) (K := 1999) (d := 14) (v := 546169725166)
    rfl total0 (by decide +kernel)

end NoThreeCount
