-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case10 : Table := ⟨16, [], [5,11,17,23], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198),(29,2,376533069)]⟩


set_option maxRecDepth 5000 in
theorem b10_0 : block case10.cost 0 11 = 550980490008 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_1 : block case10.cost 2048 11 = 25077572646 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_2 : block case10.cost 4096 11 = 13471872387 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_3 : block case10.cost 6144 11 = 8444327410 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_4 : block case10.cost 8192 11 = 6986835478 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_5 : block case10.cost 10240 11 = 4653516266 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_6 : block case10.cost 12288 11 = 4151753777 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_7 : block case10.cost 14336 11 = 3601346308 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_8 : block case10.cost 16384 11 = 3149010150 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_9 : block case10.cost 18432 11 = 2309132590 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_10 : block case10.cost 20480 11 = 1968618442 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_11 : block case10.cost 22528 11 = 1851219166 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_12 : block case10.cost 24576 11 = 1476669605 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_13 : block case10.cost 26624 11 = 1292100623 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_14 : block case10.cost 28672 11 = 1288819615 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_15 : block case10.cost 30720 11 = 1040023651 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_16 : block case10.cost 32768 11 = 949816442 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_17 : block case10.cost 34816 11 = 796003104 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_18 : block case10.cost 36864 11 = 727626113 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_19 : block case10.cost 38912 11 = 567347788 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_20 : block case10.cost 40960 11 = 514591280 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_21 : block case10.cost 43008 11 = 380676684 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_22 : block case10.cost 45056 11 = 353667286 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_23 : block case10.cost 47104 11 = 320619045 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_24 : block case10.cost 49152 11 = 277280097 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_25 : block case10.cost 51200 11 = 252805634 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_26 : block case10.cost 53248 11 = 179294951 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_27 : block case10.cost 55296 11 = 168603317 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_28 : block case10.cost 57344 11 = 116090511 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_29 : block case10.cost 59392 11 = 68832647 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_30 : block case10.cost 61440 11 = 44113250 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b10_31 : block case10.cost 63488 11 = 15461500 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total10 : block case10.cost 0 16 = 637476137771 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b10_0 b10_1) (joinBlocks b10_2 b10_3)) (joinBlocks (joinBlocks b10_4 b10_5) (joinBlocks b10_6 b10_7))) (joinBlocks (joinBlocks (joinBlocks b10_8 b10_9) (joinBlocks b10_10 b10_11)) (joinBlocks (joinBlocks b10_12 b10_13) (joinBlocks b10_14 b10_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b10_16 b10_17) (joinBlocks b10_18 b10_19)) (joinBlocks (joinBlocks b10_20 b10_21) (joinBlocks b10_22 b10_23))) (joinBlocks (joinBlocks (joinBlocks b10_24 b10_25) (joinBlocks b10_26 b10_27)) (joinBlocks (joinBlocks b10_28 b10_29) (joinBlocks b10_30 b10_31)))))

theorem cert10 : case10.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case10) (a := 50) (K := 1999) (d := 16) (v := 637476137771)
    rfl total10 (by decide +kernel)

end NoThreeCount
