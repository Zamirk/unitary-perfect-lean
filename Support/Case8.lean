-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case8 : Table := ⟨16, [], [5,11,17,23,29,53], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198)]⟩


set_option maxRecDepth 5000 in
theorem b8_0 : block case8.cost 0 11 = 549814081805 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_1 : block case8.cost 2048 11 = 26068905555 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_2 : block case8.cost 4096 11 = 14020002882 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_3 : block case8.cost 6144 11 = 8723110268 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_4 : block case8.cost 8192 11 = 7366137888 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_5 : block case8.cost 10240 11 = 4803575121 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_6 : block case8.cost 12288 11 = 4327987787 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_7 : block case8.cost 14336 11 = 3756229445 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_8 : block case8.cost 16384 11 = 3232243292 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_9 : block case8.cost 18432 11 = 2345339610 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_10 : block case8.cost 20480 11 = 2000595472 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_11 : block case8.cost 22528 11 = 1878636374 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_12 : block case8.cost 24576 11 = 1546868457 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_13 : block case8.cost 26624 11 = 1355521327 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_14 : block case8.cost 28672 11 = 1344296327 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_15 : block case8.cost 30720 11 = 1055388629 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_16 : block case8.cost 32768 11 = 978806118 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_17 : block case8.cost 34816 11 = 821525221 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_18 : block case8.cost 36864 11 = 750414697 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_19 : block case8.cost 38912 11 = 597321837 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_20 : block case8.cost 40960 11 = 531846523 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_21 : block case8.cost 43008 11 = 410646252 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_22 : block case8.cost 45056 11 = 372627908 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_23 : block case8.cost 47104 11 = 337471173 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_24 : block case8.cost 49152 11 = 291028025 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_25 : block case8.cost 51200 11 = 260264806 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_26 : block case8.cost 53248 11 = 192145558 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_27 : block case8.cost 55296 11 = 168603317 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_28 : block case8.cost 57344 11 = 121885189 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_29 : block case8.cost 59392 11 = 72749585 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_30 : block case8.cost 61440 11 = 45245620 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b8_31 : block case8.cost 63488 11 = 15876599 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total8 : block case8.cost 0 16 = 639607378667 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b8_0 b8_1) (joinBlocks b8_2 b8_3)) (joinBlocks (joinBlocks b8_4 b8_5) (joinBlocks b8_6 b8_7))) (joinBlocks (joinBlocks (joinBlocks b8_8 b8_9) (joinBlocks b8_10 b8_11)) (joinBlocks (joinBlocks b8_12 b8_13) (joinBlocks b8_14 b8_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b8_16 b8_17) (joinBlocks b8_18 b8_19)) (joinBlocks (joinBlocks b8_20 b8_21) (joinBlocks b8_22 b8_23))) (joinBlocks (joinBlocks (joinBlocks b8_24 b8_25) (joinBlocks b8_26 b8_27)) (joinBlocks (joinBlocks b8_28 b8_29) (joinBlocks b8_30 b8_31)))))

theorem cert8 : case8.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case8) (a := 50) (K := 1999) (d := 16) (v := 639607378667)
    rfl total8 (by decide +kernel)

end NoThreeCount
