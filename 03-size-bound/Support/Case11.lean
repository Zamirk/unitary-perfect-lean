-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case11 : Table := ⟨16, [], [5,11,17], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198),(23,2,1071252710)]⟩


set_option maxRecDepth 5000 in
theorem b11_0 : block case11.cost 0 11 = 549364796604 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_1 : block case11.cost 2048 11 = 24644730982 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_2 : block case11.cost 4096 11 = 13280880822 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_3 : block case11.cost 6144 11 = 8317825783 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_4 : block case11.cost 8192 11 = 6969358389 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_5 : block case11.cost 10240 11 = 4516585492 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_6 : block case11.cost 12288 11 = 3961836198 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_7 : block case11.cost 14336 11 = 3706010535 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_8 : block case11.cost 16384 11 = 3021634130 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_9 : block case11.cost 18432 11 = 2196871161 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_10 : block case11.cost 20480 11 = 1877968518 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_11 : block case11.cost 22528 11 = 1799698667 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_12 : block case11.cost 24576 11 = 1500551000 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_13 : block case11.cost 26624 11 = 1312155816 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_14 : block case11.cost 28672 11 = 1270436525 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_15 : block case11.cost 30720 11 = 1038104207 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_16 : block case11.cost 32768 11 = 921920374 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_17 : block case11.cost 34816 11 = 796970953 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_18 : block case11.cost 36864 11 = 728348251 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_19 : block case11.cost 38912 11 = 559733296 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_20 : block case11.cost 40960 11 = 514478895 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_21 : block case11.cost 43008 11 = 403377635 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_22 : block case11.cost 45056 11 = 366234355 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_23 : block case11.cost 47104 11 = 309048167 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_24 : block case11.cost 49152 11 = 272953636 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_25 : block case11.cost 51200 11 = 260264806 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_26 : block case11.cost 53248 11 = 176575736 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_27 : block case11.cost 55296 11 = 161309361 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_28 : block case11.cost 57344 11 = 118194309 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_29 : block case11.cost 59392 11 = 67701901 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_30 : block case11.cost 61440 11 = 45245620 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b11_31 : block case11.cost 63488 11 = 14861886 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total11 : block case11.cost 0 16 = 634496664010 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b11_0 b11_1) (joinBlocks b11_2 b11_3)) (joinBlocks (joinBlocks b11_4 b11_5) (joinBlocks b11_6 b11_7))) (joinBlocks (joinBlocks (joinBlocks b11_8 b11_9) (joinBlocks b11_10 b11_11)) (joinBlocks (joinBlocks b11_12 b11_13) (joinBlocks b11_14 b11_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b11_16 b11_17) (joinBlocks b11_18 b11_19)) (joinBlocks (joinBlocks b11_20 b11_21) (joinBlocks b11_22 b11_23))) (joinBlocks (joinBlocks (joinBlocks b11_24 b11_25) (joinBlocks b11_26 b11_27)) (joinBlocks (joinBlocks b11_28 b11_29) (joinBlocks b11_30 b11_31)))))

theorem cert11 : case11.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case11) (a := 50) (K := 1999) (d := 16) (v := 634496664010)
    rfl total11 (by decide +kernel)

end NoThreeCount
