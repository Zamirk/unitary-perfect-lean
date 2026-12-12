-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case17 : Table := ⟨16, [], [5,17], [(7,1,10148125221),(13,1,2939998817),(11,2,4110460666),(19,1,6547017381),(31,1,1596662451)]⟩


set_option maxRecDepth 5000 in
theorem b17_0 : block case17.cost 0 11 = 543819718389 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_1 : block case17.cost 2048 11 = 24335304619 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_2 : block case17.cost 4096 11 = 13624700670 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_3 : block case17.cost 6144 11 = 8322665565 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_4 : block case17.cost 8192 11 = 6920233534 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_5 : block case17.cost 10240 11 = 4720658185 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_6 : block case17.cost 12288 11 = 4132210439 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_7 : block case17.cost 14336 11 = 3599395277 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_8 : block case17.cost 16384 11 = 2980402260 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_9 : block case17.cost 18432 11 = 2159716841 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_10 : block case17.cost 20480 11 = 2030779048 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_11 : block case17.cost 22528 11 = 1742340792 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_12 : block case17.cost 24576 11 = 1427254428 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_13 : block case17.cost 26624 11 = 1250711450 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_14 : block case17.cost 28672 11 = 1308046171 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_15 : block case17.cost 30720 11 = 974697277 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_16 : block case17.cost 32768 11 = 891691145 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_17 : block case17.cost 34816 11 = 719628051 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_18 : block case17.cost 36864 11 = 717428465 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_19 : block case17.cost 38912 11 = 597165263 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_20 : block case17.cost 40960 11 = 514022860 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_21 : block case17.cost 43008 11 = 372145392 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_22 : block case17.cost 45056 11 = 367103381 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_23 : block case17.cost 47104 11 = 315327526 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_24 : block case17.cost 49152 11 = 272378957 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_25 : block case17.cost 51200 11 = 241218681 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_26 : block case17.cost 53248 11 = 176675954 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_27 : block case17.cost 55296 11 = 158905421 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_28 : block case17.cost 57344 11 = 110004764 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_29 : block case17.cost 59392 11 = 67105031 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_30 : block case17.cost 61440 11 = 43062918 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b17_31 : block case17.cost 63488 11 = 14413053 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total17 : block case17.cost 0 16 = 628927111807 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b17_0 b17_1) (joinBlocks b17_2 b17_3)) (joinBlocks (joinBlocks b17_4 b17_5) (joinBlocks b17_6 b17_7))) (joinBlocks (joinBlocks (joinBlocks b17_8 b17_9) (joinBlocks b17_10 b17_11)) (joinBlocks (joinBlocks b17_12 b17_13) (joinBlocks b17_14 b17_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b17_16 b17_17) (joinBlocks b17_18 b17_19)) (joinBlocks (joinBlocks b17_20 b17_21) (joinBlocks b17_22 b17_23))) (joinBlocks (joinBlocks (joinBlocks b17_24 b17_25) (joinBlocks b17_26 b17_27)) (joinBlocks (joinBlocks b17_28 b17_29) (joinBlocks b17_30 b17_31)))))

theorem cert17 : case17.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case17) (a := 50) (K := 1999) (d := 16) (v := 628927111807)
    rfl total17 (by decide +kernel)

end NoThreeCount
