-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case14 : Table := ⟨16, [], [5,11], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(17,2,2655827670),(31,1,1596662451),(37,1,1335403968)]⟩


set_option maxRecDepth 5000 in
theorem b14_0 : block case14.cost 0 11 = 544633828657 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_1 : block case14.cost 2048 11 = 24528636426 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_2 : block case14.cost 4096 11 = 14055876706 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_3 : block case14.cost 6144 11 = 8641628518 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_4 : block case14.cost 8192 11 = 7093559801 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_5 : block case14.cost 10240 11 = 4627009530 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_6 : block case14.cost 12288 11 = 4197335160 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_7 : block case14.cost 14336 11 = 3540559678 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_8 : block case14.cost 16384 11 = 2983074825 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_9 : block case14.cost 18432 11 = 2311614024 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_10 : block case14.cost 20480 11 = 1941108981 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_11 : block case14.cost 22528 11 = 1878823096 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_12 : block case14.cost 24576 11 = 1475524944 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_13 : block case14.cost 26624 11 = 1315673137 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_14 : block case14.cost 28672 11 = 1343388981 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_15 : block case14.cost 30720 11 = 1006762893 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_16 : block case14.cost 32768 11 = 920478962 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_17 : block case14.cost 34816 11 = 720332407 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_18 : block case14.cost 36864 11 = 750791089 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_19 : block case14.cost 38912 11 = 558604950 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_20 : block case14.cost 40960 11 = 498128049 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_21 : block case14.cost 43008 11 = 410609347 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_22 : block case14.cost 45056 11 = 353263676 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_23 : block case14.cost 47104 11 = 325756693 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_24 : block case14.cost 49152 11 = 271605335 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_25 : block case14.cost 51200 11 = 256278771 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_26 : block case14.cost 53248 11 = 182768883 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_27 : block case14.cost 55296 11 = 161657339 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_28 : block case14.cost 57344 11 = 117676317 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_29 : block case14.cost 59392 11 = 70305147 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_30 : block case14.cost 61440 11 = 42262644 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b14_31 : block case14.cost 63488 11 = 15429473 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total14 : block case14.cost 0 16 = 631230354439 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b14_0 b14_1) (joinBlocks b14_2 b14_3)) (joinBlocks (joinBlocks b14_4 b14_5) (joinBlocks b14_6 b14_7))) (joinBlocks (joinBlocks (joinBlocks b14_8 b14_9) (joinBlocks b14_10 b14_11)) (joinBlocks (joinBlocks b14_12 b14_13) (joinBlocks b14_14 b14_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b14_16 b14_17) (joinBlocks b14_18 b14_19)) (joinBlocks (joinBlocks b14_20 b14_21) (joinBlocks b14_22 b14_23))) (joinBlocks (joinBlocks (joinBlocks b14_24 b14_25) (joinBlocks b14_26 b14_27)) (joinBlocks (joinBlocks b14_28 b14_29) (joinBlocks b14_30 b14_31)))))

theorem cert14 : case14.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case14) (a := 50) (K := 1999) (d := 16) (v := 631230354439)
    rfl total14 (by decide +kernel)

end NoThreeCount
