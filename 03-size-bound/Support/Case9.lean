-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Pool
namespace NoThreeCount
def case9 : Table := ⟨16, [], [5,11,17,23,29], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198),(53,2,394850288)]⟩


set_option maxRecDepth 5000 in
theorem b9_0 : block case9.cost 0 11 = 549380205555 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_1 : block case9.cost 2048 11 = 25394535368 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_2 : block case9.cost 4096 11 = 13820870692 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_3 : block case9.cost 6144 11 = 8599641542 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_4 : block case9.cost 8192 11 = 7275401317 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_5 : block case9.cost 10240 11 = 4803575121 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_6 : block case9.cost 12288 11 = 4209335015 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_7 : block case9.cost 14336 11 = 3756229445 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_8 : block case9.cost 16384 11 = 3145530670 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_9 : block case9.cost 18432 11 = 2272974826 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_10 : block case9.cost 20480 11 = 1967226478 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_11 : block case9.cost 22528 11 = 1826578697 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_12 : block case9.cost 24576 11 = 1521638752 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_13 : block case9.cost 26624 11 = 1314261357 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_14 : block case9.cost 28672 11 = 1326337351 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_15 : block case9.cost 30720 11 = 1055388629 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_16 : block case9.cost 32768 11 = 964305107 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_17 : block case9.cost 34816 11 = 796695083 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_18 : block case9.cost 36864 11 = 728593673 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_19 : block case9.cost 38912 11 = 587949099 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_20 : block case9.cost 40960 11 = 514409282 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_21 : block case9.cost 43008 11 = 410646252 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_22 : block case9.cost 45056 11 = 360409380 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_23 : block case9.cost 47104 11 = 331858527 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_24 : block case9.cost 49152 11 = 286591839 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_25 : block case9.cost 51200 11 = 256655807 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_26 : block case9.cost 53248 11 = 192145558 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_27 : block case9.cost 55296 11 = 166062298 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_28 : block case9.cost 57344 11 = 121885189 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_29 : block case9.cost 59392 11 = 72749585 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_30 : block case9.cost 61440 11 = 44514738 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
theorem b9_31 : block case9.cost 63488 11 = 15385965 := by
  rw [block_pool,pool31]
  decide +kernel

theorem total9 : block case9.cost 0 16 = 637520588197 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b9_0 b9_1) (joinBlocks b9_2 b9_3)) (joinBlocks (joinBlocks b9_4 b9_5) (joinBlocks b9_6 b9_7))) (joinBlocks (joinBlocks (joinBlocks b9_8 b9_9) (joinBlocks b9_10 b9_11)) (joinBlocks (joinBlocks b9_12 b9_13) (joinBlocks b9_14 b9_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b9_16 b9_17) (joinBlocks b9_18 b9_19)) (joinBlocks (joinBlocks b9_20 b9_21) (joinBlocks b9_22 b9_23))) (joinBlocks (joinBlocks (joinBlocks b9_24 b9_25) (joinBlocks b9_26 b9_27)) (joinBlocks (joinBlocks b9_28 b9_29) (joinBlocks b9_30 b9_31)))))

theorem cert9 : case9.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case9) (a := 50) (K := 1999) (d := 16) (v := 637520588197)
    rfl total9 (by decide +kernel)

end NoThreeCount
