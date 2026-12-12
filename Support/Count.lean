-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Support.Case0
import Support.Case1
import Support.Case2
import Support.Case3
import Support.Case4
import Support.Case5
import Support.Case6
import Support.Case7
import Support.Case8
import Support.Case9
import Support.Case10
import Support.Case11
import Support.Case12
import Support.Case13
import Support.Case14
import Support.Case15
import Support.Case16
import Support.Case17
import Support.Case18
import Support.Case19
import Support.Case20
import Support.Case21
import Support.Case22
import Support.Case23
import Support.Case24
namespace NoThreeCount


theorem fifty {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (mod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1)
    (two : 2 ≤ n.factorization 2) : 50 ≤ n.factorization 2 := by
  have lim := count_le_two h
  let small : Table := ⟨5, [], [], []⟩
  let mid : Table := ⟨8, [], [], []⟩
  have valid (d : ℕ) : Valid n ⟨d,[],[],[]⟩ := by
    constructor <;> simp
  have early := certify h (c := small) (valid 5) h3 mod3 (by decide) two
    (K := 5) (by decide +kernel)
  have four : 4 ≤ n.factorization 2 := by omega
  have midCount := certify h (c := small) (valid 5) h3 mod3 (by decide) four
    (K := 10) (by decide +kernel)
  have ten : 10 ≤ n.factorization 2 := by omega
  have large := certify h (c := mid) (valid 8) h3 mod3 (by decide) ten
    (K := 50) (by decide +kernel)
  omega

theorem many_simple {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    2000 ≤ (simples n).card := by
  obtain ⟨two,mod3,even⟩ := Balance.restrictions h h3
  have big := fifty h h3 mod3 two
  by_cases e5 : n.factorization 5 ≤ 2
  · by_cases e7 : n.factorization 7 = 1
    · by_cases e13 : n.factorization 13 = 1
      · by_cases e11 : n.factorization 11 ≤ 2
        · by_cases e19 : n.factorization 19 = 1
          · apply certify h (c := case24) (K := 1999) _ h3 mod3 (by decide) big cert24
            constructor
            · intro p hp
              simp only [case24,List.mem_nil_iff] at hp
            · intro p hp
              simp only [case24,List.mem_nil_iff] at hp
            · intro r hr
              simp only [case24,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e11⟩
              · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case23) (K := 1999) _ h3 mod3 (by decide) big cert23
            constructor
            · intro p hp
              simp only [case23,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case23,List.mem_nil_iff] at hp
            · intro r hr
              simp only [case23,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e11⟩
        · by_cases e19 : n.factorization 19 = 1
          · apply certify h (c := case22) (K := 1999) _ h3 mod3 (by decide) big cert22
            constructor
            · intro p hp
              simp only [case22,List.mem_nil_iff] at hp
            · intro p hp
              simp only [case22,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              intro hm
              have parity := even 11 hm (by decide)
              omega
            · intro r hr
              simp only [case22,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case21) (K := 1999) _ h3 mod3 (by decide) big cert21
            constructor
            · intro p hp
              simp only [case21,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case21,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              intro hm
              have parity := even 11 hm (by decide)
              omega
            · intro r hr
              simp only [case21,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
      · apply certify h (c := case20) (K := 1999) _ h3 mod3 (by decide) big cert20
        constructor
        · intro p hp
          simp only [case20,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          exact e13
        · intro p hp
          simp only [case20,List.mem_nil_iff] at hp
        · intro r hr
          simp only [case20,List.mem_cons,List.mem_nil_iff,or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨by norm_num, by decide, e5⟩
          · exact ⟨by norm_num, by decide, e7.le⟩
    · apply certify h (c := case19) (K := 1999) _ h3 mod3 (by decide) big cert19
      constructor
      · intro p hp
        simp only [case19,List.mem_cons,List.mem_nil_iff,or_false] at hp
        rcases hp with rfl
        exact e7
      · intro p hp
        simp only [case19,List.mem_nil_iff] at hp
      · intro r hr
        simp only [case19,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with rfl
        exact ⟨by norm_num, by decide, e5⟩
  · by_cases e7 : n.factorization 7 = 1
    · by_cases e13 : n.factorization 13 = 1
      · by_cases e11 : n.factorization 11 ≤ 2
        · by_cases e19 : n.factorization 19 = 1
          · by_cases e17 : n.factorization 17 ≤ 2
            · apply certify h (c := case18) (K := 1999) _ h3 mod3 (by decide) big cert18
              constructor
              · intro p hp
                simp only [case18,List.mem_nil_iff] at hp
              · intro p hp
                simp only [case18,List.mem_cons,List.mem_nil_iff,or_false] at hp
                rcases hp with rfl
                intro hm
                have parity := even 5 hm (by decide)
                omega
              · intro r hr
                simp only [case18,List.mem_cons,List.mem_nil_iff,or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl
                · exact ⟨by norm_num, by decide, e7.le⟩
                · exact ⟨by norm_num, by decide, e13.le⟩
                · exact ⟨by norm_num, by decide, e11⟩
                · exact ⟨by norm_num, by decide, e19.le⟩
                · exact ⟨by norm_num, by decide, e17⟩
            · by_cases e31 : n.factorization 31 = 1
              · apply certify h (c := case17) (K := 1999) _ h3 mod3 (by decide) big cert17
                constructor
                · intro p hp
                  simp only [case17,List.mem_nil_iff] at hp
                · intro p hp
                  simp only [case17,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 17 hm (by decide)
                    omega
                · intro r hr
                  simp only [case17,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e11⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
                  · exact ⟨by norm_num, by decide, e31.le⟩
              · apply certify h (c := case16) (K := 1999) _ h3 mod3 (by decide) big cert16
                constructor
                · intro p hp
                  simp only [case16,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl
                  exact e31
                · intro p hp
                  simp only [case16,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 17 hm (by decide)
                    omega
                · intro r hr
                  simp only [case16,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e11⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case15) (K := 1999) _ h3 mod3 (by decide) big cert15
            constructor
            · intro p hp
              simp only [case15,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case15,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              intro hm
              have parity := even 5 hm (by decide)
              omega
            · intro r hr
              simp only [case15,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e11⟩
        · by_cases e19 : n.factorization 19 = 1
          · by_cases e17 : n.factorization 17 ≤ 2
            · by_cases e31 : n.factorization 31 = 1
              · by_cases e37 : n.factorization 37 = 1
                · apply certify h (c := case14) (K := 1999) _ h3 mod3 (by decide) big cert14
                  constructor
                  · intro p hp
                    simp only [case14,List.mem_nil_iff] at hp
                  · intro p hp
                    simp only [case14,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl | rfl
                    · intro hm
                      have parity := even 5 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 11 hm (by decide)
                      omega
                  · intro r hr
                    simp only [case14,List.mem_cons,List.mem_nil_iff,or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨by norm_num, by decide, e7.le⟩
                    · exact ⟨by norm_num, by decide, e13.le⟩
                    · exact ⟨by norm_num, by decide, e19.le⟩
                    · exact ⟨by norm_num, by decide, e17⟩
                    · exact ⟨by norm_num, by decide, e31.le⟩
                    · exact ⟨by norm_num, by decide, e37.le⟩
                · apply certify h (c := case13) (K := 1999) _ h3 mod3 (by decide) big cert13
                  constructor
                  · intro p hp
                    simp only [case13,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl
                    exact e37
                  · intro p hp
                    simp only [case13,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl | rfl
                    · intro hm
                      have parity := even 5 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 11 hm (by decide)
                      omega
                  · intro r hr
                    simp only [case13,List.mem_cons,List.mem_nil_iff,or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨by norm_num, by decide, e7.le⟩
                    · exact ⟨by norm_num, by decide, e13.le⟩
                    · exact ⟨by norm_num, by decide, e19.le⟩
                    · exact ⟨by norm_num, by decide, e17⟩
                    · exact ⟨by norm_num, by decide, e31.le⟩
              · apply certify h (c := case12) (K := 1999) _ h3 mod3 (by decide) big cert12
                constructor
                · intro p hp
                  simp only [case12,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl
                  exact e31
                · intro p hp
                  simp only [case12,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 11 hm (by decide)
                    omega
                · intro r hr
                  simp only [case12,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
                  · exact ⟨by norm_num, by decide, e17⟩
            · by_cases e31 : n.factorization 31 = 1
              · by_cases e37 : n.factorization 37 = 1
                · by_cases e43 : n.factorization 43 = 1
                  · by_cases e23 : n.factorization 23 ≤ 2
                    · apply certify h (c := case11) (K := 1999) _ h3 mod3 (by decide) big cert11
                      constructor
                      · intro p hp
                        simp only [case11,List.mem_nil_iff] at hp
                      · intro p hp
                        simp only [case11,List.mem_cons,List.mem_nil_iff,or_false] at hp
                        rcases hp with rfl | rfl | rfl
                        · intro hm
                          have parity := even 5 hm (by decide)
                          omega
                        · intro hm
                          have parity := even 11 hm (by decide)
                          omega
                        · intro hm
                          have parity := even 17 hm (by decide)
                          omega
                      · intro r hr
                        simp only [case11,List.mem_cons,List.mem_nil_iff,or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨by norm_num, by decide, e7.le⟩
                        · exact ⟨by norm_num, by decide, e13.le⟩
                        · exact ⟨by norm_num, by decide, e19.le⟩
                        · exact ⟨by norm_num, by decide, e31.le⟩
                        · exact ⟨by norm_num, by decide, e37.le⟩
                        · exact ⟨by norm_num, by decide, e43.le⟩
                        · exact ⟨by norm_num, by decide, e23⟩
                    · by_cases e29 : n.factorization 29 ≤ 2
                      · apply certify h (c := case10) (K := 1999) _ h3 mod3 (by decide) big cert10
                        constructor
                        · intro p hp
                          simp only [case10,List.mem_nil_iff] at hp
                        · intro p hp
                          simp only [case10,List.mem_cons,List.mem_nil_iff,or_false] at hp
                          rcases hp with rfl | rfl | rfl | rfl
                          · intro hm
                            have parity := even 5 hm (by decide)
                            omega
                          · intro hm
                            have parity := even 11 hm (by decide)
                            omega
                          · intro hm
                            have parity := even 17 hm (by decide)
                            omega
                          · intro hm
                            have parity := even 23 hm (by decide)
                            omega
                        · intro r hr
                          simp only [case10,List.mem_cons,List.mem_nil_iff,or_false] at hr
                          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact ⟨by norm_num, by decide, e7.le⟩
                          · exact ⟨by norm_num, by decide, e13.le⟩
                          · exact ⟨by norm_num, by decide, e19.le⟩
                          · exact ⟨by norm_num, by decide, e31.le⟩
                          · exact ⟨by norm_num, by decide, e37.le⟩
                          · exact ⟨by norm_num, by decide, e43.le⟩
                          · exact ⟨by norm_num, by decide, e29⟩
                      · by_cases e53 : n.factorization 53 ≤ 2
                        · apply certify h (c := case9) (K := 1999) _ h3 mod3 (by decide) big cert9
                          constructor
                          · intro p hp
                            simp only [case9,List.mem_nil_iff] at hp
                          · intro p hp
                            simp only [case9,List.mem_cons,List.mem_nil_iff,or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl
                            · intro hm
                              have parity := even 5 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 11 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 17 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 23 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 29 hm (by decide)
                              omega
                          · intro r hr
                            simp only [case9,List.mem_cons,List.mem_nil_iff,or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · exact ⟨by norm_num, by decide, e7.le⟩
                            · exact ⟨by norm_num, by decide, e13.le⟩
                            · exact ⟨by norm_num, by decide, e19.le⟩
                            · exact ⟨by norm_num, by decide, e31.le⟩
                            · exact ⟨by norm_num, by decide, e37.le⟩
                            · exact ⟨by norm_num, by decide, e43.le⟩
                            · exact ⟨by norm_num, by decide, e53⟩
                        · apply certify h (c := case8) (K := 1999) _ h3 mod3 (by decide) big cert8
                          constructor
                          · intro p hp
                            simp only [case8,List.mem_nil_iff] at hp
                          · intro p hp
                            simp only [case8,List.mem_cons,List.mem_nil_iff,or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
                            · intro hm
                              have parity := even 5 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 11 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 17 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 23 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 29 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 53 hm (by decide)
                              omega
                          · intro r hr
                            simp only [case8,List.mem_cons,List.mem_nil_iff,or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                            · exact ⟨by norm_num, by decide, e7.le⟩
                            · exact ⟨by norm_num, by decide, e13.le⟩
                            · exact ⟨by norm_num, by decide, e19.le⟩
                            · exact ⟨by norm_num, by decide, e31.le⟩
                            · exact ⟨by norm_num, by decide, e37.le⟩
                            · exact ⟨by norm_num, by decide, e43.le⟩
                  · apply certify h (c := case7) (K := 1999) _ h3 mod3 (by decide) big cert7
                    constructor
                    · intro p hp
                      simp only [case7,List.mem_cons,List.mem_nil_iff,or_false] at hp
                      rcases hp with rfl
                      exact e43
                    · intro p hp
                      simp only [case7,List.mem_cons,List.mem_nil_iff,or_false] at hp
                      rcases hp with rfl | rfl | rfl
                      · intro hm
                        have parity := even 5 hm (by decide)
                        omega
                      · intro hm
                        have parity := even 11 hm (by decide)
                        omega
                      · intro hm
                        have parity := even 17 hm (by decide)
                        omega
                    · intro r hr
                      simp only [case7,List.mem_cons,List.mem_nil_iff,or_false] at hr
                      rcases hr with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨by norm_num, by decide, e7.le⟩
                      · exact ⟨by norm_num, by decide, e13.le⟩
                      · exact ⟨by norm_num, by decide, e19.le⟩
                      · exact ⟨by norm_num, by decide, e31.le⟩
                      · exact ⟨by norm_num, by decide, e37.le⟩
                · apply certify h (c := case6) (K := 1999) _ h3 mod3 (by decide) big cert6
                  constructor
                  · intro p hp
                    simp only [case6,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl
                    exact e37
                  · intro p hp
                    simp only [case6,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl | rfl | rfl
                    · intro hm
                      have parity := even 5 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 11 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 17 hm (by decide)
                      omega
                  · intro r hr
                    simp only [case6,List.mem_cons,List.mem_nil_iff,or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl
                    · exact ⟨by norm_num, by decide, e7.le⟩
                    · exact ⟨by norm_num, by decide, e13.le⟩
                    · exact ⟨by norm_num, by decide, e19.le⟩
                    · exact ⟨by norm_num, by decide, e31.le⟩
              · apply certify h (c := case5) (K := 1999) _ h3 mod3 (by decide) big cert5
                constructor
                · intro p hp
                  simp only [case5,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl
                  exact e31
                · intro p hp
                  simp only [case5,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 11 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 17 hm (by decide)
                    omega
                · intro r hr
                  simp only [case5,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case4) (K := 1999) _ h3 mod3 (by decide) big cert4
            constructor
            · intro p hp
              simp only [case4,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case4,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl | rfl
              · intro hm
                have parity := even 5 hm (by decide)
                omega
              · intro hm
                have parity := even 11 hm (by decide)
                omega
            · intro r hr
              simp only [case4,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
      · by_cases e11 : n.factorization 11 ≤ 2
        · apply certify h (c := case3) (K := 1999) _ h3 mod3 (by decide) big cert3
          constructor
          · intro p hp
            simp only [case3,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl
            exact e13
          · intro p hp
            simp only [case3,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl
            intro hm
            have parity := even 5 hm (by decide)
            omega
          · intro r hr
            simp only [case3,List.mem_cons,List.mem_nil_iff,or_false] at hr
            rcases hr with rfl | rfl
            · exact ⟨by norm_num, by decide, e7.le⟩
            · exact ⟨by norm_num, by decide, e11⟩
        · apply certify h (c := case2) (K := 1999) _ h3 mod3 (by decide) big cert2
          constructor
          · intro p hp
            simp only [case2,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl
            exact e13
          · intro p hp
            simp only [case2,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl | rfl
            · intro hm
              have parity := even 5 hm (by decide)
              omega
            · intro hm
              have parity := even 11 hm (by decide)
              omega
          · intro r hr
            simp only [case2,List.mem_cons,List.mem_nil_iff,or_false] at hr
            rcases hr with rfl
            exact ⟨by norm_num, by decide, e7.le⟩
    · by_cases e13 : n.factorization 13 = 1
      · apply certify h (c := case1) (K := 1999) _ h3 mod3 (by decide) big cert1
        constructor
        · intro p hp
          simp only [case1,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          exact e7
        · intro p hp
          simp only [case1,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          intro hm
          have parity := even 5 hm (by decide)
          omega
        · intro r hr
          simp only [case1,List.mem_cons,List.mem_nil_iff,or_false] at hr
          rcases hr with rfl
          exact ⟨by norm_num, by decide, e13.le⟩
      · apply certify h (c := case0) (K := 1999) _ h3 mod3 (by decide) big cert0
        constructor
        · intro p hp
          simp only [case0,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl | rfl
          · exact e7
          · exact e13
        · intro p hp
          simp only [case0,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          intro hm
          have parity := even 5 hm (by decide)
          omega
        · intro r hr
          simp only [case0,List.mem_nil_iff] at hr

end NoThreeCount
