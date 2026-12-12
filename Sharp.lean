import Combined

/-!
# Removing the exception for exponents with another prime factor

SPDX-License-Identifier: Apache-2.0

A final cubing preserves all old prime factors and introduces at least
one new prime whenever the starting base is at least three.
-/

namespace PowerPlusOne
open Finset

theorem weightTriple {m : ℕ} (hm : 0 < m) :
    oddWeight (m*3) = oddWeight m + 1 := by
  let S := (m*3).primeFactors.erase 2
  have sub : m.primeFactors.erase 2 ⊆ S :=
    erase_subset_erase _ (Nat.primeFactors_mono (dvd_mul_right _ _) (by positivity))
  have mem : 3 ∈ S := mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_mul_left _ _, by positivity⟩⟩
  have same : (∑ l ∈ S, m.factorization l) = oddWeight m := by
    symm
    apply sum_subset sub
    intro l hl hnot
    have ne := (mem_erase.mp hl).1
    have nd : ¬ l ∣ m := fun hd => hnot (mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hl).2, hd, hm.ne'⟩⟩)
    exact Nat.factorization_eq_zero_of_not_dvd nd
  change (∑ l ∈ S, (m*3).factorization l) = _
  rw [Nat.factorization_mul hm.ne' (by decide)]
  simp only [Finsupp.add_apply, sum_add_distrib, same, Nat.prime_three.factorization,
    Finsupp.single_apply, sum_ite_eq, if_pos mem]

/-- At least one new prime after a cubing with starting base at least three. -/
theorem cubeAdds {t : ℕ} (ht : 3 ≤ t) :
    (t+1).primeFactors.card < (t^3+1).primeFactors.card := by
  have hdiv : t+1 ∣ t^3+1 := by
    simpa only [one_pow] using (show Odd 3 by decide).nat_add_dvd_pow_add_pow t 1
  obtain ⟨r, hr, hd, hn⟩ := fresh (by omega : 2 ≤ t) (le_refl 3) (by decide) (.inl ht)
  apply card_lt_card
  apply (ssubset_iff_of_subset (Nat.primeFactors_mono hdiv (by omega))).mpr
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hd, by omega⟩, fun h => hn (Nat.dvd_of_mem_primeFactors h)⟩

/-- Only powers of three with base two can lose the extra factor. -/
theorem sharpened {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (h : b ≠ 2 ∨ ∀ j : ℕ, n ≠ 3^(j+1)) :
    oddWeight n + 1 ≤ (b^n+1).primeFactors.card := by
  by_cases good : 2 < b ∨ Even n ∨ ¬ 3 ∣ n
  · simpa only [if_pos good] using combined hb hn
  have he : b = 2 := by omega
  subst b
  replace h := h.resolve_left (by simp)
  clear good
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 3 ∣ n
    · obtain ⟨m, hm⟩ := hd
      rw [mul_comm] at hm
      subst n
      have hm1 : 1 < m := by have := h 0; norm_num at this; omega
      have ht : 3 ≤ 2^m := Nat.pow_lt_pow_right (by decide : 1 < 2) hm1
      have prev := ih m (by omega) (by omega) (fun j hj => h (j+1) (by rw [hj, pow_succ _ (j+1)]))
      rw [weightTriple (by omega), pow_mul]
      have := cubeAdds ht
      omega
    · simpa only [if_pos (show 2 < 2 ∨ Even n ∨ ¬ 3 ∣ n from .inr (.inr hd))]
        using combined (le_refl 2) hn

end PowerPlusOne
