import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A new prime factor at an odd exponent

SPDX-License-Identifier: Apache-2.0

Lifting the exponent bounds all the prime powers supported on the
old factor t + 1. A strict size comparison forces another prime.
-/

namespace PowerPlusOne

variable {t l r : ℕ}

/-- An odd exponent only increases the old prime multiplicities
by the corresponding multiplicities in the exponent. -/
theorem oldFactors (hr : r.Prime) (hd : r ∣ t+1) (hl : Odd l) :
    emultiplicity r (t^l+1) = emultiplicity r ((t+1)*l) := by
  have hn : ¬r ∣ t := fun ht => hr.not_dvd_one ((Nat.dvd_add_iff_right ht).mpr hd)
  rw [emultiplicity_mul (Nat.prime_iff.mp hr)]
  by_cases h : r = 2
  · subst r
    have hu : ¬ 2 ∣ l := by rw [Nat.odd_iff] at hl; omega
    rw [emultiplicity_eq_zero.mpr hu, add_zero]
    have h1 : (2 : ℤ) ∣ (t : ℤ) - (-1) := by
      rw [sub_neg_eq_add]
      exact_mod_cast hd
    have h2 : ¬ (2 : ℤ) ∣ (t : ℤ) := by exact_mod_cast hn
    have h3 : ¬ (2 : ℤ) ∣ (l : ℤ) := by exact_mod_cast hu
    have e := emultiplicity_pow_sub_pow_of_prime Int.prime_two h1 h2 h3
    rw [hl.neg_pow, one_pow, sub_neg_eq_add, sub_neg_eq_add] at e
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    push_cast
    exact e
  · simpa only [one_pow] using Nat.emultiplicity_pow_add_pow hr (hr.odd_of_ne_two h) hd hn hl

/-- Beyond either of the two indicated starting points, the power sum
exceeds the contribution that can come from old primes. -/
theorem growth (ht : 2 ≤ t) (hl : 3 ≤ l) (h : 3 ≤ t ∨ 5 ≤ l) :
    (t+1)*l < t^l+1 := by
  have step (i : ℕ) (hi : 3 ≤ i) (hprev : (t+1)*i < t^i+1) :
      (t+1)*(i+1) < t^(i+1)+1 := by
    have hb : (t+1)*i ≤ t^i := by omega
    rw [pow_succ]
    apply Nat.lt_succ_of_le
    rw [mul_add, mul_one]
    have := Nat.mul_le_mul_left (t+1) (show i + 1 ≤ i*t by nlinarith)
    rw [mul_add, mul_one, ← mul_assoc] at this
    exact this.trans (Nat.mul_le_mul_right t hb)
  rcases h with h | h
  · induction l, hl using Nat.le_induction with
    | base => nlinarith [Nat.mul_le_mul_left (t^2) h]
    | succ i hi ih => exact step i hi ih
  · clear hl
    induction l, h using Nat.le_induction with
    | base =>
      have hh := Nat.pow_le_pow_left ht 4
      nlinarith [Nat.mul_le_mul_right t hh]
    | succ i hi ih => exact step i (by omega) ih

/-- A new prime factor, without assuming that the base is prime. -/
theorem fresh (ht : 2 ≤ t) (hl : 3 ≤ l) (ho : Odd l) (h : 3 ≤ t ∨ 5 ≤ l) :
    ∃ r : ℕ, r.Prime ∧ r ∣ t^l+1 ∧ ¬ r ∣ t+1 := by
  by_contra! hbad
  have hd : t^l+1 ∣ (t+1)*l := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro r j hr hj
    by_cases hz : j = 0
    · simp [hz]
    have he := oldFactors hr (hbad r hr ((dvd_pow_self _ hz).trans hj)) ho
    rw [pow_dvd_iff_le_emultiplicity, ← he]
    exact pow_dvd_iff_le_emultiplicity.mp hj
  exact (growth ht hl h).not_ge (Nat.le_of_dvd (by positivity) hd)

end PowerPlusOne
