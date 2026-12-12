import Factors

/-!
# Multiplicative orders at successive levels

SPDX-License-Identifier: Apache-2.0

The order argument generalizes the case l = 3 from @bennybuoy's proof
in lefttosolve2/open-math-agents. See ATTRIBUTION.md.
-/

namespace PowerPlusOne

variable {b d l e : ℕ}

/-- A fresh factor for t = b^(l^d) has multiplicative order 2*l^(d+1). -/
theorem level (hb : 2 ≤ b) (hl : l.Prime) (ho : Odd l)
    (h : 3 ≤ b^(l^d) ∨ 5 ≤ l) :
    ∃ r : ℕ, r.Prime ∧ (-(b : ZMod r))^(l^(d+1)) = 1 ∧
      orderOf (b : ZMod r) = 2*l^(d+1) := by
  let t := b^(l^d)
  have hl3 : 3 ≤ l := by
    have := hl.two_le
    rw [Nat.odd_iff] at ho
    omega
  have ht : 2 ≤ t := Nat.one_lt_pow (pow_pos hl.pos _).ne' hb
  obtain ⟨r, hr, hbig, hsmall⟩ := fresh ht hl3 ho h
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hv : Odd (t^l) := by rw [Nat.odd_iff]; omega
    rw [Nat.odd_pow_iff hl.ne_zero, Nat.odd_iff] at hv
    omega
  let : Fact r.Prime := ⟨hr⟩
  let : Fact l.Prime := ⟨hl⟩
  have hlow : (-(b : ZMod r))^(l^d) ≠ 1 := by
    intro heq
    rw [(ho.pow).neg_pow] at heq
    apply hsmall
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [t, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [← heq, add_neg_cancel]
  have hhigh : (-(b : ZMod r))^(l^(d+1)) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hbig
    simp only [t, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
    rw [(ho.pow).neg_pow, pow_succ l d, pow_mul]
    exact neg_eq_iff_add_eq_zero.mpr hz
  have horder := orderOf_eq_prime_pow hlow hhigh
  have hminus : orderOf (-1 : ZMod r) = 2 := by
    simp [orderOf_neg_one, ringChar.eq (ZMod r) r, hr2]
  refine ⟨r, hr, hhigh, ?_⟩
  calc
    _ = orderOf ((-1 : ZMod r) * -(b : ZMod r)) := by simp
    _ = _ := by
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, hminus, horder]
      rw [hminus, horder]
      exact Nat.coprime_two_left.mpr ho.pow

/-- A level also gives a congruence for a prime divisor of the target number. -/
theorem divisor (hb : 2 ≤ b) (hl : l.Prime) (ho : Odd l)
    (h : 3 ≤ b^(l^d) ∨ 5 ≤ l) (he : Odd e) (hd : l^(d+1) ∣ e) :
    ∃ r ∈ (b^e+1).primeFactors, 2*l^(d+1) ∣ r-1 ∧ orderOf (b : ZMod r) = 2*l^(d+1) := by
  obtain ⟨r, hr, hneg, hord⟩ := level hb hl ho h
  let : Fact r.Prime := ⟨hr⟩
  have hdiv : r ∣ b^e + 1 := by
    obtain ⟨a, ha⟩ := hd
    have hz : (-(b : ZMod r))^e = 1 := by rw [ha, pow_mul, hneg, one_pow]
    rw [he.neg_pow] at hz
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [← hz, add_neg_cancel]
  have hu : (b : ZMod r) ≠ 0 := by
    intro hz
    have he' := pow_pos hl.pos (d+1)
    rw [hz, neg_zero, zero_pow he'.ne'] at hneg
    exact zero_ne_one hneg
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hdiv, by omega⟩,
    hord ▸ ZMod.orderOf_dvd_card_sub_one hu, hord⟩

end PowerPlusOne
