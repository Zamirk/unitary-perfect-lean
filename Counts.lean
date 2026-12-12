import Orders

/-!
# Counting distinct prime divisors with a prescribed congruence

SPDX-License-Identifier: Apache-2.0
-/

namespace PowerPlusOne

variable {b n l k lo : ℕ}

/-- Prime divisors of N congruent to one modulo M. -/
def primesOne (N M : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun r => M ∣ r-1)

/-- Count the distinct orders from the interval [lo,k). The lower endpoint
controls the strength of the common congruence for the prime factors. -/
theorem countLevels (hb : 2 ≤ b) (hl : l.Prime) (ho : Odd l) (hn : Odd n)
    (hk : l^k ∣ n) (ht : 3 ≤ b^(l^lo) ∨ 5 ≤ l) :
    k ≤ (primesOne (b^n+1) (2*l^(lo+1))).card + lo := by
  let S := primesOne (b^n+1) (2*l^(lo+1))
  let ord (r : ℕ) := orderOf (b : ZMod r)
  let idx (d : ℕ) := 2*l^(d+1)
  have inc : StrictMono idx := fun _ _ hab =>
    Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hl.one_lt (Nat.succ_lt_succ hab))
      (by decide)
  have sub : (Finset.Ico lo k).image idx ⊆ S.image ord := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hlo,hi⟩ := Finset.mem_Ico.mp hd
    have h : 3 ≤ b^(l^d) ∨ 5 ≤ l :=
      ht.imp_left (fun h3 => h3.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right hl.pos hlo)))
    obtain ⟨r, hr, hdiv, hord⟩ := divisor hb hl ho h hn ((pow_dvd_pow l hi).trans hk)
    have hsmall := Nat.mul_dvd_mul_left 2 (pow_dvd_pow l (Nat.succ_le_succ hlo))
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hsmall.trans hdiv⟩, hord⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ inc.injective, Nat.card_Ico] at bound
  change k ≤ S.card + lo
  omega

/-- The exponent n need not be odd. Write it as w*l^k and use b^w as
the base. The hypothesis on the first level omits just one small case. -/
theorem tailBound (hb : 2 ≤ b) (hl : l.Prime) (ho : Odd l) (hn : 0 < n)
    (hk : l^k ∣ n) (h : 2 < b ∨ 3 < l ∨ l^k < n ∨ 0 < lo) :
    k ≤ (primesOne (b^n+1) (2*l^(lo+1))).card + lo := by
  obtain ⟨w, hw⟩ := hk
  have hwpos : 0 < w := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at hw; omega)
  have hu : 2 ≤ b^w := Nat.one_lt_pow hwpos.ne' hb
  have ht : 3 ≤ (b^w)^(l^lo) ∨ 5 ≤ l := by
    by_cases h5 : 5 ≤ l
    · exact Or.inr h5
    left
    have odd := Nat.odd_iff.mp ho
    have hb' : b ≤ b^w := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hwpos
    have hu' : b^w ≤ (b^w)^(l^lo) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b^w) (pow_pos hl.pos lo)
    by_cases hlo : 0 < lo
    · have h2 := Nat.one_lt_pow hlo.ne' hl.one_lt
      exact le_trans (by decide : 3 ≤ 2^2) ((Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right (by omega) h2))
    by_cases hw2 : 2 ≤ w
    · exact (le_trans (by decide : 3 ≤ 2^2) ((Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right (by omega) hw2))).trans hu'
    rw [show w = 1 by omega, mul_one] at hw
    omega
  have hcnt := countLevels hu hl ho (ho.pow : Odd (l^k)) dvd_rfl ht
  rw [hw, mul_comm, pow_mul]
  exact hcnt

/-- For every power of an odd prime dividing n, count the primes congruent
to 1 modulo twice that prime, with just the exceptional base 2 at l = 3. -/
theorem fullBound (hb : 2 ≤ b) (hl : l.Prime) (ho : Odd l) (hn : 0 < n)
    (hk : l^k ∣ n) (h : b ≠ 2 ∨ l ≠ 3 ∨ n ≠ l^k) :
    k ≤ (primesOne (b^n+1) (2*l)).card := by
  have := Nat.odd_iff.mp ho
  have := hl.two_le
  have := Nat.le_of_dvd hn hk
  simpa only [zero_add, pow_one, add_zero] using
    tailBound hb hl ho hn hk (lo := 0) (by omega)

/-- Without exclusions one can always start at the second level. -/
theorem uniformBound (hb : 2 ≤ b) (hl : l.Prime) (ho : Odd l) (hn : 0 < n)
    (hk : l^k ∣ n) :
    k ≤ (primesOne (b^n+1) (2*l^2)).card + 1 :=
  tailBound hb hl ho hn hk (lo := 1) (by omega)

/-- The exception in fullBound is necessary already at n=3. -/
theorem exception : (primesOne (2^3+1) (2*3)).card = 0 := by
  rw [primesOne, show (2:ℕ)^3+1 = 3^2 by decide, Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_three]
  simp

end PowerPlusOne
