import Sharp

/-!
# A counting step from Erdős problem 1052

SPDX-License-Identifier: Apache-2.0

This file recovers the submitted counting step and transfers it to
any number satisfying the unitary divisor product equation.
The counting statement and product transfer adapt the reduction by
@bennybuoy in lefttosolve2/open-math-agents. See ATTRIBUTION.md.
-/

namespace PowerPlusOne

/-- An order of twice a power of three supplies the required divisibility
of the exponent, with no primality assumption on the base. -/
theorem step {p e q k : ℕ} (hp : 2 ≤ p) (he : 0 < e) (hd : q ∣ p^e+1)
    (ho : orderOf (p : ZMod q) = 2*3^k) :
    k ≤ ((p^e+1).primeFactors.filter (fun r => r % 3 = 1)).card + 1 := by
  have h : (p : ZMod q)^e = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hdiv : orderOf (p : ZMod q) ∣ 2*e := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h]
    simp
  rw [ho, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hdiv
  refine (uniformBound hp Nat.prime_three (by decide) he hdiv).trans
    (Nat.add_le_add_right (Finset.card_le_card ?_) _)
  intro r hr
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hr
  have := (Nat.prime_of_mem_primeFactors hm).two_le
  exact Finset.mem_filter.mpr ⟨hm, by omega⟩

/-- Under the unitary product identity, the primes counted in the step
already occur in N itself. -/
theorem transfer {N p q k : ℕ} (hN : 0 < N)
    (hbal : (∏ r ∈ N.primeFactors, (1 + r ^ N.factorization r)) = 2*N)
    (hp : p ∈ N.primeFactors) (hd : q ∣ p^(N.factorization p)+1)
    (ho : orderOf (p : ZMod q) = 2*3^k) :
    k ≤ (N.primeFactors.filter (fun r => r % 3 = 1)).card + 1 := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have he := prime.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hfac : p^(N.factorization p)+1 ∣ 2*N := by
    rw [← hbal, Nat.add_comm]
    exact Finset.dvd_prod_of_mem _ hp
  refine (step prime.two_le he hd ho).trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)
  intro r hr
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hr
  obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hm
  have nn : ¬r ∣ 2 := by
    intro h
    have := (Nat.dvd_prime Nat.prime_two).mp h
    have := pr.two_le
    omega
  have dd := (pr.dvd_mul.mp (dr.trans hfac)).resolve_left nn
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr, dd, hN.ne'⟩, hc⟩

end PowerPlusOne
