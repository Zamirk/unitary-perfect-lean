import Support.Count
import Size

/-!
For a unitary perfect number not divisible by three, the primes occurring
to exponent one supply both products in the weighted size estimate.
The count and the congruence are taken from the cited reductions.
-/

namespace UnitarySize
open NoThreeCount
open Balance (prod_eq_two_mul)

theorem three_free {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    10 ^ 11261 < n := by
  obtain ⟨_, mod3, _⟩ := Balance.restrictions h h3
  have mem {p} (hm : p ∈ simples n) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
    ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1,
      Finset.ne_of_mem_erase (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have sub : simples n ⊆ n.primeFactors := fun _ hq ↦ (mem hq).1
  have prime : ∀ q ∈ simples n, q.Prime :=
    fun _ hq ↦ Nat.prime_of_mem_primeFactors (sub hq)
  refine size (simples n) h.2 prime ?_ (many_simple h h3) ?_ ?_
  · intro q hq
    obtain ⟨m, ne, e⟩ := mem hq
    have := mod3 q m ne e
    have : q % 2 = 1 := Nat.odd_iff.mp ((prime q hq).odd_of_ne_two ne)
    omega
  · exact (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd n)
  · rw [← prod_eq_two_mul h]
    have eq : (∏ q ∈ simples n, (q + 1)) =
        ∏ q ∈ simples n, (1 + q ^ n.factorization q) := by
      exact Finset.prod_congr rfl fun q hq ↦ by rw [(mem hq).2.2, pow_one, add_comm]
    rw [eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub

end UnitarySize
