import Counts
import Mathlib.Data.Nat.Prime.Int

/-!
# Combine the bounds for all odd primes

SPDX-License-Identifier: Apache-2.0

A prime cannot have two distinct orders for the same base. Strip off
the entire two-part of the exponent before counting, so every level
uses the same base. Reserve a prime dividing u+1 for the common base u.
-/

namespace PowerPlusOne

open Finset

/-- Number of odd prime factors of n, with multiplicity. -/
def oddWeight (n : ℕ) : ℕ :=
  ∑ l ∈ n.primeFactors.erase 2, n.factorization l

/-- The order values contributed by powers of a single prime. -/
def levels (n l : ℕ) : Finset ℕ :=
  (range (n.factorization l)).image fun d => 2*l^(d+1)

/-- Prime powers coming from different primes never overlap. -/
theorem countOrders (n : ℕ) :
    ((n.primeFactors.erase 2).biUnion (levels n)).card = oddWeight n := by
  have hd : Set.PairwiseDisjoint (↑(n.primeFactors.erase 2) : Set ℕ) (levels n) := by
    intro l hl m hm ne
    have pl := Nat.prime_of_mem_primeFactors (mem_erase.mp hl).2
    have pm := Nat.prime_of_mem_primeFactors (mem_erase.mp hm).2
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, he⟩ := mem_image.mp hz'
    exact ne (pl.pow_inj pm (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he.symm)).1
  rw [card_biUnion hd, oddWeight]
  apply sum_congr rfl
  intro l hl
  have pl := Nat.prime_of_mem_primeFactors (mem_erase.mp hl).2
  have mono : StrictMono (fun d : ℕ => 2*l^(d+1)) := fun _ _ hab =>
    Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ pl.one_lt (Nat.succ_lt_succ hab))
      (by decide)
  rw [levels, card_image_of_injective _ mono.injective, card_range]

/-- Every odd prime power dividing n divides its odd part. -/
theorem inOddPart {n l a : ℕ} (hn : 0 < n) (hl : l.Prime) (hne : l ≠ 2)
    (ha : a ≤ n.factorization l) : l^a ∣ n / 2^n.factorization 2 := by
  have cop := (Nat.coprime_primes hl Nat.prime_two).mpr hne
  apply (cop.pow a (n.factorization 2)).dvd_of_dvd_mul_left
  rw [Nat.ordProj_mul_ordCompl_eq_self]
  exact (hl.pow_dvd_iff_le_factorization hn.ne').mpr ha

/-- One prime of u^m+1 comes from u+1. Its order divides two. -/
theorem reserve {u m : ℕ} (hu : 2 ≤ u) (hm : Odd m) :
    ∃ r ∈ (u^m+1).primeFactors, orderOf (u : ZMod r) ≤ 2 := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : u+1 ≠ 1)
  have he : (u : ZMod r) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hdiv : r ∣ u^m+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [he, hm.neg_pow, one_pow, neg_add_cancel]
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hdiv, by omega⟩, ?_⟩
  apply Nat.le_of_dvd (by decide : 0 < 2)
  rw [orderOf_dvd_iff_pow_eq_one, he]
  simp

/-- Each level other than the possible order six is supplied by a prime
different from the reserved prime. -/
theorem allOrders {n u m r : ℕ} (hn : 0 < n) (hu : 2 ≤ u) (hm : Odd m)
    (he : m = n / 2^n.factorization 2) (hr : orderOf (u : ZMod r) ≤ 2) :
    (n.primeFactors.erase 2).biUnion (levels n) ⊆
      (if u = 2 ∧ 3 ∣ n then {6} else ∅) ∪
        (((u^m+1).primeFactors.erase r).image (fun s => orderOf (u : ZMod s))) := by
  intro z hz
  obtain ⟨l, hl, hlev⟩ := mem_biUnion.mp hz
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hlev
  obtain ⟨hne, hmem⟩ := mem_erase.mp hl
  have pl := Nat.prime_of_mem_primeFactors hmem
  have ho := pl.odd_of_ne_two hne
  have hl3 : 3 ≤ l := by have := pl.two_le; omega
  have hpow : 2 < 2*l^(d+1) :=
    by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
        (Nat.one_lt_pow (by omega : d+1 ≠ 0) pl.one_lt) (by decide : 0 < 2)
  by_cases small : u = 2 ∧ l = 3 ∧ d = 0
  · obtain ⟨rfl,rfl,rfl⟩ := small
    exact mem_union_left _ (by simp [Nat.dvd_of_mem_primeFactors hmem])
  have ht : 3 ≤ u^(l^d) ∨ 5 ≤ l := by
    by_cases h : d = 0
    · rw [h,pow_zero,pow_one]
      rw [Nat.odd_iff] at ho
      omega
    · left
      have hh := Nat.one_lt_pow h pl.one_lt
      exact le_trans (by decide : 3 ≤ 2^2)
        ((Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right (by omega) hh))
  have hd' : l^(d+1) ∣ m := by rw [he]; exact inOddPart hn pl hne (mem_range.mp hd)
  obtain ⟨s, hs, _, ho'⟩ := divisor hu pl ho ht hm hd'
  have ne : s ≠ r := by
    intro h
    subst s
    exact hpow.not_ge (ho' ▸ hr)
  exact mem_union_right _ (mem_image.mpr ⟨s,mem_erase.mpr ⟨ne,hs⟩,ho'⟩)

/-- If b is at least two, the number of distinct primes dividing b^n+1
is at least the number of odd prime factors of n counted with multiplicity.
There is an extra prime unless b = 2 and n is an odd multiple of 3. -/
theorem combined {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    oddWeight n + (if 2 < b ∨ Even n ∨ ¬ 3 ∣ n then 1 else 0) ≤ (b^n+1).primeFactors.card := by
  let w := 2^n.factorization 2
  let m := n / w
  let u := b^w
  have hw : 0 < w := pow_pos (by decide) _
  have hu : 2 ≤ u := Nat.one_lt_pow hw.ne' hb
  have hm : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  have e : w*m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have eq : b^n = u^m := by rw [← e, pow_mul]
  have small (h : u = 2 ∧ 3 ∣ n) : ¬ (2 < b ∨ Even n ∨ ¬ 3 ∣ n) := by
    obtain ⟨h, hd⟩ := h
    have le : b ≤ u := by simpa [u] using Nat.pow_le_pow_right (by omega : 0 < b) hw
    have hw1 : w = 1 := by
      by_contra hne
      have hh : 4 ≤ u := (Nat.pow_le_pow_left hb 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    rw [hw1, one_mul] at e
    rw [Nat.odd_iff] at hm
    rw [even_iff_two_dvd]
    omega
  obtain ⟨r, hr, horder⟩ := reserve hu hm
  have hc := (card_le_card (allOrders hn hu hm rfl horder)).trans (card_union_le _ _)
  have he := hc.trans (Nat.add_le_add_left card_image_le _)
  rw [countOrders, card_erase_of_mem hr] at he
  have hv := card_pos.mpr (show (u^m+1).primeFactors.Nonempty from ⟨r, hr⟩)
  rw [eq]
  by_cases h : u = 2 ∧ 3 ∣ n
  · rw [if_neg (small h)]
    rw [if_pos h, card_singleton] at he
    omega
  · rw [if_neg h, card_empty] at he
    split <;> omega

end PowerPlusOne
