import Reach
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Each prime has one source

SPDX-License-Identifier: Apache-2.0

A prime in S occurs to exponent one on the right. On the left this
single occurrence comes from u or from a unique shifted prime in S.
-/

namespace ShiftSupport

open Finset

variable {b u p : ℕ} {S : Finset ℕ}
    (hb : 0 < b) (he : 2 ∣ b) (hu : 0 < u)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ ¬ q ∣ b)
    (bal : u * (∏ q ∈ S, (1+q)) = (2*b) * ∏ q ∈ S, q)

include hb he hu hs bal

/-- Count the sources with their multiplicities. -/
theorem occurrence (hp : p ∈ S) :
    u.factorization p + ∑ q ∈ S, (1+q).factorization p = 1 := by
  obtain ⟨pp, pb⟩ := hs p hp
  have left : ∀ q ∈ S, 1 + q ≠ 0 := by intros; omega
  have right : ∀ q ∈ S, q ≠ 0 := fun q hq => (hs q hq).1.ne_zero
  have ndiv : ¬ p ∣ 2*b := fun h =>
    pb ((pp.dvd_mul.mp h).elim (fun h2 => h2.trans he) id)
  have once : (∑ q ∈ S, q.factorization p) = 1 := by
    calc
      _ = ∑ q ∈ S, if q = p then 1 else 0 := by
        apply sum_congr rfl
        intro q hq
        rw [(hs q hq).1.factorization, Finsupp.single_apply]
      _ = 1 := by simp [hp]
  have h := congrArg (fun n : ℕ => n.factorization p) bal
  rw [Nat.factorization_mul hu.ne' (prod_ne_zero_iff.mpr left),
      Nat.factorization_mul (by omega : 2*b ≠ 0) (prod_ne_zero_iff.mpr right),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ndiv,
      Nat.factorization_prod_apply left, Nat.factorization_prod_apply right, once, zero_add] at h
  exact h

/-- If p is supplied by u, no shift in S can also supply p. -/
theorem rootOnly (hp : p ∈ S) (hd : p ∣ u) :
    u.factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ q+1 := by
  have eq := occurrence hb he hu hs bal hp
  have pr := (hs p hp).1
  have pos := pr.factorization_pos_of_dvd hu.ne' hd
  refine ⟨by omega, ?_⟩
  intro q hq h
  rw [add_comm] at h
  have one := pr.factorization_pos_of_dvd (by omega : 1+q ≠ 0) h
  have le := single_le_sum (f := fun t => (1+t).factorization p) (fun _ _ => Nat.zero_le _) hq
  omega

/-- Every nonroot has a unique parent, and the incoming factor has exponent one. -/
theorem parent (hp : p ∈ S) (hd : ¬ p ∣ u) :
    ∃ q ∈ S, (q+1).factorization p = 1 ∧ 2*p ≤ q+1 ∧
      ∀ t ∈ S, p ∣ t+1 → t = q := by
  have eq := occurrence hb he hu hs bal hp
  obtain ⟨pp,pb⟩ := hs p hp
  have d : p ∣ u * ∏ t ∈ S, (1+t) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => t) hp) _
  obtain ⟨q,hq,dq⟩ := pp.prime.exists_mem_finset_dvd ((pp.dvd_mul.mp d).resolve_left hd)
  have one := pp.factorization_pos_of_dvd (by omega : 1+q ≠ 0) dq
  rw [← add_sum_erase S (fun t => (1+t).factorization p) hq] at eq
  have f : (1+q).factorization p = 1 := by omega
  rw [add_comm] at dq f
  refine ⟨q,hq,f,descent he (hs q hq).1 (hs q hq).2 pp pb dq, ?_⟩
  intro t ht dt
  by_contra hne
  rw [add_comm] at dt
  have pos := pp.factorization_pos_of_dvd (by omega : 1+t ≠ 0) dt
  have le := single_le_sum (f := fun x => (1+x).factorization p) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne, ht⟩ : t ∈ S.erase q)
  omega

end ShiftSupport
