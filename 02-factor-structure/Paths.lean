import Ledger

/-!
# Routes through shifted prime divisors

SPDX-License-Identifier: Apache-2.0
-/

namespace ShiftSupport

open Finset

/-- A route starts at a prime r of u outside b and ends at p after d shifts. -/
inductive Route (b u : ℕ) : ℕ → ℕ → ℕ → Prop
  | start {r} (mem : r ∈ u.primeFactors) (ok : ¬ r ∣ b) : Route b u r 0 r
  | step {r d q p} (prev : Route b u r d q)
      (hp : Nat.Prime p) (ok : ¬ p ∣ b) (hd : p ∣ q+1) : Route b u r (d+1) p

variable {b u p r d : ℕ}

/-- The endpoint shrinks geometrically after subtracting one. -/
theorem shrink (he : 2 ∣ b) (h : Route b u r d p) :
    p.Prime ∧ ¬ p ∣ b ∧ 2^d * (p-1) ≤ r-1 := by
  induction h with
  | start hr ok => exact ⟨Nat.prime_of_mem_primeFactors hr, ok, by simp⟩
  | @step d q p _ hp ok hd ih =>
    obtain ⟨hq, hqb, hle⟩ := ih
    refine ⟨hp, ok, ?_⟩
    rw [pow_succ, Nat.mul_assoc]
    have := descent he hq hqb hp ok hd
    exact (Nat.mul_le_mul_left _ (by omega : 2*(p-1) ≤ q-1)).trans hle

theorem startPrime (h : Route b u r d p) : r ∈ u.primeFactors ∧ ¬ r ∣ b := by
  induction h with
  | start hr hn => exact ⟨hr, hn⟩
  | step _ _ _ _ ih => exact ih

theorem routeLimit (he : 2 ∣ b) (hu : 0 < u) (h : Route b u r d p) :
    2^(d+1) < u := by
  have hr := Nat.le_of_dvd hu (Nat.dvd_of_mem_primeFactors (startPrime h).1)
  obtain ⟨hp, hn, hle⟩ := shrink he h
  have h3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! h2
    exact hn ((by omega : 2 = p) ▸ he)
  rw [pow_succ]
  have := Nat.mul_le_mul_left (2^d) (by omega : 2 ≤ p-1)
  omega

variable {S : Finset ℕ}
    (hb : 0 < b) (he : 2 ∣ b) (hu : 0 < u)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ ¬ q ∣ b)
    (bal : u * (∏ q ∈ S, (1+q)) = (2*b) * ∏ q ∈ S, q)

include he hu hs bal

/-- Recover exactly S, without any extra bound on the endpoints. -/
theorem routeIff (x : ℕ) : x ∈ S ↔ ∃ r d, Route b u r d x := by
  rw [generated he hu hs bal]
  constructor
  · rintro ⟨r, hr, hn, h⟩
    refine ⟨r, ?_⟩
    induction h with
    | refl => exact ⟨0, .start hr hn⟩
    | tail _ edge ih =>
      obtain ⟨d,h⟩ := ih
      exact ⟨d+1,.step h edge.1 edge.2.1 edge.2.2⟩
  · rintro ⟨r,d,h⟩
    refine ⟨r,(startPrime h).1,(startPrime h).2,?_⟩
    induction h with
    | start => exact .refl
    | step _ hp ok hd ih => exact ih.tail ⟨hp,ok,hd⟩

include hb

/-- A prime reached from two roots must have the same root and the same depth. -/
theorem uniqueRoute {s k : ℕ} (h : Route b u r d p) (g : Route b u s k p) :
    r = s ∧ d = k := by
  have mem {x a j : ℕ} (t : Route b u a j x) : x ∈ S :=
    (routeIff he hu hs bal x).mpr ⟨a,j,t⟩
  induction h generalizing s k with
  | start hr hn =>
    cases g with
    | start => exact ⟨rfl,rfl⟩
    | step prev hp ok hd =>
      have h := rootOnly hb he hu hs bal (mem (.start hr hn)) (Nat.dvd_of_mem_primeFactors hr)
      exact (h.2 _ (mem prev) hd).elim
  | @step d q p prev hp ok hd ih =>
    have hm := mem (Route.step prev hp ok hd)
    have nd : ¬ p ∣ u := fun h =>
      (rootOnly hb he hu hs bal hm h).2 q (mem prev) hd
    cases g with
    | start hr => exact (nd (Nat.dvd_of_mem_primeFactors hr)).elim
    | step other _ _ hdt =>
      obtain ⟨z,_,_,_,hz⟩ := parent hb he hu hs bal hm nd
      have eq := (hz q (mem prev) hd).trans (hz _ (mem other) hdt).symm
      rw [← eq] at other
      obtain ⟨a,b⟩ := ih other
      exact ⟨a,congrArg Nat.succ b⟩

end ShiftSupport
