import Paths
import Ratio
import Mathlib.Tactic.NormNum.Prime

/-!
# Consequences for two reductions of Erdős problem 1052

SPDX-License-Identifier: Apache-2.0

The two step statements follow @bennybuoy's reductions. They use
different hypotheses. Neither settles the requested uniform bounds.
-/

namespace ShiftSupport

theorem interval {b u : ℕ} {S : Finset ℕ} (he : 2 ∣ b) (hu : 0 < u)
    (sub : S ⊆ Finset.Icc 3 u) (hs : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ b)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    S = by
      classical
      exact (Finset.Icc 3 u).filter (fun p => ∃ r ∈ u.primeFactors, ¬ r ∣ b ∧
        Relation.ReflTransGen (fun q t : ℕ => t.Prime ∧ ¬ t ∣ b ∧ t ∣ q+1) r p) := by
  classical
  ext p
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨sub h, (generated he hu hs bal p).mp h⟩,
    fun h => (generated he hu hs bal p).mpr h.2⟩

end ShiftSupport

namespace SecondLinearBase
open Finset

variable {s : Finset ℕ} {e : ℕ → ℕ} (h₂ : 4 ≤ e 2)
    (hs : ∀ t ∈ s, t ≠ 2 → 7 ≤ t) (he : ∀ t ∈ s, 0 < e t)
    (hp : (∏ t ∈ s, (1 + t ^ e t)) = 2 * ∏ t ∈ s, t ^ e t)

include h₂ hs he hp

/-- The window required in the original problem step. -/
theorem window (q : ℕ) :
    ∃ r ∈ s, r ≠ q ∧ e r = 1 ∧ r ≤ 8 * (s.filter (fun t => t ≠ 2)).card := by
  obtain ⟨r, hr, hq, hl, hsmall⟩ := small_base s e q h₂ hs he hp
  have hcard : (((s.erase 2).erase q).filter (fun t => e t = 1)).card ≤
      (s.filter (fun t => t ≠ 2)).card := by
    apply card_le_card
    intro t ht
    obtain ⟨h₂', hts⟩ := mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2
    exact mem_filter.mpr ⟨hts, h₂'⟩
  exact ⟨r, hr, hq, hl, by omega⟩

/-- There are two ordered bases of exponent one, with a bound on the larger. -/
theorem pair :
    ∃ q ∈ s, ∃ r ∈ s, e q = 1 ∧ e r = 1 ∧ 7 ≤ q ∧ q < r ∧
      7 * r + 17 ≤ 17 * (s.filter (fun t => e t = 1)).card := by
  let L := s.filter (fun t => e t = 1)
  obtain ⟨v,hv,_,ev,_⟩ := small_base s e 2 h₂ hs he hp
  obtain ⟨q,hq,minq⟩ := L.exists_min_image id ⟨v,mem_filter.mpr ⟨hv,ev⟩⟩
  obtain ⟨hq',eq⟩ := mem_filter.mp hq
  obtain ⟨r,hr,ne,er,bound⟩ := small_base s e q h₂ hs he hp
  have le : q ≤ r := minq r (mem_filter.mpr ⟨hr,er⟩)
  have lower := hs q hq' (by intro h; rw [h] at eq; omega)
  have sub : (((s.erase 2).erase q).filter (fun t => e t = 1)) ⊆ L.erase q := by
    intro t ht
    obtain ⟨hm,he'⟩ := mem_filter.mp ht
    obtain ⟨hne,ht'⟩ := mem_erase.mp hm
    exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨(mem_erase.mp ht').2, he'⟩⟩
  have := card_le_card sub
  have eqc := card_erase_add_one hq
  exact ⟨q,hq',r,hr,eq,er,lower,by omega,by change 7*r+17 ≤ 17*L.card; omega⟩

/-- For prime bases at least six must have exponent one. -/
theorem atLeastSix (pr : ∀ t ∈ s, Nat.Prime t) :
    6 ≤ (s.filter (fun t => e t = 1)).card := by
  obtain ⟨q,_,r,hr,_,_,hq,hlt,h⟩ := pair h₂ hs he hp
  have hr11 : 11 ≤ r := by
    have := pr r hr
    by_contra! hsmall
    have cases : r = 8 ∨ r = 9 ∨ r = 10 := by omega
    rcases cases with rfl | rfl | rfl <;> norm_num at this
  omega

end SecondLinearBase
