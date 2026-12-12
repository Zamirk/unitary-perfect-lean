-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @mfmiami, open-math-agents #48021. This extraction splits
-- the computation across files. See ATTRIBUTION.md for details.
import Mathlib.Analysis.Complex.ExponentialBounds
import Support.Balance

namespace NoThreeCount

def scale : ℕ := 1000000000000
def upper (y : ℕ) : ℕ := scale / y + 1
def logCost (y : ℕ) : ℕ :=
  upper (4*y) + upper (4*y+1) + upper (4*y+2) + upper (4*y+3)

theorem upper_spec {y : ℕ} (hy : 0 < y) :
    (scale : ℝ)/(y:ℝ) ≤ upper y := by
  have h := Nat.lt_mul_div_succ scale hy
  unfold upper
  apply (div_le_iff₀ (by exact_mod_cast hy : (0:ℝ)<y)).mpr
  exact_mod_cast (by simpa [Nat.mul_comm] using h.le : scale ≤ (scale / y + 1) * y)

theorem logCost_spec {y : ℕ} (hy : 0 < y) :
    (scale:ℝ) * Real.log (1 + 1/(y:ℝ)) ≤ logCost y := by
  have yp : (0:ℝ) < y := by exact_mod_cast hy
  let t : ℝ := 4 * (y:ℝ)
  have tp : 0 < t := by dsimp [t]; positivity
  have eq : 1+1/(y:ℝ) =
      ((t+1)/t)*((t+2)/(t+1))*((t+3)/(t+2))*((t+4)/(t+3)) := by
    dsimp [t]
    field_simp
  have step (x : ℝ) (hx : 0<x) : Real.log ((x+1)/x) ≤ 1/x := by
    have h := Real.log_le_sub_one_of_pos (show 0<(x+1)/x by positivity)
    have e : (x+1)/x-1 = 1/x := by field_simp; ring
    linarith
  rw [eq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have h0 := step t tp
  have h1 := step (t+1) (by positivity)
  have h2 := step (t+2) (by positivity)
  have h3 := step (t+3) (by positivity)
  rw [show t+1+1=t+2 by ring] at h1
  rw [show t+2+1=t+3 by ring] at h2
  rw [show t+3+1=t+4 by ring] at h3
  have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h0 h1) h2) h3)
    (show (0:ℝ) ≤ scale by positivity)
  simp only [mul_add, ← div_eq_mul_one_div] at h
  have u0 := upper_spec (y := 4*y) (by omega)
  have u1 := upper_spec (y := 4*y+1) (by omega)
  have u2 := upper_spec (y := 4*y+2) (by omega)
  have u3 := upper_spec (y := 4*y+3) (by omega)
  push_cast at u0 u1 u2 u3
  dsimp [t] at h ⊢
  unfold logCost
  push_cast
  linarith

theorem invSq_tail (s : Finset ℕ) : ∀ X : ℕ, 2 ≤ X → (∀ p ∈ s, X ≤ p) →
    ∑ p ∈ s, (1:ℝ)/(p:ℝ)^2 ≤ 1/((X:ℝ)-1) := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro X hx _
    simp only [Finset.sum_empty]
    positivity [show (1:ℝ) < X by exact_mod_cast (by omega : 1<X)]
  | insert p s hmin ih =>
    intro X hx h
    have xp := h p (Finset.mem_insert_self p s)
    have hs (q) (hq : q ∈ s) : p+1 ≤ q := hmin q hq
    have htail := ih (p+1) (by omega) hs
    push_cast at htail
    rw [add_sub_cancel_right] at htail
    have hp : (1:ℝ) < p := by exact_mod_cast (by omega : 1<p)
    have hX : (1:ℝ) < X := by exact_mod_cast (by omega : 1<X)
    have hstep : 1/(p:ℝ)^2+1/(p:ℝ) ≤ 1/((p:ℝ)-1) := by
      field_simp [show (0:ℝ)<(p:ℝ)-1 by linarith, show (0:ℝ)<p by linarith]
      nlinarith
    have mono : 1/((p:ℝ)-1) ≤ 1/((X:ℝ)-1) :=
      one_div_le_one_div_of_le (by linarith) (sub_le_sub_right (by exact_mod_cast xp) 1)
    rw [Finset.sum_insert (fun mem ↦ lt_irrefl p (hmin p mem))]
    linarith

end NoThreeCount

namespace NoThreeCount

structure Table where
  depth : ℕ
  blocked : List ℕ
  fourth : List ℕ
  rates : List (ℕ × ℕ × ℕ)
  deriving Repr

def Table.cut (c : Table) : ℕ := 2 ^ c.depth

def fees (q : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p,_,w) :: l => (if (q+1)%p=0 then w else 0) + fees q l

def capacity : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_,k,w) :: l => k*w + capacity l

def wheel : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

def candidate (p : ℕ) : Bool :=
  if p ≤ 251 then p.minFac == p else p.gcd wheel == 1

theorem candidate_prime {p : ℕ} (hp : p.Prime) : candidate p = true := by
  unfold candidate
  split
  · simp [hp.minFac_eq]
  next high =>
    have dvd : wheel ∣ (251).factorial := by decide +kernel
    have cop : p.Coprime wheel := hp.coprime_iff_not_dvd.mpr (fun h ↦
      high ((hp.dvd_factorial.mp (h.trans dvd))))
    simpa using cop

def Table.cost (c : Table) (p : ℕ) : ℕ :=
  if 5 ≤ p ∧ candidate p = true then
    let rep := logCost (if p ∈ c.fourth then p^4 else p^2)
    if p % 3 = 1 ∧ p ∉ c.blocked then
      max rep (logCost p - (upper c.cut + fees p c.rates))
    else rep
  else 0

def block (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => f lo
  | k+1 => block f lo k + block f (lo+2^k) k

theorem block_spec (f : ℕ → ℕ) (k lo : ℕ) :
    block f lo k = ∑ i ∈ Finset.range (2^k), f (lo+i) := by
  induction k generalizing lo with
  | zero => simp [block]
  | succ k ih =>
    rw [block, pow_succ, Nat.mul_two, Finset.sum_range_add, ih, ih]
    simp only [Nat.add_assoc]

def Table.budget (c : Table) (a K : ℕ) : ℕ :=
  upper (2^a) + upper (c.cut-1) + block c.cost 0 c.depth + K * upper c.cut + capacity c.rates

end NoThreeCount

namespace NoThreeCount
open Balance (prod_eq_two_mul prod_primeFactors_pow_self)
open Balance (fact_pos cop2 fact2_eq)

def oddSupport (n : ℕ) := n.primeFactors.erase 2
def simples (n : ℕ) := (oddSupport n).filter (fun q ↦ n.factorization q = 1)

theorem source_count {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (odd : p≠2) :
    ((simples n).filter (fun q ↦ (q+1)%p=0)).card ≤ n.factorization p := by
  let U := (simples n).filter (fun q ↦ (q+1)%p=0)
  have spec {q} (hq : q ∈ U) : q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ p ∣ q+1 := by
    obtain ⟨mem, d⟩ := Finset.mem_filter.mp hq
    obtain ⟨mem, f⟩ := Finset.mem_filter.mp mem
    exact ⟨Finset.mem_of_mem_erase mem, f, Nat.dvd_of_mod_eq_zero d⟩
  have div : p^U.card ∣ 2*n := by
    rw [← prod_eq_two_mul h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun q hq ↦ ?_)).trans
      (Finset.prod_dvd_prod_of_subset U n.primeFactors (fun q ↦ 1+q^n.factorization q)
        (fun q hq ↦ (spec hq).1))
    simpa [(spec hq).2.1, Nat.add_comm] using (spec hq).2.2
  exact (pp.pow_dvd_iff_le_factorization h.2.ne').mp (((cop2 pp odd).pow_left _).dvd_of_dvd_mul_left div)

theorem sum_fees {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (l : List (ℕ × ℕ × ℕ))
    (hc : ∀ r ∈ l, r.1.Prime ∧ r.1≠2 ∧ n.factorization r.1 ≤ r.2.1) :
    ∑ q ∈ simples n, fees q l ≤ capacity l := by
  induction l with
  | nil => simp [fees,capacity]
  | cons r l ih =>
    obtain ⟨p,k,w⟩ := r
    obtain ⟨pp,odd,bound⟩ := hc _ (List.mem_cons_self)
    have hcap := (source_count h pp odd).trans bound
    have hs := ih (fun x hx ↦ hc _ (List.mem_cons_of_mem _ hx))
    simp only [fees,capacity,Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right w hcap) hs

theorem log_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    Real.log 2 = Real.log (1+1/(2:ℝ)^n.factorization 2) +
      ∑ p ∈ oddSupport n, Real.log (1+1/(p:ℝ)^n.factorization p) := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      Balance.two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have nz (p) (hp : p ∈ n.primeFactors) : ((p:ℝ)^n.factorization p) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (nz p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE,hN,mul_div_assoc,div_self (Nat.cast_ne_zero.mpr hn),mul_one]
  apply_fun Real.log at key
  rw [Real.log_prod (fun p _ ↦ by positivity), ← Finset.add_sum_erase _ _ h2pf] at key
  exact key.symm

end NoThreeCount

namespace NoThreeCount

structure Valid (n : ℕ) (c : Table) : Prop where
  blocked : ∀ p ∈ c.blocked, n.factorization p ≠ 1
  fourth : ∀ p ∈ c.fourth, p ∈ n.primeFactors → 4 ≤ n.factorization p
  rates : ∀ r ∈ c.rates, r.1.Prime ∧ r.1 ≠ 2 ∧ n.factorization r.1 ≤ r.2.1

def flat (c : Table) (n p : ℕ) :=
  if n.factorization p = 1 then upper c.cut + fees p c.rates else 0

theorem log_inv_mono {p z : ℕ} (hz : 0 < z) (le : z ≤ p) :
    (scale:ℝ)*Real.log (1+1/(p:ℝ)) ≤ logCost z := by
  have inv := one_div_le_one_div_of_le (by exact_mod_cast hz : (0:ℝ) < z)
    (by exact_mod_cast le : (z:ℝ) ≤ p)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)).trans
    (logCost_spec hz)

theorem log_loose {m : ℕ} (hm : 0 < m) :
    (scale:ℝ)*Real.log (1+1/(m:ℝ)) ≤ (scale:ℝ)/(m:ℝ) := by
  have h0 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+1/(m:ℝ) by positivity)
  rw [add_sub_cancel_left] at h0
  simpa only [← div_eq_mul_one_div] using mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ scale by positivity)

theorem point_bound {c : Table} {n p : ℕ} (v : Valid n c)
    (hmem : p ∈ n.primeFactors) (hp : 5 ≤ p) (hmod : n.factorization p = 1 → p%3=1)
    (hX : 2 ≤ c.cut) :
    (scale:ℝ)*Real.log (1+1/(p:ℝ)^n.factorization p) ≤
      (if p < c.cut then (c.cost p:ℝ) else 0) + (flat c n p:ℝ) +
        (if c.cut ≤ p then (scale:ℝ)/(p:ℝ)^2 else 0) := by
  let e := n.factorization p
  have he := Balance.fact_pos hmem
  have pp := Nat.prime_of_mem_primeFactors hmem
  have ppos : 0 < p := by omega
  by_cases low : p < c.cut
  · simp only [if_pos low,if_neg (not_le_of_gt low),add_zero]
    by_cases se : n.factorization p = 1
    · have notblocked : p ∉ c.blocked := fun hb ↦ v.blocked p hb se
      have price : logCost p ≤ c.cost p+flat c n p := by
        simp only [Table.cost,if_pos (And.intro hp (candidate_prime pp)),if_pos (And.intro (hmod se) notblocked),flat,if_pos se]
        omega
      rw [se,pow_one]
      exact (logCost_spec ppos).trans (by exact_mod_cast price)
    · have e2 : 2 ≤ n.factorization p := by omega
      let y := if p ∈ c.fourth then p^4 else p^2
      have yp : 0 < y := by dsimp [y]; split <;> positivity
      have yp_le : y ≤ p^n.factorization p := by
        dsimp [y]
        split
        next yes => exact Nat.pow_le_pow_right ppos (v.fourth p yes hmem)
        next _ => exact Nat.pow_le_pow_right ppos e2
      have price : logCost y ≤ c.cost p := by
        unfold Table.cost
        simp only [if_pos (And.intro hp (candidate_prime pp))]
        split
        · exact le_max_left _ _
        · exact le_rfl
      have small := log_inv_mono yp yp_le
      push_cast at small
      have bound : (logCost y:ℝ) ≤ (c.cost p:ℝ) := by exact_mod_cast price
      exact small.trans (bound.trans (le_add_of_nonneg_right (by positivity)))
  · have large := Nat.le_of_not_gt low
    simp only [if_neg low,if_pos large,zero_add]
    have small := log_loose (pow_pos ppos (n.factorization p))
    push_cast at small
    by_cases se : n.factorization p = 1
    · rw [se,pow_one] at small ⊢
      have rat := div_le_div_of_nonneg_left (show (0:ℝ) ≤ scale by positivity)
        (show (0:ℝ) < c.cut by exact_mod_cast (by omega : 0 < c.cut))
        (by exact_mod_cast large : (c.cut:ℝ) ≤ p)
      have u := upper_spec (y := c.cut) (by omega)
      simp only [flat,if_pos se,Nat.cast_add]
      linarith [show (0:ℝ) ≤ (scale:ℝ)/(p:ℝ)^2 by positivity,
        show (0:ℝ) ≤ fees p c.rates by positivity]
    · have big : p^2 ≤ p^n.factorization p := Nat.pow_le_pow_right ppos (by omega)
      have rat := div_le_div_of_nonneg_left (show (0:ℝ) ≤ scale by positivity)
        (show (0:ℝ) < (p:ℝ)^2 by positivity) (by exact_mod_cast big : (p:ℝ)^2 ≤ (p:ℝ)^n.factorization p)
      simp only [flat,if_neg se,Nat.cast_zero,zero_add]
      exact small.trans rat

end NoThreeCount

namespace NoThreeCount

theorem aggregate {c : Table} {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (valid : Valid n c)
    (h3 : ¬ 3 ∣ n) (mod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p=1 → p%3=1)
    (cut : 2 ≤ c.cut) :
    ∑ p ∈ oddSupport n, (scale:ℝ)*Real.log (1+1/(p:ℝ)^n.factorization p) ≤
      (block c.cost 0 c.depth:ℝ) + ((simples n).card * upper c.cut + capacity c.rates : ℕ) +
        (upper (c.cut-1):ℝ) := by
  let O := oddSupport n
  have per (p) (hp : p ∈ O) := by
    have mem := Finset.mem_of_mem_erase hp
    have prm := Nat.prime_of_mem_primeFactors mem
    have odd := Finset.ne_of_mem_erase hp
    have neq : p ≠ 3 := fun eq ↦ h3 (eq ▸ Nat.dvd_of_mem_primeFactors mem)
    have min5 : 5 ≤ p := by
      by_contra! lt
      interval_cases p <;> norm_num at *
    exact point_bound valid mem min5 (mod3 p mem odd) cut
  have all := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib] at all
  have low : (∑ p ∈ O, if p < c.cut then (c.cost p:ℝ) else 0) ≤ block c.cost 0 c.depth := by
    rw [← Finset.sum_filter, block_spec]
    simp only [Nat.zero_add]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro _ _ _
      positivity
  have payment : ∑ p ∈ O, flat c n p = (simples n).card * upper c.cut + ∑ p ∈ simples n, fees p c.rates := by
    simp only [flat,← Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    rfl
  have flatbound : ∑ p ∈ O, (flat c n p:ℝ) ≤
      ((simples n).card * upper c.cut + capacity c.rates : ℕ) := by
    exact_mod_cast (payment.le.trans (Nat.add_le_add_left (sum_fees h c.rates valid.rates) _))
  have tail : (∑ p ∈ O, if c.cut ≤ p then (scale:ℝ)/(p:ℝ)^2 else 0) ≤ upper (c.cut-1) := by
    rw [← Finset.sum_filter]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    have total := invSq_tail (O.filter (fun p ↦ c.cut ≤ p)) c.cut cut (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    simp only [one_div] at total
    have ub := upper_spec (y := c.cut-1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ c.cut),Nat.cast_one] at ub
    exact (mul_le_mul_of_nonneg_left total (by positivity)).trans (by simpa [div_eq_mul_inv] using ub)
  exact all.trans (add_le_add (add_le_add low flatbound) tail)

theorem certify {c : Table} {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (v : Valid n c)
    (h3 : ¬ 3 ∣ n) (mod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p=1 → p%3=1)
    (cut : 2 ≤ c.cut) (ha : a ≤ n.factorization 2) (budget : c.budget a K ≤ 693147180300) :
    K < (simples n).card := by
  by_contra! hc
  have bound := aggregate h v h3 mod3 cut
  have oddlog := log_balance h
  have identity := congrArg (fun x : ℝ ↦ (scale:ℝ)*x) oddlog
  rw [mul_add,Finset.mul_sum] at identity
  have t := log_loose (pow_pos (by decide : 0 < 2) (n.factorization 2))
  push_cast at t
  have expo : (2:ℝ)^a ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha
  have inv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ scale by positivity) (show (0:ℝ) < 2^a by positivity) expo
  have fee := upper_spec (y := 2^a) (by positivity)
  push_cast at fee
  have hc' := Nat.mul_le_mul_right (upper c.cut) hc
  unfold Table.budget at budget
  have ib : (scale:ℝ)*Real.log 2 ≤ 693147180300 := by
    push_cast at bound
    have b : ((upper (2^a) + upper (c.cut-1) + block c.cost 0 c.depth + K * upper c.cut + capacity c.rates : ℕ) : ℝ)
 ≤ 693147180300 := by exact_mod_cast budget
    have cmp : ((simples n).card:ℝ)*upper c.cut ≤ (K:ℝ)*upper c.cut := by exact_mod_cast hc'
    push_cast at b
    linarith
  norm_num [scale] at ib
  linarith [Real.log_two_gt_d9]

end NoThreeCount

namespace NoThreeCount
open Balance (prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open Balance (fact2_eq)

theorem repeated_spec {n : ℕ} (hn : n≠0) :
    ∀ p, p ∈ (n.primeFactors.filter (fun p ↦ p≠2 ∧ p^2 ∣ n)) ↔
      p.Prime ∧ p≠2 ∧ p^2 ∣ n := by
  intro p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨mem,ne,sq⟩
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne,sq⟩
  · rintro ⟨hp,ne,sq⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn⟩,ne,sq⟩

theorem count_le_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (simples n).card ≤ n.factorization 2+1 := by
  have all := Balance.card_odd_primeFactors_le h
  rw [Finset.filter_ne', ← fact2_eq] at all
  exact (Finset.card_filter_le ..).trans all

end NoThreeCount

namespace NoThreeCount

/-- A single segmented sieve is shared by every capacity calculation. -/
def pool (lo : ℕ) : ℕ → List ℕ
  | 0 => if 5 ≤ lo ∧ candidate lo = true then [lo] else []
  | k+1 => pool lo k ++ pool (lo+2^k) k

def Table.weight (c : Table) (p : ℕ) : ℕ :=
  let rep := logCost (if p ∈ c.fourth then p^4 else p^2)
  if p%3=1 ∧ p ∉ c.blocked then
    max rep (logCost p - (upper c.cut + fees p c.rates))
  else rep

theorem block_pool (c : Table) (lo k : ℕ) :
    block c.cost lo k = ((pool lo k).map c.weight).sum := by
  induction k generalizing lo with
  | zero =>
    by_cases p : 5 ≤ lo ∧ candidate lo = true <;> simp [block,pool,Table.cost,Table.weight,p]
  | succ k ih =>
    rw [block, pool, List.map_append,List.sum_append,ih,ih]

end NoThreeCount
