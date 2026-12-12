import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Factorial

/-!
# An integer weight for a prime and its successor

The last theorem only assumes two product divisibilities and at least 2,000
primes congruent to 1 modulo 6. See Proof.md for the argument and
arithmetic.py for a separate reproduction of all 16 numerical checks.

SPDX-License-Identifier: Apache-2.0
Samir Kahvedzic with OpenAI Codex.
-/

namespace UnitarySize
open Finset

private def P : ℕ := 106799349783510324633088196370154963001649294985563231205816767298822135097700082617263814630462281610668318462376243299771362029792038518622755267843677086440779983634954128409675690
private def H : ℕ := 144408382978585918228290340014106104569339694047690798411817358926243767573868781755689311
private def M : ℕ := 16263528285601919626211279673316949153266131880026376201364586154834618390207824494840389598845679313973163348717258887513828753486075594141192780501149588062666575884140440841692369728878059759766639842059266549087741025350994318298264603409647673141290186541035654359883923796627141973281065999996844779537165536337757644709865907012630275405293614482889044855868344765519333554372208507681099785334964326400000000
private def T : ℕ := 786432

-- Keep the part of the successor supported by the fixed small prime powers.
private def smooth (q : ℕ) := (q+1).gcd M

private def extra (q : ℕ) :=
  let d := (q+1) / smooth q
  if 1 < d ∧ d < 444*444 ∧ d.gcd P = 1 then d else 1

-- A tagged prime could occur among the input primes. Its contribution needs a correction.
private def tag (q : ℕ) := if extra q % 6 = 1 then extra q else 1
private def fixed (q : ℕ) := smooth q * (if extra q % 6 = 1 then 1 else extra q)
private def base (q : ℕ) := q * fixed q
private def boost (q : ℕ) := min q (max 1 (base q / T))
private def W (q : ℕ) := min T (base q) * boost (tag q)
private def good (q : ℕ) : Bool :=
  decide (1 < q ∧ (if q ≤ 443 then q.minFac = q else q.gcd P = 1) ∧ W q < T)

/-- Balanced multiplication and counting over the indices in [l, l + 2^k). -/
private def block (l : ℕ) : ℕ → ℕ × ℕ
  | 0 => let q := 6*l+1; if good q then (W q, 1) else (1, 0)
  | k+1 =>
    let a := block l k
    let b := block (l + 2^k) k
    (a.1 * b.1, a.2 + b.2)
private theorem combine (j : ℕ) {l r k a b c d : ℕ} (x : block l k = (a,b))
    (y : block r k = (c,d)) (e : r = l + 2^k) (e' : j = k + 1) :
    block l j = (a*c,b+d) := by
  subst j r
  rw [block, x, y]

private theorem cert0 : block 0 12 = (3087425999978308094707458388631028904822003780191644323480830593731821850845997517455323772289431944134046720578163776252622271880725945339771788847207947998899824493474131431052543183249068702205310380364223656788742979329925405786981524361183004010698227306454364919253024299656309241955733990908025835831961089232733537510165015519110401191095528771998912269114310752364404158403097649234384323167090798728580797544052722257071674505710123966911113082427986348306939861590642211976280313548718172384264121585563089451870008543187773028768468022996834294531002973487658924763276033265329994029860979943532465726551304216750803373496062658131996607798082965339558193628615928862384089820227782533603370571570522355091959101212873155041283067005015450858905929737136142854384184264831586413806464447848146858974886156577289357588107006651207122602975760257465560889980940123741529518990393534450731770984888742660146910033164269156210575138959750664266528182160034155302880591068495488609380134879558991974008740513383499026248661361414055521272004362288483990179853011429165700912095988308454890673925160103790078411256160234853174132123917377751561986720703467214687186395551772088350538520858376044144393233475159315722586900686522637326567233394124636609487802920864822169436940713211421270045414541430628953861753746411498025917397624194863794882148443497194049744404480000000000000000000000000000000000000000000000000000000000000, 289) := by decide +kernel
private theorem cert1 : block 4096 12 = (411725974142633722323393244791468206344237299621928010704132380297925373662391343225552826774113792156845583182706322611254069305432452628599219324850943554791865917787276116175427388433143692724776736918800103375885038142327513458143215562367599276039225234274267232008052740690795601423362711003497804527580705980416000, 63) := by decide +kernel
private theorem cert2 : block 8192 12 = (27228023757470007541364210707694502917016665970430405287668245047454483242338755424973039824430565314067683762168595079542178076085453049754081197888340747993331245886384737451084328684752519250224240749722354853577984958825545507382406854459819661288581388627345408, 51) := by decide +kernel
private theorem cert3 : block 12288 12 = (164308470087549609273772698538002901085431893386019998609844502137349295285500455178580558809936424604903840546271368410298004720666139672583687626853912385733558655708557270828701611260109655144656146894386324428509480092819073301898371220259367526832378216448, 48) := by decide +kernel
private theorem cert4 : block 16384 12 = (17116579911754545638364743710263076975171287169345839349092953758863801500845467264420747016890951176955775666250476063419013240559106487504817306899291933056917445157450993555825325171180582648809104041419210752, 39) := by decide +kernel
private theorem cert5 : block 20480 12 = (114121695777346477969104297785109941681909446589331325870968275138001746626962855937098098580647279258386106735907239259446048627684792190511764374150091999818993171955712, 31) := by decide +kernel
private theorem cert6 : block 24576 12 = (84637048098787488095139816086373175662286244568933837478814991752273211179008, 14) := by decide +kernel
private theorem cert7 : block 28672 12 = (170054787026981882818787293860931239691341369792162365015162418147872362756577789515362731245799315717330657339308782758352843267126769520299999232, 26) := by decide +kernel
private theorem cert8 : block 32768 12 = (9735841719016853306401440917738245448187500780603639500838964172244697952390139589288534767567791197883745536984481792, 21) := by decide +kernel
private theorem cert9 : block 36864 12 = (2284217953733218035896940960432596194711785923280756558346444426753297662179327799433938714361856, 17) := by decide +kernel
private theorem cert10 : block 40960 12 = (6160997275038599325150268667342109348528454756520958017903544023958072249846623904294951290626092826624, 18) := by decide +kernel
private theorem cert11 : block 45056 12 = (110694296921681231316738874706578147273933821767330965862043860200045716985216955249157013504, 16) := by decide +kernel
private theorem cert12 : block 49152 12 = (1144145505687118590089525444028941379520693856873947492683030447529526337101185024, 14) := by decide +kernel
private theorem cert13 : block 53248 12 = (10739604418687668004013172954507809218804680839917636541141755904, 11) := by decide +kernel
private theorem cert14 : block 57344 12 = (98175629171553057164335738565714253247616, 7) := by decide +kernel
private theorem cert15 : block 61440 12 = (6667797904707494913465347335778981687456941822649461698471844578425399513312545664495625665451169753071616, 18) := by decide +kernel

private theorem check : (block 0 16).2 = 683 ∧ 2 * H * 10^11261 < (block 0 16).1 * T^1317 := by
  have h := (combine 16 (combine 15 (combine 14 (combine 13 cert0 cert1 rfl rfl) (combine 13 cert2 cert3 rfl rfl) rfl rfl) (combine 14 (combine 13 cert4 cert5 rfl rfl) (combine 13 cert6 cert7 rfl rfl) rfl rfl) rfl rfl) (combine 15 (combine 14 (combine 13 cert8 cert9 rfl rfl) (combine 13 cert10 cert11 rfl rfl) rfl rfl) (combine 14 (combine 13 cert12 cert13 rfl rfl) (combine 13 cert14 cert15 rfl rfl) rfl rfl) rfl rfl) rfl rfl)
  rw [h]
  decide +kernel

private def candidates (l k : ℕ) : Finset ℕ :=
  ((Ico l (l + 2^k)).image (fun i ↦ 6*i+1)).filter (fun q ↦ good q)

private theorem block_spec (l k : ℕ) :
    block l k = ((∏ q ∈ candidates l k, W q), (candidates l k).card) := by
  induction k generalizing l with
  | zero =>
    have sing : Ico l (l+1) = {l} := by
      ext i
      rw [mem_Ico, mem_singleton]
      omega
    by_cases h : good (6*l+1) = true <;>
      simp [block, candidates, sing, filter_singleton, h]
  | succ k ih =>
    have union : candidates l (k+1) = candidates l k ∪ candidates (l + 2^k) k := by
      have split : Ico l (l + 2^(k+1)) = Ico l (l + 2^k) ∪ Ico (l + 2^k) (l + 2^k + 2^k) := by
        rw [Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
        rw [pow_succ]
        congr 1
        omega
      simp only [candidates, split, image_union, filter_union]
    have disj : Disjoint (candidates l k) (candidates (l + 2^k) k) := by
      rw [disjoint_left]
      intro q h₁ h₂
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp h₁).1
      obtain ⟨j, hj, hj'⟩ := mem_image.mp (mem_filter.mp h₂).1
      rw [mem_Ico] at hi hj
      omega
    rw [union, prod_union disj, card_union_of_disjoint disj, block, ih, ih]

/-- Every admissible prime omitted from the calculation has weight at least T. -/
private theorem occurs {q : ℕ} (hp : Nat.Prime q) (hmod : q % 6 = 1) (hw : W q < T) :
    q ∈ candidates 0 16 := by
  have tags : 1 ≤ tag q := by
    unfold tag extra
    dsimp only
    split_ifs <;> omega
  have two : 2 ∣ smooth q := Nat.dvd_gcd (by omega) (by decide +kernel)
  have lower : 2 ≤ smooth q :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos q)) two
  have ef : 1 ≤ extra q := by
    unfold extra
    dsimp only
    split <;> omega
  have f : 2 ≤ fixed q := by
    unfold fixed
    split
    · simpa using lower
    · exact lower.trans (Nat.le_mul_of_pos_right _ ef)
  have ub : min T (base q) < T :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (le_min tags (le_max_left 1 (base (tag q) / T)))) hw
  have b : base q < T := by omega
  have upper : q * 2 < 786432 := (Nat.mul_le_mul_left q f).trans_lt b
  refine mem_filter.mpr ⟨mem_image.mpr ⟨q/6, mem_Ico.mpr ?_, by omega⟩, ?_⟩
  · change 0 ≤ q/6 ∧ q/6 < 65536
    omega
  · refine decide_eq_true ⟨hp.one_lt, ?_, hw⟩
    split
    · exact hp.minFac_eq
    next h =>
      exact hp.coprime_iff_not_dvd.mpr fun d ↦
        h (hp.dvd_factorial.mp (d.trans (show P ∣ Nat.factorial 443 by decide +kernel)))

private theorem split_prod (S R : Finset ℕ) :
    (∏ q ∈ S, W q) = (∏ q ∈ S \ R, W q) * (∏ q ∈ S ∩ R, W q) := by
  rw [← prod_union (disjoint_sdiff_inter S R), sdiff_union_inter]

/-- There are 683 entries in the sieve. Each absent entry can be replaced
by a prime of weight at least T, with at least 1317 more such primes left over. -/
private theorem weight_lower (Q : Finset ℕ) (hp : ∀ q ∈ Q, Nat.Prime q)
    (hmod : ∀ q ∈ Q, q % 6 = 1) (hm : 2000 ≤ Q.card) :
    2 * H * 10^11261 < ∏ q ∈ Q, W q := by
  let F := candidates 0 16
  have num : F.card = 683 ∧ 2 * H * 10^11261 < (∏ q ∈ F, W q) * T^1317 := by
    have h := check
    simp only [block_spec] at h
    exact h
  have lost : (∏ q ∈ F \ Q, W q) ≤ T^(F \ Q).card := by
    rw [← prod_const]
    refine prod_le_prod' fun q hq ↦ ?_
    have h : good q = true := (mem_filter.mp (mem_sdiff.mp hq).1).2
    unfold good at h
    exact (of_decide_eq_true h).2.2.le
  have gain : T^(Q \ F).card ≤ (∏ q ∈ Q \ F, W q) := by
    rw [← prod_const]
    refine prod_le_prod' fun q hq ↦ ?_
    obtain ⟨hq, hF⟩ := mem_sdiff.mp hq
    exact le_of_not_gt fun hw ↦ hF (occurs (hp q hq) (hmod q hq) hw)
  have count : (F \ Q).card + 1317 ≤ (Q \ F).card := by
    have h₁ := card_sdiff_add_card_inter F Q
    have h₂ := card_sdiff_add_card_inter Q F
    rw [inter_comm Q F] at h₂
    omega
  refine num.2.trans_le ?_
  rw [split_prod F Q, split_prod Q F, inter_comm Q F, mul_right_comm]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ T^(F \ Q).card * T^1317 := Nat.mul_le_mul_right _ lost
    _ = T^((F \ Q).card + 1317) := (pow_add _ _ _).symm
    _ ≤ T^(Q \ F).card := Nat.pow_le_pow_right (by decide) count
    _ ≤ _ := gain

private theorem small {p : ℕ} (hp : Nat.Prime p) (h : p ≤ 443) :
    p ∣ P ∧ (p % 6 = 1 → p ∣ H) := by
  have checkSmall : ∀ i : Fin 444, 1 < i.val → i.val.minFac = i.val →
      i.val ∣ P ∧ (i.val % 6 = 1 → i.val ∣ H) := by decide +kernel
  exact checkSmall ⟨p, by omega⟩ hp.one_lt hp.minFac_eq

private theorem residue (q : ℕ) : extra q = 1 ∨ Nat.Prime (extra q) := by
  unfold extra
  dsimp only
  split
  next h =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    right
    refine Nat.prime_def_le_sqrt.mpr ⟨h₁, ?_⟩
    intro m hm hm' hd
    have low := Nat.sqrt_lt.mpr h₂
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hmp := Nat.le_of_dvd (by omega : 0 < m) d
    have smallp := (small hp (by omega)).1
    have bad : p ∣ 1 := h₃ ▸ Nat.dvd_gcd (d.trans hd) smallp
    exact hp.not_dvd_one bad
  · exact Or.inl rfl

private theorem pay_dvd (q : ℕ) : fixed q * tag q ∣ q+1 := by
  have h : smooth q * extra q ∣ q+1 := by
    unfold extra
    dsimp only
    split
    · rw [Nat.mul_div_cancel' (show smooth q ∣ q+1 from Nat.gcd_dvd_left _ _)]
    · rw [mul_one]
      exact Nat.gcd_dvd_left _ _
  unfold fixed tag
  split <;> simpa using h

private theorem enters {p q : ℕ} (hp : Nat.Prime p) (hm : p % 6 = 1)
    (hd : p ∣ fixed q * tag q) : p ∣ H ∨ tag q = p := by
  have has : p ∣ smooth q → p ∣ H := by
    intro d
    have dM := d.trans (Nat.gcd_dvd_right (q+1) M)
    have fact := hp.dvd_of_dvd_pow (dM.trans (show M ∣ (Nat.factorial 443)^2 by decide +kernel))
    exact (small hp (hp.dvd_factorial.mp fact)).2 hm
  have h : p ∣ smooth q * extra q := by
    unfold fixed tag at hd
    split at hd <;> simpa using hd
  rcases hp.dvd_mul.mp h with hs | he
  · exact Or.inl (has hs)
  · rcases residue q with hq | hq
    · exact (hp.not_dvd_one (hq ▸ he)).elim
    · have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp he
      right
      simp [tag, ← eq, hm]

/-- Every distinct label in E costs only a single copy of the label. -/
-- Select one preimage per overlapping prime so it is only charged once.
private theorem replace (Q E : Finset ℕ) (sub : E ⊆ Q.image tag) :
    (∏ q ∈ Q, boost (tag q)) * (∏ p ∈ E, p) ≤
    (∏ q ∈ Q, tag q) * (∏ p ∈ E, boost p) := by
  induction Q using Finset.induction_on generalizing E with
  | empty =>
    have : E = ∅ := by simpa using sub
    simp [this]
  | @insert q Q hq ih =>
    rw [image_insert] at sub
    rw [prod_insert hq, prod_insert hq]
    by_cases h : tag q ∈ E
    · have less : E.erase (tag q) ⊆ Q.image tag := by
        intro p hp
        obtain ⟨ne, mem⟩ := mem_erase.mp hp
        exact (mem_insert.mp (sub mem)).resolve_left ne
      rw [← mul_prod_erase E (fun p ↦ p) h, ← mul_prod_erase E boost h]
      have h' := Nat.mul_le_mul_left (boost (tag q) * tag q) (ih _ less)
      simpa only [mul_assoc, mul_comm, mul_left_comm] using h'
    · have less : E ⊆ Q.image tag := by
        intro p hp
        exact (mem_insert.mp (sub hp)).resolve_left (fun eq ↦ h (eq ▸ hp))
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_le_mul (min_le_left _ _) (ih _ less)

private theorem total_boost (Q E : Finset ℕ) (sub : E ⊆ Q) :
    (∏ q ∈ Q, min T (base q)) * (∏ p ∈ E, boost p) ≤ ∏ q ∈ Q, base q := by
  let c (p : ℕ) := max 1 (base p / T)
  have bd : (∏ p ∈ E, boost p) ≤ (∏ q ∈ Q, c q) :=
    (prod_le_prod' (s := E) (g := c) (fun p _ ↦ show boost p ≤ c p from min_le_right _ _)).trans
      (prod_le_prod_of_subset_of_one_le' sub (fun _ _ _ ↦ le_max_left _ _))
  refine (Nat.mul_le_mul_left _ bd).trans ?_
  rw [← prod_mul_distrib]
  refine prod_le_prod' fun q hq ↦ ?_
  unfold c
  rcases le_total 1 (base q / T) with h | h
  · rw [max_eq_right h]
    exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  · rw [max_eq_left h, mul_one]
    exact min_le_right _ _

private theorem total_weight (Q E : Finset ℕ) (sub : E ⊆ Q) (img : E ⊆ Q.image tag) :
    (∏ q ∈ Q, W q) * (∏ p ∈ E, p) ≤
    (∏ q ∈ Q, q) * (∏ q ∈ Q, fixed q * tag q) := by
  unfold W
  rw [prod_mul_distrib, mul_assoc]
  refine (Nat.mul_le_mul_left _ (replace Q E img)).trans ?_
  have h := Nat.mul_le_mul_right (∏ q ∈ Q, tag q) (total_boost Q E sub)
  unfold base at h ⊢
  simp only [prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm] at h ⊢
  exact h

private theorem weight_upper {n : ℕ} (Q : Finset ℕ) (hpos : 0 < n)
    (hp : ∀ q ∈ Q, Nat.Prime q) (hmod : ∀ q ∈ Q, q % 6 = 1)
    (hA : (∏ q ∈ Q, q) ∣ n) (hB : (∏ q ∈ Q, (q + 1)) ∣ 2 * n) :
    (∏ q ∈ Q, W q) ≤ 2 * H * n := by
  let A := ∏ q ∈ Q, q
  let B := ∏ q ∈ Q, fixed q * tag q
  let E := Q ∩ Q.image tag
  let D := ∏ p ∈ E, p
  have posD : 0 < D := prod_pos fun p h ↦ (hp p (mem_inter.mp h).1).pos
  have sf : Squarefree A := by
    refine squarefree_prod_of_pairwise_isCoprime ?_ fun q hq ↦ (hp q hq).prime.squarefree
    intro p hp' q hq ne
    change IsRelPrime p q
    intro d dp dq
    have cop : p.gcd q = 1 := (Nat.coprime_primes (hp p hp') (hp q hq)).mpr ne
    exact isUnit_of_dvd_one (cop ▸ Nat.dvd_gcd dp dq)
  have hB₁ : B ∣ 2 * n :=
    (prod_dvd_prod_of_dvd _ _ fun q _ ↦ pay_dvd q).trans hB
  have sf' : Squarefree (A.gcd B) := sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have posH : 0 < H := by decide
  have overlap : A.gcd B ∣ H * D := by
    have nz := (Nat.mul_pos posH posD).ne'
    rw [← Nat.prod_primeFactors_of_squarefree sf', Nat.prod_primeFactors_dvd_iff nz]
    intro p h
    obtain ⟨pr, d, _⟩ := Nat.mem_primeFactors.mp h
    have da := d.trans (Nat.gcd_dvd_left A B)
    have db := d.trans (Nat.gcd_dvd_right A B)
    obtain ⟨a, ha, pa⟩ := (pr.prime.dvd_finsetProd_iff _).mp da
    have mem : p ∈ Q := ((Nat.prime_dvd_prime_iff_eq pr (hp a ha)).mp pa).symm ▸ ha
    obtain ⟨b, hb, pb⟩ := (pr.prime.dvd_finsetProd_iff _).mp db
    refine Nat.mem_primeFactors.mpr ⟨pr, pr.dvd_mul.mpr ?_, nz⟩
    rcases enters pr (hmod p mem) pb with hH | eq
    · exact Or.inl hH
    · exact Or.inr (dvd_prod_of_mem (fun p ↦ p) (show p ∈ E from
        mem_inter.mpr ⟨mem, mem_image.mpr ⟨b, hb, eq⟩⟩))
  have union : A.lcm B ∣ 2 * n := Nat.lcm_dvd (hA.trans (Nat.dvd_mul_left _ _)) hB₁
  apply Nat.le_of_mul_le_mul_right _ posD
  refine (total_weight Q E inter_subset_left inter_subset_right).trans ?_
  change A * B ≤ 2 * H * n * D
  rw [← Nat.gcd_mul_lcm, show 2 * H * n * D = H * D * (2 * n) by ac_rfl]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos posH posD) (Nat.mul_pos (by decide) hpos))
    (mul_dvd_mul overlap union)

/-- Weighted product bound for a finite set of primes with controlled successors. -/
theorem size {n : ℕ} (Q : Finset ℕ) (hpos : 0 < n) (hp : ∀ q ∈ Q, Nat.Prime q)
    (hmod : ∀ q ∈ Q, q % 6 = 1) (hm : 2000 ≤ Q.card)
    (hA : (∏ q ∈ Q, q) ∣ n) (hB : (∏ q ∈ Q, (q + 1)) ∣ 2 * n) : 10^11261 < n :=
  Nat.lt_of_mul_lt_mul_left ((weight_lower Q hp hmod hm).trans_le
    (weight_upper Q hpos hp hmod hA hB))

end UnitarySize
