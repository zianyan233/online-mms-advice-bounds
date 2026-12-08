import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# End-to-End Formalization: Online Maximin Share Bounds with Advice
-/

namespace OnlineMMS

/-! ## Section 1: Core Definitions, MMS Benchmarks, and Deletion Lemma -/

abbrev Valuation (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Allocation (k m : ℕ) := Fin m → Fin k

def bundle {k m : ℕ} (A : Allocation k m) (j : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun e => A e = j

def bundleValue {n k m : ℕ} (v : Valuation n m) (i : Fin n)
    (A : Allocation k m) (j : Fin k) : ℝ :=
  ∑ e ∈ bundle A j, v i e

noncomputable def goodsMMS {n m : ℕ} (v : Valuation n m) (i : Fin n) : ℝ :=
  ⨆ A : Allocation n m, ⨅ j : Fin n, bundleValue v i A j

noncomputable def choresMMS {n m : ℕ} (v : Valuation n m) (i : Fin n) : ℝ :=
  ⨅ A : Allocation n m, ⨆ j : Fin n, bundleValue v i A j

def isGoodsAlphaMMS {n m : ℕ} (v : Valuation n m) (a : ℝ) (A : Allocation n m) : Prop :=
  ∀ i, a * goodsMMS v i ≤ bundleValue v i A i

def isChoresBetaMMS {n m : ℕ} (v : Valuation n m) (b : ℝ) (A : Allocation n m) : Prop :=
  ∀ i, bundleValue v i A i ≤ b * choresMMS v i

theorem sum_bundles {k m : ℕ} {R : Type*} [AddCommMonoid R] (w : Fin m → R)
    (A : Allocation k m) : ∑ j, ∑ e ∈ bundle A j, w e = ∑ e, w e := by
  simp only [bundle, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem bundleValue_nonneg {n k m : ℕ} (v : Valuation n m) (hv : ∀ i e, 0 ≤ v i e)
    (i : Fin n) (A : Allocation k m) (j : Fin k) : 0 ≤ bundleValue v i A j :=
  Finset.sum_nonneg fun e _ => hv i e

theorem goodsMMS_ge_of_partition {n m : ℕ} (v : Valuation n m) (i : Fin n)
    (P : Allocation n m) (u : ℝ) (h : ∀ j, u ≤ bundleValue v i P j) :
    u ≤ goodsMMS v i := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold goodsMMS
  exact (le_ciInf h).trans (le_ciSup (f := fun A : Allocation n m => ⨅ j, bundleValue v i A j)
    (Finite.bddAbove_range _) P)

theorem goodsMMS_le_of_bound {n m : ℕ} (v : Valuation n m) (i : Fin n)
    (u : ℝ) (h : ∀ P : Allocation n m, ∃ j, bundleValue v i P j ≤ u) :
    goodsMMS v i ≤ u := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold goodsMMS
  apply ciSup_le
  intro P
  obtain ⟨j, hj⟩ := h P
  exact (ciInf_le (Finite.bddBelow_range _) j).trans hj

theorem choresMMS_le_of_partition {n m : ℕ} (v : Valuation n m) (i : Fin n)
    (P : Allocation n m) (u : ℝ) (h : ∀ j, bundleValue v i P j ≤ u) :
    choresMMS v i ≤ u := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold choresMMS
  exact (ciInf_le (Finite.bddBelow_range _) P).trans (ciSup_le h)

theorem equipartition_mms {n m : ℕ} (v : Valuation n m) (i : Fin n)
    (P : Allocation n m) (u : ℝ) (h : ∀ j, bundleValue v i P j = u) :
    goodsMMS v i = u ∧ choresMMS v i = u := by
  have : Nonempty (Fin n) := ⟨i⟩
  have total (A : Allocation n m) :
      ∑ j, bundleValue v i A j = ∑ _ : Fin n, u := by
    calc
      _ = ∑ e, v i e := sum_bundles _ _
      _ = ∑ j, bundleValue v i P j := (sum_bundles _ _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => h j
  constructor
  · apply le_antisymm
    · apply ciSup_le
      intro A
      by_contra! hlt
      have hh (j : Fin n) : u < bundleValue v i A j :=
        hlt.trans_le (ciInf_le (Finite.bddBelow_range _) j)
      exact (ne_of_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => hh j))) (total A)
    · exact goodsMMS_ge_of_partition v i P u fun j => (h j).ge
  · apply le_antisymm
    · exact choresMMS_le_of_partition v i P u fun j => (h j).le
    · apply le_ciInf
      intro A
      by_contra! hlt
      have hh (j : Fin n) : bundleValue v i A j < u :=
        (le_ciSup (Finite.bddAbove_range _) j).trans_lt hlt
      exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => hh j))) (total A)

theorem goodsMMS_nonneg {n m : ℕ} (v : Valuation n m) (hv : ∀ i e, 0 ≤ v i e) (i : Fin n) :
    0 ≤ goodsMMS v i :=
  goodsMMS_ge_of_partition v i (fun _ => i) 0 fun j => bundleValue_nonneg v hv i _ j

theorem choresMMS_nonneg {n m : ℕ} (v : Valuation n m) (hv : ∀ i e, 0 ≤ v i e) (i : Fin n) :
    0 ≤ choresMMS v i := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold choresMMS
  exact le_ciInf fun A => le_ciSup_of_le (Finite.bddAbove_range _) i (bundleValue_nonneg v hv i A i)

theorem total_ge_n_mul_goodsMMS {n m : ℕ} (v : Valuation n m) (i : Fin n) :
    (n : ℝ) * goodsMMS v i ≤ ∑ e, v i e := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hle : goodsMMS v i ≤ (∑ e, v i e) / n := by
    apply ciSup_le
    intro A
    have hsum : ∑ _ : Fin n, (⨅ j' : Fin n, bundleValue v i A j') ≤ ∑ j : Fin n, bundleValue v i A j :=
      Finset.sum_le_sum fun j _ => ciInf_le (Finite.bddBelow_range _) j
    have htot : ∑ j : Fin n, bundleValue v i A j = ∑ e, v i e := sum_bundles (v i) A
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htot] at hsum
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    exact (le_div_iff₀ hn).mpr (by linarith)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  calc (n : ℝ) * goodsMMS v i ≤ n * ((∑ e, v i e) / n) := by gcongr
    _ = ∑ e, v i e := mul_div_cancel₀ _ hn.ne'

theorem total_le_n_mul_choresMMS {n m : ℕ} (v : Valuation n m) (i : Fin n) :
    ∑ e, v i e ≤ (n : ℝ) * choresMMS v i := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hge : (∑ e, v i e) / n ≤ choresMMS v i := by
    apply le_ciInf
    intro A
    have hsum : ∑ j : Fin n, bundleValue v i A j ≤ ∑ _ : Fin n, (⨆ j' : Fin n, bundleValue v i A j') :=
      Finset.sum_le_sum fun j _ => le_ciSup (Finite.bddAbove_range _) j
    have htot : ∑ j : Fin n, bundleValue v i A j = ∑ e, v i e := sum_bundles (v i) A
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htot] at hsum
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    exact (div_le_iff₀ hn).mpr (by linarith)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  calc ∑ e, v i e = n * ((∑ e, v i e) / n) := (mul_div_cancel₀ _ hn.ne').symm
    _ ≤ (n : ℝ) * choresMMS v i := by gcongr

theorem singleton_le_choresMMS {n m : ℕ} (v : Valuation n m) (hv : ∀ i e, 0 ≤ v i e)
    (i : Fin n) (e : Fin m) : v i e ≤ choresMMS v i := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold choresMMS
  apply le_ciInf
  intro A
  calc v i e ≤ bundleValue v i A (A e) := by
        unfold bundleValue
        exact Finset.single_le_sum (fun x _ => hv i x)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
    _ ≤ ⨆ j, bundleValue v i A j := le_ciSup (Finite.bddAbove_range _) (A e)

/-- Deletion Lemma: removing a set `S` of fewer than `n` goods leaves at least
`(n - S.card) * goodsMMS v i` total value for agent `i`. -/
theorem deletion_lemma {n m : ℕ} (v : Valuation n m) (hv : ∀ i e, 0 ≤ v i e)
    (i : Fin n) (S : Finset (Fin m)) (hS : S.card < n) :
    ((n - S.card : ℕ) : ℝ) * goodsMMS v i ≤ ∑ e ∈ Finset.univ \ S, v i e := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hpos : (0 : ℝ) < (n - S.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS)
  have hle : goodsMMS v i ≤ (∑ e ∈ Finset.univ \ S, v i e) / ((n - S.card : ℕ) : ℝ) := by
    apply ciSup_le
    intro P
    let hit : Finset (Fin n) := S.image P
    let clean : Finset (Fin n) := Finset.univ \ hit
    have hhit_card : hit.card ≤ S.card := Finset.card_image_le
    have hclean_card : n - S.card ≤ clean.card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) hit
      have hinter : (Finset.univ ∩ hit).card = hit.card := by simp
      rw [Finset.card_univ, Fintype.card_fin, hinter] at h1
      change n - S.card ≤ (Finset.univ \ hit).card
      omega
    have hdisj : ∀ j ∈ clean, bundle P j ⊆ Finset.univ \ S := by
      intro j hj e he
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [clean, hit, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
        not_exists, not_and] at hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun heS => hj e heS he⟩
    have hsum_clean :
        (clean.card : ℝ) * (⨅ j, bundleValue v i P j) ≤ ∑ e ∈ Finset.univ \ S, v i e := by
      calc (clean.card : ℝ) * (⨅ j, bundleValue v i P j)
          = ∑ _ ∈ clean, (⨅ j, bundleValue v i P j) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ clean, bundleValue v i P j :=
            Finset.sum_le_sum fun j _ => ciInf_le (Finite.bddBelow_range _) j
        _ = ∑ j ∈ clean, ∑ e ∈ bundle P j, v i e := rfl
        _ = ∑ e ∈ clean.biUnion (bundle P), v i e := by
            rw [Finset.sum_biUnion]
            intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro e he₁ he₂
            simp only [bundle, Finset.mem_filter] at he₁ he₂
            exact hne (he₁.2.symm.trans he₂.2)
        _ ≤ ∑ e ∈ Finset.univ \ S, v i e := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro e he
              rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
              exact hdisj j hj hej
            · intro e _ _; exact hv i e
    have hclean_ge : ((n - S.card : ℕ) : ℝ) ≤ clean.card := Nat.cast_le.mpr hclean_card
    have hinf_nonneg : 0 ≤ ⨅ j, bundleValue v i P j :=
      le_ciInf fun j => bundleValue_nonneg v hv i P j
    have h1 : ((n - S.card : ℕ) : ℝ) * (⨅ j, bundleValue v i P j) ≤
        (clean.card : ℝ) * (⨅ j, bundleValue v i P j) :=
      mul_le_mul_of_nonneg_right hclean_ge hinf_nonneg
    exact (le_div_iff₀ hpos).mpr (by linarith)
  calc ((n - S.card : ℕ) : ℝ) * goodsMMS v i
      ≤ ((n - S.card : ℕ) : ℝ) * ((∑ e ∈ Finset.univ \ S, v i e) / ((n - S.card : ℕ) : ℝ)) := by gcongr
    _ = ∑ e ∈ Finset.univ \ S, v i e := mul_div_cancel₀ _ hpos.ne'

theorem deletion_lemma_one_per_opponent {n m : ℕ} (hn : 0 < n) (v : Valuation n m)
    (hv : ∀ i e, 0 ≤ v i e) (i : Fin n) (S : Finset (Fin m)) (hS : S.card ≤ n - 1) :
    goodsMMS v i ≤ ∑ e ∈ Finset.univ \ S, v i e := by
  have hlt : S.card < n := Nat.lt_of_le_of_lt hS (Nat.sub_lt hn Nat.one_pos)
  have h1 : (1 : ℝ) ≤ ((n - S.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hlt
  have hmm : 0 ≤ goodsMMS v i := goodsMMS_nonneg v hv i
  calc goodsMMS v i = 1 * goodsMMS v i := (one_mul _).symm
    _ ≤ ((n - S.card : ℕ) : ℝ) * goodsMMS v i := mul_le_mul_of_nonneg_right h1 hmm
    _ ≤ ∑ e ∈ Finset.univ \ S, v i e := deletion_lemma v hv i S hlt

/-! ## Section 2: Online Allocators, Adaptive Arrival Trees, and Advice Models -/

structure OnlineAllocator (n : ℕ) (Adv : Type*) where
  choose : Adv → (k : ℕ) → (Fin (k + 1) → Fin n → ℝ) → Fin n

def runOnline {n m : ℕ} {Adv : Type*} (alg : OnlineAllocator n Adv) (adv : Adv)
    (v : Valuation n m) : Allocation n m :=
  fun t => alg.choose adv t.1 (fun s i => v i ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) t.2⟩)

inductive ArrivalTree (n : ℕ) where
  | leaf (suffix : List (Fin n → ℝ)) : ArrivalTree n
  | node (col : Fin n → ℝ) (next : Fin n → ArrivalTree n) : ArrivalTree n

def listToVal {n : ℕ} (cols : List (Fin n → ℝ)) : Valuation n cols.length :=
  fun i e => cols[e.1] i

noncomputable def runListOnline {n : ℕ} {Adv : Type*} (alg : OnlineAllocator n Adv) (adv : Adv)
    (prefixCols : List (Fin n → ℝ)) (prefixAssign : List (Fin n)) :
    List (Fin n → ℝ) → List (Fin n → ℝ) × List (Fin n)
  | [] => (prefixCols, prefixAssign)
  | c :: cs =>
    let cols' := prefixCols ++ [c]
    let recChoice := alg.choose adv prefixCols.length (fun s =>
      if h : s.1 < prefixCols.length then prefixCols[s.1]
      else c)
    runListOnline alg adv cols' (prefixAssign ++ [recChoice]) cs

noncomputable def ArrivalTree.runAux {n : ℕ} {Adv : Type*} (alg : OnlineAllocator n Adv) (adv : Adv)
    (prefixCols : List (Fin n → ℝ)) (prefixAssign : List (Fin n)) :
    ArrivalTree n → List (Fin n → ℝ) × List (Fin n)
  | .leaf suffix => runListOnline alg adv prefixCols prefixAssign suffix
  | .node col next =>
    let cols' := prefixCols ++ [col]
    let recChoice := alg.choose adv prefixCols.length (fun s =>
      if h : s.1 < prefixCols.length then prefixCols[s.1]
      else col)
    ArrivalTree.runAux alg adv cols' (prefixAssign ++ [recChoice]) (next recChoice)

noncomputable def ArrivalTree.run {n : ℕ} {Adv : Type*} (T : ArrivalTree n)
    (alg : OnlineAllocator n Adv) (adv : Adv) :
    Σ m : ℕ, Valuation n m × Allocation n m :=
  let res := ArrivalTree.runAux alg adv [] [] T
  ⟨res.1.length, listToVal res.1, fun e => res.2.getD e.1 (alg.choose adv 0 (fun _ _ => 0))⟩

def ArrivalTree.AllValidMMS {n : ℕ} (T : ArrivalTree n) (M : Fin n → ℝ) : Prop :=
  ∀ {Adv : Type*} (alg : OnlineAllocator n Adv) (adv : Adv),
    let ⟨_, v, _⟩ := T.run alg adv
    (∀ i e, 0 ≤ v i e) ∧ (∀ i, goodsMMS v i = M i)

def IntervalAdvice (n : ℕ) (Q : ℝ) {m : ℕ} (v : Valuation n m) (L U : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ L i ∧ L i ≤ goodsMMS v i ∧ goodsMMS v i ≤ U i ∧ U i ≤ Q * L i

structure RandomizedAllocator (n : ℕ) (Adv : Type*) (R : ℕ) where
  probs : Fin R → ℝ
  probs_nonneg : ∀ r, 0 ≤ probs r
  probs_sum_one : ∑ r, probs r = 1
  algs : Fin R → OnlineAllocator n Adv

noncomputable def fullMMSCount {n m : ℕ} (v : Valuation n m) (A : Allocation n m) : ℕ :=
  (Finset.univ.filter fun i : Fin n => goodsMMS v i ≤ bundleValue v i A i).card

noncomputable def expectedFullMMSCount {n m R : ℕ} {Adv : Type*}
    (alg : RandomizedAllocator n Adv R) (adv : Adv) (v : Valuation n m) : ℝ :=
  ∑ r : Fin R, alg.probs r * (fullMMSCount v (runOnline (alg.algs r) adv v) : ℝ)

/-! ## Section 3: Two-Agent Deterministic Goods Upper Bound (`5/8 < 12/19`) -/

section TwoAgentTree

inductive LeafSpec where
  | priv (p00 p01 p10 p11 m0 m1 : ℕ)
  | shared (x0 p0 x1 p1 m0 m1 : ℕ)

inductive HalfTree where
  | node (a0 a1 : ℕ) (l r : HalfTree)
  | leaf (s : LeafSpec)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | x :: xs => let b := subsetBits xs; b ||| (b <<< x)

def maskSum (idx : ℕ) (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if mask.testBit idx then x else 0) + maskSum (idx + 1) mask xs

def checkRow (r : List ℕ) (mask : ℕ) : Bool :=
  let total := r.sum
  let s := maskSum 0 mask r
  let upperOk :=
    if total / 2 < 65 then true
    else ((subsetBits r >>> 65) &&& ((1 <<< (total / 2 - 64)) - 1)) == 0
  decide (64 ≤ s) && decide (64 ≤ total - s) && upperOk

def checkHalfTree : HalfTree → List ℕ → List ℕ → ℕ → ℕ → Bool
  | .node a0 a1 l r, r0, r1, u0, u1 =>
    checkHalfTree l (r0 ++ [a0]) (r1 ++ [a1]) (u0 + a0) u1 &&
    checkHalfTree r (r0 ++ [a0]) (r1 ++ [a1]) u0 (u1 + a1)
  | .leaf (.priv p00 p01 p10 p11 m0 m1), r0, r1, u0, u1 =>
    checkRow (r0 ++ [p00, p01]) m0 &&
    checkRow (r1 ++ [p10, p11]) m1 &&
    decide (min (u0 + p00 + p01) (u1 + p10 + p11) ≤ 40)
  | .leaf (.shared x0 p0 x1 p1 m0 m1), r0, r1, u0, u1 =>
    checkRow (r0 ++ [x0, p0]) m0 &&
    checkRow (r1 ++ [x1, p1]) m1 &&
    decide (min (u0 + p0 + x0) (u1 + p1) ≤ 40) &&
    decide (min (u0 + p0) (u1 + p1 + x1) ≤ 40)

def theHalfTree : HalfTree :=
(.node 20 28
  ((.node 64 40
  ((.leaf (.priv 0 24 4 36 4 13)))
  ((.leaf (.shared 24 0 44 0 4 6)))))
  ((.node 1 1
  ((.node 1 2
  ((.node 2 5
  ((.node 4 12
  ((.node 4 12
  ((.node 4 12
  ((.node 4 12
  ((.node 64 12
  ((.leaf (.priv 0 4 0 12 512 226)))
  ((.leaf (.shared 4 0 12 0 512 226)))))
  ((.leaf (.shared 64 4 24 0 512 226)))))
  ((.leaf (.shared 64 8 36 0 256 226)))))
  ((.leaf (.shared 64 12 49 0 128 51)))))
  ((.leaf (.shared 64 16 61 0 64 51)))))
  ((.node 2 2
  ((.node 2 7
  ((.node 2 7
  ((.node 2 7
  ((.node 2 7
  ((.node 2 7
  ((.node 2 7
  ((.node 2 7
  ((.node 2 7
  ((.node 64 7
  ((.leaf (.priv 0 2 0 7 16384 123)))
  ((.leaf (.shared 2 0 7 0 16384 123)))))
  ((.leaf (.shared 64 2 14 0 16384 123)))))
  ((.leaf (.shared 64 4 21 0 8192 123)))))
  ((.leaf (.shared 64 6 28 0 4096 123)))))
  ((.leaf (.shared 64 8 35 0 2048 123)))))
  ((.leaf (.shared 64 10 42 0 1024 123)))))
  ((.leaf (.shared 64 12 49 0 512 123)))))
  ((.leaf (.shared 64 14 56 0 256 123)))))
  ((.leaf (.shared 64 16 63 0 128 123)))))
  ((.node 16 1
  ((.leaf (.shared 64 2 64 5 128 128)))
  ((.node 16 1
  ((.leaf (.shared 58 0 64 4 195 256)))
  ((.node 16 1
  ((.leaf (.shared 38 0 64 3 449 512)))
  ((.node 16 1
  ((.leaf (.shared 18 0 64 2 960 1024)))
  ((.leaf (.priv 0 18 2 64 960 2047)))))))))))))))
  ((.node 2 2
  ((.node 2 5
  ((.node 3 10
  ((.node 3 10
  ((.node 3 10
  ((.node 3 10
  ((.node 3 10
  ((.node 64 10
  ((.leaf (.priv 0 3 0 10 2048 103)))
  ((.leaf (.shared 3 0 10 0 2048 103)))))
  ((.leaf (.shared 64 3 20 0 2048 103)))))
  ((.leaf (.shared 64 6 30 0 1024 103)))))
  ((.leaf (.shared 64 9 40 0 512 103)))))
  ((.leaf (.shared 64 12 50 0 256 103)))))
  ((.leaf (.shared 64 15 60 0 128 103)))))
  ((.node 1 1
  ((.node 1 1
  ((.node 1 1
  ((.node 1 1
  ((.node 1 5
  ((.node 1 1
  ((.node 1 1
  ((.node 1 4
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 64 5
  ((.leaf (.priv 0 1 0 5 8388608 1151)))
  ((.leaf (.shared 1 0 5 0 8388608 1151)))))
  ((.leaf (.shared 64 1 10 0 8388608 1151)))))
  ((.leaf (.shared 64 2 15 0 4194304 1151)))))
  ((.leaf (.shared 64 3 20 0 2097152 1151)))))
  ((.leaf (.shared 64 4 25 0 1048576 1151)))))
  ((.leaf (.shared 64 5 30 0 524288 1151)))))
  ((.leaf (.shared 64 6 35 0 262144 1151)))))
  ((.leaf (.shared 64 7 40 0 131072 1151)))))
  ((.leaf (.shared 64 8 45 0 65536 1151)))))
  ((.leaf (.shared 64 9 50 0 32768 1151)))))
  ((.leaf (.shared 64 10 55 0 16384 1151)))))
  ((.leaf (.shared 64 11 59 0 8192 1151)))))
  ((.leaf (.shared 64 12 60 0 4096 1151)))))
  ((.leaf (.shared 64 13 61 0 2048 1151)))))
  ((.leaf (.shared 64 14 64 2 1024 1024)))))
  ((.leaf (.shared 64 15 64 3 512 512)))))
  ((.leaf (.shared 64 16 64 4 256 256)))))
  ((.node 16 1
  ((.leaf (.shared 64 1 64 4 256 256)))
  ((.node 16 1
  ((.leaf (.shared 57 0 64 3 387 512)))
  ((.node 16 1
  ((.leaf (.shared 37 0 64 2 897 1024)))
  ((.node 16 1
  ((.leaf (.shared 17 0 64 1 1920 2048)))
  ((.leaf (.priv 0 17 1 64 1920 4095)))))))))))))))
  ((.node 8 2
  ((.node 1 1
  ((.node 1 8
  ((.node 1 8
  ((.node 1 8
  ((.node 1 8
  ((.node 1 8
  ((.node 1 8
  ((.node 1 8
  ((.node 1 8
  ((.leaf (.priv 3 64 0 8 65535 255)))
  ((.leaf (.shared 64 3 8 0 32768 255)))))
  ((.leaf (.shared 64 4 16 0 16384 255)))))
  ((.leaf (.shared 64 5 24 0 8192 255)))))
  ((.leaf (.shared 64 6 32 0 4096 255)))))
  ((.leaf (.shared 64 7 40 0 2048 255)))))
  ((.leaf (.shared 64 8 48 0 1024 255)))))
  ((.leaf (.shared 64 9 56 0 512 255)))))
  ((.leaf (.shared 64 10 64 0 256 255)))))
  ((.node 8 1
  ((.leaf (.shared 64 3 64 7 256 256)))
  ((.node 8 1
  ((.leaf (.shared 59 0 64 6 419 512)))
  ((.node 8 1
  ((.leaf (.shared 51 0 64 5 419 1024)))
  ((.node 8 1
  ((.leaf (.shared 43 0 64 4 419 2048)))
  ((.node 8 1
  ((.leaf (.shared 35 0 64 3 419 4096)))
  ((.node 8 1
  ((.leaf (.shared 27 0 64 2 419 8192)))
  ((.node 8 1
  ((.leaf (.shared 19 0 64 1 419 16384)))
  ((.node 8 64
  ((.leaf (.shared 11 0 1 0 419 16384)))
  ((.leaf (.priv 0 11 0 1 419 16384)))))))))))))))))))))
  ((.node 19 3
  ((.leaf (.shared 60 0 64 6 99 128)))
  ((.node 19 3
  ((.leaf (.shared 40 0 64 3 225 256)))
  ((.node 19 64
  ((.leaf (.shared 20 0 3 0 480 256)))
  ((.leaf (.priv 1 18 0 3 607 256)))))))))))))))
  ((.node 3 2
  ((.node 3 5
  ((.node 3 11
  ((.node 3 11
  ((.node 3 11
  ((.node 2 6
  ((.node 3 11
  ((.node 64 11
  ((.leaf (.priv 0 3 0 11 1024 51)))
  ((.leaf (.shared 3 0 11 0 1024 51)))))
  ((.leaf (.shared 64 3 22 0 1024 51)))))
  ((.node 1 4
  ((.node 1 4
  ((.node 1 5
  ((.node 1 5
  ((.node 1 5
  ((.node 64 5
  ((.leaf (.priv 0 1 0 5 16384 51)))
  ((.leaf (.shared 1 0 5 0 16384 51)))))
  ((.leaf (.shared 64 1 10 0 16384 51)))))
  ((.leaf (.shared 64 2 15 0 8192 51)))))
  ((.leaf (.shared 64 3 20 0 4096 51)))))
  ((.leaf (.shared 64 4 25 0 2048 51)))))
  ((.leaf (.shared 64 5 29 0 1024 51)))))))
  ((.leaf (.shared 64 8 39 0 256 51)))))
  ((.leaf (.shared 64 11 50 0 128 51)))))
  ((.leaf (.shared 64 14 61 0 64 51)))))
  ((.node 16 2
  ((.leaf (.shared 64 1 64 6 64 64)))
  ((.node 16 2
  ((.leaf (.shared 57 0 64 4 99 128)))
  ((.node 16 2
  ((.leaf (.shared 37 0 64 2 225 256)))
  ((.node 16 64
  ((.leaf (.shared 17 0 2 0 480 256)))
  ((.leaf (.priv 0 17 0 2 480 256)))))))))))))
  ((.node 4 1
  ((.node 16 3
  ((.leaf (.shared 64 0 64 9 63 64)))
  ((.node 16 3
  ((.leaf (.shared 48 0 64 6 63 128)))
  ((.node 16 3
  ((.leaf (.shared 32 0 64 3 63 256)))
  ((.node 16 64
  ((.leaf (.shared 16 0 3 0 63 256)))
  ((.leaf (.priv 0 16 0 3 63 256)))))))))))
  ((.node 20 4
  ((.leaf (.shared 60 0 64 8 47 64)))
  ((.node 20 4
  ((.leaf (.shared 40 0 64 4 47 128)))
  ((.node 20 64
  ((.leaf (.shared 20 0 4 0 47 128)))
  ((.leaf (.priv 0 20 0 4 47 128))))))))))))))))

theorem theHalfTree_verified : checkHalfTree theHalfTree [20] [20] 20 0 = true := by
  decide

def halfTreeToArrival : HalfTree → ArrivalTree 2
  | .node a0 a1 l r =>
    .node ![(a0 : ℝ), (a1 : ℝ)] fun i => if i = 0 then halfTreeToArrival l else halfTreeToArrival r
  | .leaf (.priv p00 p01 p10 p11 _ _) =>
    .leaf [![(p00 : ℝ), 0], ![(p01 : ℝ), 0], ![0, (p10 : ℝ)], ![0, (p11 : ℝ)]]
  | .leaf (.shared x0 p0 x1 p1 _ _) =>
    .leaf [![(x0 : ℝ), (x1 : ℝ)], ![(p0 : ℝ), 0], ![0, (p1 : ℝ)]]

def swapVec (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => v (Equiv.swap 0 1 i)

def swapArrivalTree : ArrivalTree 2 → ArrivalTree 2
  | .leaf suf => .leaf (suf.map swapVec)
  | .node col next => .node (swapVec col) (fun i => swapArrivalTree (next (Equiv.swap 0 1 i)))

def twoAgentTree : ArrivalTree 2 :=
  .node ![20, 20] fun i =>
    if i = 0 then halfTreeToArrival theHalfTree else swapArrivalTree (halfTreeToArrival theHalfTree)

theorem sum_fin_eq_emb {k m : ℕ} (ι : Fin k → Fin m) (hι : Function.Injective ι)
    (f : Fin m → ℝ) (hf : ∀ e : Fin m, e ∉ Finset.univ.image ι → f e = 0) :
    ∑ e : Fin m, f e = ∑ e : Fin k, f (ι e) := by
  have hsub : ∑ e : Fin m, f e = ∑ e ∈ Finset.univ.image ι, f e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    exact hf e he
  rw [hsub, Finset.sum_image (fun a _ b _ h => hι h)]

theorem testBit_subsetBits (r : List ℕ) (S : Finset (Fin r.length)) :
    (subsetBits r).testBit (∑ e ∈ S, r[e.1]) = true := by
  induction r with
  | nil =>
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun e => Fin.elim0 e
    subst hS
    simp [subsetBits]
  | cons x xs ih =>
    let S' : Finset (Fin xs.length) := Finset.univ.filter fun e => Fin.succ e ∈ S
    have hsum' : ∑ e ∈ S, (x :: xs)[e.1] =
        (if (0 : Fin (xs.length + 1)) ∈ S then x else 0) + ∑ e ∈ S', xs[e.1] := by
      have hlhs : ∑ e ∈ S, (x :: xs)[e.1] =
          ∑ e : Fin (xs.length + 1), if e ∈ S then (x :: xs)[e.1] else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
      rw [hlhs, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      simp only [S', Finset.sum_filter]
    rw [hsum']
    dsimp only [subsetBits]
    rw [Nat.testBit_or]
    by_cases h0 : (0 : Fin (xs.length + 1)) ∈ S
    · simp only [h0, ↓reduceIte, Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft]
      simp only [ge_iff_le, Nat.le_add_right, decide_true, Nat.add_sub_cancel_left, Bool.true_and]
      exact ih S'
    · simp only [h0, ↓reduceIte, zero_add, Bool.or_eq_true]
      left
      exact ih S'

theorem maskSum_eq_sum (r : List ℕ) (mask idx : ℕ) :
    maskSum idx mask r = ∑ e : Fin r.length, if mask.testBit (idx + e.1) then r[e.1] else 0 := by
  induction r generalizing idx with
  | nil => simp [maskSum]
  | cons x xs ih =>
    simp only [maskSum, List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    rw [ih (idx + 1)]
    apply Finset.sum_congr rfl
    intro e _
    rw [add_assoc, add_comm 1 e.1]

theorem list_sum_eq_fin_sum (r : List ℕ) : r.sum = ∑ e : Fin r.length, r[e.1] := by
  induction r with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

theorem maskSum_le_sum (r : List ℕ) (mask idx : ℕ) : maskSum idx mask r ≤ r.sum := by
  induction r generalizing idx with
  | nil => simp [maskSum]
  | cons x xs ih =>
    simp only [maskSum, List.sum_cons]
    have h := ih (idx + 1)
    by_cases hb : mask.testBit idx = true <;> simp [hb] <;> omega

theorem no_bit_in_interval_of_check {b bound : ℕ}
    (h : (if bound < 65 then true else ((b >>> 65) &&& ((1 <<< (bound - 64)) - 1)) == 0) = true)
    {s : ℕ} (hs_le : s ≤ bound) (hs_bit : b.testBit s = true) : s ≤ 64 := by
  by_contra hgt
  have h65 : 65 ≤ s := by omega
  have hbound : ¬ (bound < 65) := by omega
  simp only [hbound, ↓reduceIte, beq_iff_eq] at h
  have hzero := congrArg (fun n : ℕ => n.testBit (s - 65)) h
  rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight] at hzero
  have hpos : s - 65 < bound - 64 := by omega
  have hpow : (((1 <<< (bound - 64)) - 1)).testBit (s - 65) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hpos
  have hadd : 65 + (s - 65) = s := by omega
  rw [hadd, hs_bit, hpow] at hzero
  simp at hzero

theorem goodsMMS_row_eq_64_emb {m : ℕ} (v : Fin m → ℝ) (r : List ℕ) (mask : ℕ)
    (ι : Fin r.length → Fin m) (hι : Function.Injective ι)
    (h_on : ∀ e : Fin r.length, v (ι e) = (r[e.1] : ℝ))
    (h_off : ∀ e : Fin m, e ∉ Finset.univ.image ι → v e = 0)
    (hchk : checkRow r mask = true) :
    goodsMMS (fun _ : Fin 2 => v) 0 = 64 := by
  classical
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hs_ge, hrem_ge⟩, hupper⟩
  let P : Allocation 2 m := fun e =>
    if h : ∃ a : Fin r.length, ι a = e then
      (if mask.testBit (Classical.choose h).1 then 0 else 1)
    else 0
  have hP_on : ∀ e : Fin r.length, P (ι e) = (if mask.testBit e.1 then 0 else 1) := by
    intro e
    have hex : ∃ a : Fin r.length, ι a = ι e := ⟨e, rfl⟩
    simp only [P, hex, ↓reduceDIte]
    have hch : Classical.choose hex = e := hι (Classical.choose_spec hex)
    rw [hch]
  have hP0 : (64 : ℝ) ≤ bundleValue (fun _ : Fin 2 => v) 0 P 0 := by
    have hsum0 : bundleValue (fun _ : Fin 2 => v) 0 P 0 = (maskSum 0 mask r : ℝ) := by
      unfold bundleValue bundle
      simp only [Finset.sum_filter]
      rw [sum_fin_eq_emb ι hι _ (fun e he => by simp [h_off e he])]
      rw [maskSum_eq_sum r mask 0]
      push_cast
      apply Finset.sum_congr rfl
      intro e _
      rw [hP_on e, h_on e, zero_add]
      by_cases hb : mask.testBit e.1 <;> simp [hb]
    rw [hsum0]
    exact_mod_cast hs_ge
  have hP1 : (64 : ℝ) ≤ bundleValue (fun _ : Fin 2 => v) 0 P 1 := by
    have hsum1 : bundleValue (fun _ : Fin 2 => v) 0 P 1 = ((r.sum - maskSum 0 mask r : ℕ) : ℝ) := by
      unfold bundleValue bundle
      simp only [Finset.sum_filter]
      rw [sum_fin_eq_emb ι hι _ (fun e he => by simp [h_off e he])]
      have hsplit : ∑ e : Fin r.length, r[e.1] =
          (∑ e : Fin r.length, if mask.testBit (0 + e.1) then r[e.1] else 0) +
          (∑ e : Fin r.length, if !mask.testBit (0 + e.1) then r[e.1] else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hb : mask.testBit (0 + e.1) = true <;> simp_all
      have hcomp : r.sum - maskSum 0 mask r =
          ∑ e : Fin r.length, if !mask.testBit (0 + e.1) then r[e.1] else 0 := by
        rw [list_sum_eq_fin_sum, maskSum_eq_sum, hsplit]
        omega
      rw [hcomp]
      push_cast
      apply Finset.sum_congr rfl
      intro e _
      rw [hP_on e, h_on e, zero_add]
      by_cases hb : mask.testBit e.1 = true <;> simp [hb]
    rw [hsum1]
    exact_mod_cast hrem_ge
  apply le_antisymm
  · apply goodsMMS_le_of_bound
    intro Q
    let S0 : Finset (Fin r.length) := Finset.univ.filter fun e => Q (ι e) = 0
    let S1 : Finset (Fin r.length) := Finset.univ.filter fun e => Q (ι e) = 1
    let s0 : ℕ := ∑ e ∈ S0, r[e.1]
    let s1 : ℕ := ∑ e ∈ S1, r[e.1]
    have hs0_eq : bundleValue (fun _ : Fin 2 => v) 0 Q 0 = (s0 : ℝ) := by
      unfold bundleValue bundle
      simp only [Finset.sum_filter]
      rw [sum_fin_eq_emb ι hι _ (fun e he => by simp [h_off e he])]
      simp only [s0, S0, Finset.sum_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro e _
      rw [h_on e]
    have hs1_eq : bundleValue (fun _ : Fin 2 => v) 0 Q 1 = (s1 : ℝ) := by
      unfold bundleValue bundle
      simp only [Finset.sum_filter]
      rw [sum_fin_eq_emb ι hι _ (fun e he => by simp [h_off e he])]
      simp only [s1, S1, Finset.sum_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro e _
      rw [h_on e]
    have hsum_eq : s0 + s1 = r.sum := by
      rw [list_sum_eq_fin_sum]
      simp only [s0, s1, S0, S1, Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rcases (show Q (ι e) = 0 ∨ Q (ι e) = 1 from by omega) with hq | hq <;> simp [hq]
    by_cases h01 : s0 ≤ s1
    · refine ⟨0, ?_⟩
      rw [hs0_eq]
      have hle : s0 ≤ r.sum / 2 := by omega
      have hbit : (subsetBits r).testBit s0 = true := testBit_subsetBits r S0
      exact_mod_cast no_bit_in_interval_of_check hupper hle hbit
    · refine ⟨1, ?_⟩
      rw [hs1_eq]
      have hle : s1 ≤ r.sum / 2 := by omega
      have hbit : (subsetBits r).testBit s1 = true := testBit_subsetBits r S1
      exact_mod_cast no_bit_in_interval_of_check hupper hle hbit
  · apply goodsMMS_ge_of_partition _ _ P 64
    intro j
    fin_cases j
    · exact hP0
    · exact hP1

theorem listToVal_goodsMMS_coord {m : ℕ} (v : Valuation 2 m) (i : Fin 2) :
    goodsMMS v i = goodsMMS (fun _ : Fin 2 => v i) 0 := rfl

theorem listToVal_swap_goodsMMS {cols : List (Fin 2 → ℝ)} (i : Fin 2) :
    goodsMMS (listToVal (cols.map swapVec)) i = goodsMMS (listToVal cols) (Equiv.swap 0 1 i) := by
  have : Nonempty (Fin 2) := ⟨0⟩
  unfold goodsMMS bundleValue
  apply le_antisymm
  · apply ciSup_le
    intro A
    have hlen : cols.length = (cols.map swapVec).length := (List.length_map _).symm
    refine le_ciSup_of_le (Finite.bddAbove_range _) (fun e => A (Fin.cast hlen e)) ?_
    apply le_ciInf
    intro j
    refine (ciInf_le (Finite.bddBelow_range _) j).trans_eq ?_
    unfold bundle
    simp only [Finset.sum_filter]
    rw [← Fin.sum_congr' (fun e => if A e = j then listToVal (cols.map swapVec) i e else 0) hlen]
    apply Finset.sum_congr rfl
    intro e _
    simp [listToVal, swapVec]
  · apply ciSup_le
    intro A
    have hlen : (cols.map swapVec).length = cols.length := List.length_map _
    refine le_ciSup_of_le (Finite.bddAbove_range _) (fun e => A (Fin.cast hlen e)) ?_
    apply le_ciInf
    intro j
    refine (ciInf_le (Finite.bddBelow_range _) j).trans_eq ?_
    unfold bundle
    simp only [Finset.sum_filter]
    rw [← Fin.sum_congr' (fun e => if A e = j then listToVal cols (Equiv.swap 0 1 i) e else 0) hlen]
    apply Finset.sum_congr rfl
    intro e _
    simp [listToVal, swapVec]

theorem runListOnline_length {n : ℕ} {Adv : Type*} (alg : OnlineAllocator n Adv) (adv : Adv)
    (pCols : List (Fin n → ℝ)) (pAssign : List (Fin n)) (suf : List (Fin n → ℝ)) :
    (runListOnline alg adv pCols pAssign suf).1 = pCols ++ suf ∧
    (runListOnline alg adv pCols pAssign suf).2.length = pAssign.length + suf.length ∧
    ∀ k (_hk : k < pAssign.length),
      (runListOnline alg adv pCols pAssign suf).2[k]? = pAssign[k]? := by
  induction suf generalizing pCols pAssign with
  | nil => simp [runListOnline]
  | cons c cs ih =>
    simp only [runListOnline, List.length_cons]
    set ch := alg.choose adv pCols.length (fun s =>
      if h : s.1 < pCols.length then pCols[s.1] else c)
    rcases ih (pCols ++ [c]) (pAssign ++ [ch]) with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, List.append_assoc, List.singleton_append]
    · rw [h2, List.length_append, List.length_singleton]; omega
    · intro k hk
      have hk' : k < (pAssign ++ [ch]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [h3 k hk']
      exact List.getElem?_append_left hk

theorem prefix_bundle_le {cols suf : List (Fin 2 → ℝ)} {assigns : List (Fin 2)}
    (A : Allocation 2 (cols ++ suf).length)
    (hlenA : assigns.length = cols.length)
    (hagree : ∀ k (hk : k < cols.length), A ⟨k, by rw [List.length_append]; omega⟩ = assigns[k]'(by omega))
    (i : Fin 2) (u_sum : ℝ)
    (hu : (∑ k : Fin cols.length, if assigns[k.1]'(by omega) = i then cols[k.1] i else 0) = u_sum)
    (hsuf_bound : ℝ)
    (hsuf : (∑ k : Fin suf.length, if A ⟨cols.length + k.1, by simp⟩ = i then suf[k.1] i else 0) ≤ hsuf_bound) :
    bundleValue (listToVal (cols ++ suf)) i A i ≤ u_sum + hsuf_bound := by
  unfold bundleValue bundle
  simp only [Finset.sum_filter]
  have hlen : cols.length + suf.length = (cols ++ suf).length := List.length_append.symm
  have hsum_cast : ∑ e : Fin (cols ++ suf).length, (if A e = i then (listToVal (cols ++ suf)) i e else 0) =
      ∑ e : Fin (cols.length + suf.length),
        (if A ⟨e.1, by rw [← hlen]; exact e.2⟩ = i then (listToVal (cols ++ suf)) i ⟨e.1, by rw [← hlen]; exact e.2⟩ else 0) :=
    (Fin.sum_congr' (fun e => if A e = i then (listToVal (cols ++ suf)) i e else 0) hlen).symm
  calc ∑ e : Fin (cols ++ suf).length, (if A e = i then (listToVal (cols ++ suf)) i e else 0)
      = ∑ e : Fin (cols.length + suf.length),
          (if A ⟨e.1, by rw [← hlen]; exact e.2⟩ = i then (listToVal (cols ++ suf)) i ⟨e.1, by rw [← hlen]; exact e.2⟩ else 0) :=
          hsum_cast
    _ = (∑ k : Fin cols.length,
          if A ⟨k.1, by rw [← hlen]; omega⟩ = i then (listToVal (cols ++ suf)) i ⟨k.1, by rw [← hlen]; omega⟩ else 0) +
        (∑ k : Fin suf.length,
          if A ⟨cols.length + k.1, by rw [← hlen]; omega⟩ = i then (listToVal (cols ++ suf)) i ⟨cols.length + k.1, by rw [← hlen]; omega⟩ else 0) := by
          rw [Fin.sum_univ_add]
          rfl
    _ ≤ u_sum + hsuf_bound := by
          apply add_le_add
          · apply le_of_eq
            rw [← hu]
            apply Finset.sum_congr rfl
            intro k _
            rw [hagree k.1 k.2]
            dsimp only [listToVal]
            rw [List.getElem_append_left k.2]
          · refine le_trans (le_of_eq ?_) hsuf
            apply Finset.sum_congr rfl
            intro k _
            dsimp only [listToVal]
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            have hget : suf[cols.length + k.1 - cols.length]'(by omega) = suf[k.1] := by
              congr 1; omega
            rw [hget]

theorem list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (k : ℕ)
    (_hk₁ : k < l₁.length) (_hk₂ : k < l₂.length) : l₁[k] = l₂[k] := by
  subst h; rfl

theorem halfTree_runAux_correct {Adv : Type*} (alg : OnlineAllocator 2 Adv) (adv : Adv)
    (t : HalfTree) (r0 r1 : List ℕ) (u0 u1 : ℕ)
    (pCols : List (Fin 2 → ℝ)) (pAssign : List (Fin 2))
    (hchk : checkHalfTree t r0 r1 u0 u1 = true)
    (hlen : pCols.length = r0.length)
    (hlen1 : r1.length = r0.length)
    (hlenA : pAssign.length = r0.length)
    (hcol0 : ∀ k (hk : k < r0.length), (pCols[k]'(by omega)) 0 = (r0[k] : ℝ))
    (hcol1 : ∀ k (hk : k < r1.length), (pCols[k]'(by omega)) 1 = (r1[k] : ℝ))
    (hnonneg : ∀ k (hk : k < pCols.length) (i : Fin 2), 0 ≤ pCols[k] i)
    (hu0 : (∑ k : Fin r0.length, if pAssign[k.1]'(by omega) = 0 then (r0[k.1] : ℝ) else 0) = u0)
    (hu1 : (∑ k : Fin r1.length, if pAssign[k.1]'(by omega) = 1 then (r1[k.1] : ℝ) else 0) = u1) :
    let res := ArrivalTree.runAux alg adv pCols pAssign (halfTreeToArrival t)
    let v := listToVal res.1
    let A : Allocation 2 res.1.length := fun e => res.2.getD e.1 (alg.choose adv 0 (fun _ _ => 0))
    (∀ i e, 0 ≤ v i e) ∧
    goodsMMS v 0 = 64 ∧ goodsMMS v 1 = 64 ∧
    min (bundleValue v 0 A 0) (bundleValue v 1 A 1) ≤ 40 := by
  induction t generalizing r0 r1 u0 u1 pCols pAssign with
  | node a0 a1 l r ihl ihr =>
    simp only [checkHalfTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hl_chk, hr_chk⟩
    dsimp only [halfTreeToArrival, ArrivalTree.runAux]
    generalize alg.choose adv pCols.length (fun s =>
      if h : s.1 < pCols.length then pCols[s.1] else ![(a0 : ℝ), (a1 : ℝ)]) = choice
    have hcols_len : (pCols ++ [![(a0 : ℝ), (a1 : ℝ)]]).length = (r0 ++ [a0]).length := by
      simp [hlen]
    have hlen1' : (r1 ++ [a1]).length = (r0 ++ [a0]).length := by simp [hlen1]
    have hA_len : (pAssign ++ [choice]).length = (r0 ++ [a0]).length := by simp [hlenA]
    have hcol0' : ∀ k (hk : k < (r0 ++ [a0]).length),
        ((pCols ++ [![(a0 : ℝ), (a1 : ℝ)]])[k]'(by simp at hk; simp [hlen, hk])) 0 = ((r0 ++ [a0])[k] : ℝ) := by
      intro k hk
      by_cases hk0 : k < r0.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk0]
        exact hcol0 k hk0
      · have hkeq : k = r0.length := by simp at hk; omega
        subst hkeq
        have hL : ((pCols ++ [![(a0 : ℝ), (a1 : ℝ)]])[r0.length]'(by simp [hlen])) =
            [![(a0 : ℝ), (a1 : ℝ)]][r0.length - pCols.length]'(by simp [hlen]) :=
          List.getElem_append_right (by omega)
        have hL0 : (((pCols ++ [![(a0 : ℝ), (a1 : ℝ)]])[r0.length]'(by simp [hlen])) 0) =
            (([![(a0 : ℝ), (a1 : ℝ)]][r0.length - pCols.length]'(by simp [hlen])) 0) :=
          congrArg (fun f : Fin 2 → ℝ => f 0) hL
        have hR : ((r0 ++ [a0])[r0.length]'hk : ℝ) = (([a0][r0.length - r0.length]'(by simp)) : ℝ) :=
          congrArg Nat.cast (List.getElem_append_right (le_refl _))
        rw [hL0, hR]
        have hzero : ∀ (i1 i2 : ℕ) (_ : i1 = 0) (_ : i2 = 0)
            (h1 : i1 < [![(a0 : ℝ), (a1 : ℝ)]].length) (h2 : i2 < [a0].length),
            (([![(a0 : ℝ), (a1 : ℝ)]][i1]'h1)) 0 = ([a0][i2]'h2 : ℝ) := by
          intro i1 i2 hi1 hi2 _ _; subst hi1; subst hi2; simp
        exact hzero (r0.length - pCols.length) (r0.length - r0.length) (by omega) (by omega) _ _
    have hcol1' : ∀ k (hk : k < (r1 ++ [a1]).length),
        ((pCols ++ [![(a0 : ℝ), (a1 : ℝ)]])[k]'(by simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢; omega)) 1 = ((r1 ++ [a1])[k] : ℝ) := by
      intro k hk
      by_cases hk1 : k < r1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
        exact hcol1 k hk1
      · have hkeq : k = r1.length := by simp at hk; omega
        have hk1' : pCols.length ≤ k := by omega
        have hk2' : r1.length ≤ k := by omega
        have hL : (pCols ++ [![(a0 : ℝ), (a1 : ℝ)]])[k]'(by simp only [List.length_append, List.length_cons, List.length_nil]; omega) =
            [![(a0 : ℝ), (a1 : ℝ)]][k - pCols.length]'(by simp [hlen, hlen1, hkeq]) :=
          List.getElem_append_right hk1'
        have hR : (r1 ++ [a1])[k]'hk = [a1][k - r1.length]'(by simp [hkeq]) :=
          List.getElem_append_right hk2'
        rw [hL, hR]
        have hone : ∀ {idx₁ idx₂ : ℕ} (_ : idx₁ = 0) (_ : idx₂ = 0)
            (h1 : idx₁ < [![(a0 : ℝ), (a1 : ℝ)]].length) (h2 : idx₂ < [a1].length),
            ([![(a0 : ℝ), (a1 : ℝ)]][idx₁]'h1) 1 = ([a1][idx₂]'h2 : ℝ) := by
          intro i1 i2 hi1 hi2 _ _; subst hi1; subst hi2; simp
        exact hone (by omega) (by omega) _ _
    have hnonneg' : ∀ k (hk : k < (pCols ++ [![(a0 : ℝ), (a1 : ℝ)]]).length) (i : Fin 2),
        0 ≤ (pCols ++ [![(a0 : ℝ), (a1 : ℝ)]])[k] i := by
      intro k hk i
      by_cases hk0 : k < pCols.length
      · rw [List.getElem_append_left hk0]; exact hnonneg k hk0 i
      · have hkeq : k = pCols.length := by simp at hk; omega
        subst hkeq
        rw [List.getElem_append_right (le_refl _)]
        fin_cases i <;> simp
    have hu0' : (∑ k : Fin (r0 ++ [a0]).length,
          if (pAssign ++ [choice])[k.1]'(by omega) = 0 then ((r0 ++ [a0])[k.1] : ℝ) else 0) =
        ((u0 + (if choice = 0 then a0 else 0) : ℕ) : ℝ) := by
      have hlen_r0 : r0.length + 1 = (r0 ++ [a0]).length := by simp
      calc (∑ k : Fin (r0 ++ [a0]).length,
            if (pAssign ++ [choice])[k.1]'(by omega) = 0 then ((r0 ++ [a0])[k.1] : ℝ) else 0)
          = ∑ k : Fin (r0.length + 1),
              if (pAssign ++ [choice])[k.1]'(by simp [hlenA, k.2]) = 0 then
                ((r0 ++ [a0])[k.1]'(by rw [← hlen_r0]; exact k.2) : ℝ) else 0 := by
              refine (Fin.sum_congr' (fun k =>
                if (pAssign ++ [choice])[k.1]'(by omega) = 0 then ((r0 ++ [a0])[k.1] : ℝ) else 0) hlen_r0).symm
        _ = (∑ k : Fin r0.length,
              if pAssign[k.1]'(by omega) = 0 then (r0[k.1] : ℝ) else 0) +
            (if choice = 0 then (a0 : ℝ) else 0) := by
              rw [Fin.sum_univ_castSucc]
              congr 1
              · apply Finset.sum_congr rfl; intro k _
                simp [List.getElem_append_left, hlenA, k.2]
              · simp [hlenA, List.getElem_append_right]
        _ = ((u0 + (if choice = 0 then a0 else 0) : ℕ) : ℝ) := by
              rw [hu0]; split_ifs <;> push_cast <;> rfl
    have hu1' : (∑ k : Fin (r1 ++ [a1]).length,
          if (pAssign ++ [choice])[k.1]'(by omega) = 1 then ((r1 ++ [a1])[k.1] : ℝ) else 0) =
        ((u1 + (if choice = 1 then a1 else 0) : ℕ) : ℝ) := by
      have hlen_r1 : r1.length + 1 = (r1 ++ [a1]).length := by simp
      have hlen_A1 : (pAssign ++ [choice]).length = r1.length + 1 := by simp [hlenA, hlen1]
      calc (∑ k : Fin (r1 ++ [a1]).length,
            if (pAssign ++ [choice])[k.1]'(by omega) = 1 then ((r1 ++ [a1])[k.1] : ℝ) else 0)
          = ∑ k : Fin (r1.length + 1),
              if (pAssign ++ [choice])[k.1]'(by omega) = 1 then
                ((r1 ++ [a1])[k.1]'(by omega) : ℝ) else 0 := by
              refine (Fin.sum_congr' (fun k =>
                if (pAssign ++ [choice])[k.1]'(by omega) = 1 then ((r1 ++ [a1])[k.1] : ℝ) else 0) hlen_r1).symm
        _ = (∑ k : Fin r1.length,
              if pAssign[k.1]'(by omega) = 1 then (r1[k.1] : ℝ) else 0) +
            (if choice = 1 then (a1 : ℝ) else 0) := by
              rw [Fin.sum_univ_castSucc]
              congr 1
              · apply Finset.sum_congr rfl; intro k _
                have hk1 : k.1 < pAssign.length := by omega
                have hk2 : k.1 < r1.length := k.2
                simp only [Fin.val_castSucc, List.getElem_append_left hk1,
                  List.getElem_append_left hk2]
              · simp [hlenA, hlen1, List.getElem_append_right]
        _ = ((u1 + (if choice = 1 then a1 else 0) : ℕ) : ℝ) := by
              rw [hu1]; split_ifs <;> push_cast <;> rfl
    rcases (show choice = 0 ∨ choice = 1 from by omega) with rfl | rfl
    · simp only [↓reduceIte] at hu0' hu1' ⊢
      exact ihl (r0 ++ [a0]) (r1 ++ [a1]) (u0 + a0) u1
        (pCols ++ [![(a0 : ℝ), (a1 : ℝ)]]) (pAssign ++ [0])
        hl_chk hcols_len hlen1' hA_len hcol0' hcol1' hnonneg' hu0' hu1'
    · have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne10, ↓reduceIte, add_zero] at hu0' hu1' ⊢
      exact ihr (r0 ++ [a0]) (r1 ++ [a1]) u0 (u1 + a1)
        (pCols ++ [![(a0 : ℝ), (a1 : ℝ)]]) (pAssign ++ [1])
        hr_chk hcols_len hlen1' hA_len hcol0' hcol1' hnonneg' hu0' hu1'
  | leaf spec =>
    cases spec with
    | priv p00 p01 p10 p11 m0 m1 =>
      simp only [checkHalfTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hchk0, hchk1⟩, hcap⟩
      dsimp only [halfTreeToArrival, ArrivalTree.runAux]
      set suf : List (Fin 2 → ℝ) := [![(p00 : ℝ), 0], ![(p01 : ℝ), 0], ![0, (p10 : ℝ)], ![0, (p11 : ℝ)]]
      rcases runListOnline_length alg adv pCols pAssign suf with ⟨hres1, hres2, hres3⟩
      have hsuf_nonneg : ∀ c ∈ suf, ∀ i : Fin 2, 0 ≤ c i := by
        intro c hc i
        simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
      have hcols_nonneg : ∀ i e, 0 ≤ (listToVal (runListOnline alg adv pCols pAssign suf).1) i e := by
        intro i e
        dsimp only [listToVal]
        rw [list_getElem_of_eq hres1 e.1 e.2 (by rw [← hres1]; exact e.2)]
        by_cases hk : e.1 < pCols.length
        · rw [List.getElem_append_left hk]; exact hnonneg e.1 hk i
        · rw [List.getElem_append_right (Nat.le_of_not_lt hk)]
          exact hsuf_nonneg _ (List.getElem_mem _) i
      refine ⟨hcols_nonneg, ?_, ?_, ?_⟩
      · rw [listToVal_goodsMMS_coord]
        have hlen_res : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + suf.length := by
          rw [hres1, List.length_append]
        let ι : Fin (r0 ++ [p00, p01]).length → Fin (runListOnline alg adv pCols pAssign suf).1.length :=
          fun e => ⟨e.1, by rw [hlen_res, hlen]; have := e.2; simp [suf] at this ⊢; omega⟩
        apply goodsMMS_row_eq_64_emb _ (r0 ++ [p00, p01]) m0 ι
          (fun a b h => Fin.ext (by simpa [ι] using h))
        · intro e
          dsimp only [listToVal, ι]
          rw [list_getElem_of_eq hres1 e.1 (by exact (ι e).2) (by rw [← hres1]; exact (ι e).2)]
          by_cases hk : e.1 < r0.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hk]
            exact hcol0 e.1 hk
          · have hk' : e.1 = r0.length ∨ e.1 = r0.length + 1 := by
              have := e.2; simp at this; omega
            rcases hk' with h0 | h1
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hs0 : ∀ {i₁ i₂ : ℕ} (_ : i₁ = 0) (_ : i₂ = 0)
                  (h₁ : i₁ < suf.length) (h₂ : i₂ < [p00, p01].length),
                  (suf[i₁]'h₁) 0 = (([p00, p01][i₂]'h₂) : ℝ) := by
                intro i₁ i₂ hi₁ hi₂ _ _; subst hi₁; subst hi₂; simp [suf]
              exact hs0 (by omega) (by omega) _ _
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hs1 : ∀ {i₁ i₂ : ℕ} (_ : i₁ = 1) (_ : i₂ = 1)
                  (h₁ : i₁ < suf.length) (h₂ : i₂ < [p00, p01].length),
                  (suf[i₁]'h₁) 0 = (([p00, p01][i₂]'h₂) : ℝ) := by
                intro i₁ i₂ hi₁ hi₂ _ _; subst hi₁; subst hi₂; simp [suf]
              exact hs1 (by omega) (by omega) _ _
        · intro e he
          dsimp only [listToVal]
          rw [list_getElem_of_eq hres1 e.1 e.2 (by rw [← hres1]; exact e.2)]
          have hge : r0.length + 2 ≤ e.1 := by
            by_contra hlt
            apply he
            refine Finset.mem_image.mpr ⟨⟨e.1, by simp; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          rw [List.getElem_append_right (by omega)]
          have hlt4 : e.1 - pCols.length < 4 := by
            have he2 := e.isLt
            have : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + 4 := by
              rw [hres1, List.length_append]; simp [suf]
            omega
          have hs23 : ∀ {idx : ℕ} (_ : idx = 2 ∨ idx = 3) (hidx : idx < suf.length),
              (suf[idx]'hidx) 0 = 0 := by
            intro idx h _; rcases h with rfl | rfl <;> simp [suf]
          exact hs23 (by omega) _
        · exact hchk0
      · rw [listToVal_goodsMMS_coord]
        let ι : Fin (r1 ++ [p10, p11]).length → Fin (runListOnline alg adv pCols pAssign suf).1.length :=
          fun e => ⟨if e.1 < r1.length then e.1 else e.1 + 2, by
            have he2 : e.1 < r1.length + 2 := by simpa [List.length_append] using e.isLt
            have hlen_res : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + 4 := by
              rw [hres1, List.length_append]; simp [suf]
            rw [hlen_res, hlen]
            split_ifs <;> omega⟩
        apply goodsMMS_row_eq_64_emb _ (r1 ++ [p10, p11]) m1 ι
        · intro a b hab
          ext
          by_cases ha : a.1 < r1.length <;> by_cases hb : b.1 < r1.length <;>
            simp [ι, ha, hb] at hab <;> omega
        · intro e
          dsimp only [listToVal, ι]
          by_cases hk : e.1 < r1.length
          · have h_get : ∀ {idx : ℕ} (_ : idx = e.1) (h1 : idx < (pCols ++ suf).length),
                ((pCols ++ suf)[idx]'h1) 1 = (r1[e.1]'hk : ℝ) := by
              intro idx h h1; subst h; rw [List.getElem_append_left (by omega)]; exact hcol1 e.1 hk
            have h_l : ((pCols ++ suf)[(ι e).1]'(by rw [← hres1]; exact (ι e).2)) 1 =
                (((r1 ++ [p10, p11])[e.1]'e.2) : ℝ) := by
              rw [List.getElem_append_left hk]
              exact h_get (ite_eq_left_iff.mpr (fun h => absurd hk h)) _
            exact (congrArg (fun x => x 1) (list_getElem_of_eq hres1 (ι e).1 (ι e).2 _)).trans h_l
          · have hk' : e.1 = r1.length ∨ e.1 = r1.length + 1 := by
              have := e.2; simp at this; omega
            have h_get : ∀ {idx : ℕ} (_ : idx = e.1 + 2) (h1 : idx < (pCols ++ suf).length),
                ((pCols ++ suf)[idx]'h1) 1 = (([p10, p11][e.1 - r1.length]'(by simp; omega)) : ℝ) := by
              intro idx h h1; subst h; rw [List.getElem_append_right (by omega)]
              rcases hk' with h0 | h1'
              · have hs2 : ∀ (a b : ℕ) (_ : a = 2) (_ : b = 0) (ha : a < suf.length) (hb : b < [p10, p11].length),
                    (suf[a]'ha) 1 = (([p10, p11][b]'hb) : ℝ) := by
                  intro a b ha hb _ _; subst ha; subst hb; simp [suf]
                exact hs2 (e.1 + 2 - pCols.length) (e.1 - r1.length) (by omega) (by omega) _ _
              · have hs3 : ∀ (a b : ℕ) (_ : a = 3) (_ : b = 1) (ha : a < suf.length) (hb : b < [p10, p11].length),
                    (suf[a]'ha) 1 = (([p10, p11][b]'hb) : ℝ) := by
                  intro a b ha hb _ _; subst ha; subst hb; simp [suf]
                exact hs3 (e.1 + 2 - pCols.length) (e.1 - r1.length) (by omega) (by omega) _ _
            have h_l : ((pCols ++ suf)[(ι e).1]'(by rw [← hres1]; exact (ι e).2)) 1 =
                (((r1 ++ [p10, p11])[e.1]'e.2) : ℝ) := by
              have hge_r1 : r1.length ≤ e.1 := by omega
              rw [List.getElem_append_right hge_r1]
              exact h_get (ite_eq_right_iff.mpr (fun h => absurd h hk)) _
            exact (congrArg (fun x => x 1) (list_getElem_of_eq hres1 (ι e).1 (ι e).2 _)).trans h_l
        · intro e he
          dsimp only [listToVal]
          rw [list_getElem_of_eq hres1 e.1 e.2 (by rw [← hres1]; exact e.2)]
          have hnotin : ¬ (e.1 < pCols.length ∨ e.1 ≥ pCols.length + 2) := by
            intro h
            apply he
            rcases h with h1 | h2
            · have h1' : e.1 < r1.length := by omega
              refine Finset.mem_image.mpr ⟨⟨e.1, by simp; omega⟩, Finset.mem_univ _, Fin.ext (by simp [ι, h1'])⟩
            · have hlt4 : e.1 < pCols.length + 4 := by
                have he2 := e.isLt
                have hlen_res : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + 4 := by
                  rw [hres1, List.length_append]; simp [suf]
                omega
              refine Finset.mem_image.mpr ⟨⟨e.1 - 2, by simp; omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
              have hnlt : ¬ (e.1 - 2 < r1.length) := by omega
              simp [ι, hnlt]; omega
          have h12 : e.1 - pCols.length = 0 ∨ e.1 - pCols.length = 1 := by omega
          rw [List.getElem_append_right (by omega)]
          have hs01 : ∀ {idx : ℕ} (_ : idx = 0 ∨ idx = 1) (hidx : idx < suf.length),
              (suf[idx]'hidx) 1 = 0 := by
            intro idx h _; rcases h with rfl | rfl <;> simp [suf]
          exact hs01 h12 _
        · exact hchk1
      · set res := runListOnline alg adv pCols pAssign suf
        set A : Allocation 2 res.1.length := fun e => res.2.getD e.1 (alg.choose adv 0 (fun _ _ => 0))
        have hagree : ∀ k (hk : k < pCols.length), A ⟨k, by rw [hres1]; simp; omega⟩ = pAssign[k]'(by omega) := by
          intro k hk
          have hk' : k < pAssign.length := by omega
          simp only [A, List.getD_eq_getElem?_getD, hres3 k hk', List.getElem?_eq_getElem hk', Option.getD_some]
        have hu0_cols : (∑ k : Fin pCols.length, if pAssign[k.1]'(by omega) = 0 then pCols[k.1] 0 else 0) = (u0 : ℝ) := by
          rw [← hu0]
          refine Eq.trans ?_ (Fin.sum_congr' (fun k : Fin r0.length =>
            if pAssign[k.1]'(by omega) = 0 then (r0[k.1] : ℝ) else 0) hlen)
          apply Finset.sum_congr rfl; intro k _
          rw [hcol0 k.1 (by rw [← hlen]; exact k.2)]
          rfl
        have hu1_cols : (∑ k : Fin pCols.length, if pAssign[k.1]'(by omega) = 1 then pCols[k.1] 1 else 0) = (u1 : ℝ) := by
          have hlen1' : pCols.length = r1.length := by omega
          rw [← hu1]
          refine Eq.trans ?_ (Fin.sum_congr' (fun k : Fin r1.length =>
            if pAssign[k.1]'(by omega) = 1 then (r1[k.1] : ℝ) else 0) hlen1')
          apply Finset.sum_congr rfl; intro k _
          rw [hcol1 k.1 (by rw [← hlen1']; exact k.2)]
          rfl
        have h0_eq : ∀ b, bundleValue (listToVal res.1) b A b =
            bundleValue (listToVal (pCols ++ suf)) b (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) b := by
          intro b
          unfold bundleValue bundle
          simp only [Finset.sum_filter]
          have hlen_res : (pCols ++ suf).length = res.1.length := (congrArg List.length hres1).symm
          rw [← Fin.sum_congr' (fun e : Fin res.1.length => if A e = b then (listToVal res.1) b e else 0) hlen_res]
          apply Finset.sum_congr rfl; intro e _
          dsimp only [listToVal, Fin.cast]
          rw [list_getElem_of_eq hres1 e.1 (by rw [hres1]; exact e.2) e.2]
        have hb0 : bundleValue (listToVal res.1) 0 A 0 ≤ ((u0 + p00 + p01 : ℕ) : ℝ) := by
          rw [h0_eq 0]
          have h := prefix_bundle_le (cols := pCols) (suf := suf)
            (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) (by omega)
            (fun k hk => hagree k hk) 0 u0 hu0_cols (p00 + p01 : ℝ) (by
              dsimp only
              have hle_sum : ∑ k : Fin suf.length,
                  (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left k.2 _⟩ = 0
                    then suf[k.1] 0 else 0) ≤ ∑ k : Fin suf.length, suf[k.1] 0 := by
                apply Finset.sum_le_sum; intro k _
                split_ifs
                · exact le_refl _
                · exact hsuf_nonneg _ (List.getElem_mem _) 0
              have hsum4 : ∑ k : Fin suf.length, suf[k.1] 0 = p00 + p01 := by
                have hlen4 : suf.length = 4 := rfl
                have : ∑ k : Fin suf.length, suf[k.1] 0 =
                    ∑ k : Fin 4, (suf[k.1]'(by rw [hlen4]; exact k.2)) 0 :=
                  Fin.sum_congr' (fun k : Fin 4 => (suf[k.1]'(by rw [hlen4]; exact k.2)) 0) hlen4
                rw [this, Fin.sum_univ_four]
                simp [suf]
              linarith)
          exact h.trans_eq (by push_cast; ring)
        have hb1 : bundleValue (listToVal res.1) 1 A 1 ≤ ((u1 + p10 + p11 : ℕ) : ℝ) := by
          rw [h0_eq 1]
          have h := prefix_bundle_le (cols := pCols) (suf := suf)
            (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) (by omega)
            (fun k hk => hagree k hk) 1 u1 hu1_cols (p10 + p11 : ℝ) (by
              dsimp only
              have hle_sum : ∑ k : Fin suf.length,
                  (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left k.2 _⟩ = 1
                    then suf[k.1] 1 else 0) ≤ ∑ k : Fin suf.length, suf[k.1] 1 := by
                apply Finset.sum_le_sum; intro k _
                split_ifs
                · exact le_refl _
                · exact hsuf_nonneg _ (List.getElem_mem _) 1
              have hsum4 : ∑ k : Fin suf.length, suf[k.1] 1 = p10 + p11 := by
                have hlen4 : suf.length = 4 := rfl
                have : ∑ k : Fin suf.length, suf[k.1] 1 =
                    ∑ k : Fin 4, (suf[k.1]'(by rw [hlen4]; exact k.2)) 1 :=
                  Fin.sum_congr' (fun k : Fin 4 => (suf[k.1]'(by rw [hlen4]; exact k.2)) 1) hlen4
                rw [this, Fin.sum_univ_four]
                simp [suf]
              linarith)
          exact h.trans_eq (by push_cast; ring)
        have hcapR : (min (u0 + p00 + p01) (u1 + p10 + p11) : ℝ) ≤ 40 := by exact_mod_cast hcap
        exact le_trans (min_le_min hb0 hb1) (by push_cast; exact hcapR)
    | shared x0 p0 x1 p1 m0 m1 =>
      simp only [checkHalfTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hchk0, hchk1⟩, hcap0⟩, hcap1⟩
      dsimp only [halfTreeToArrival, ArrivalTree.runAux]
      set suf : List (Fin 2 → ℝ) := [![(x0 : ℝ), (x1 : ℝ)], ![(p0 : ℝ), 0], ![0, (p1 : ℝ)]]
      rcases runListOnline_length alg adv pCols pAssign suf with ⟨hres1, hres2, hres3⟩
      have hsuf_nonneg : ∀ c ∈ suf, ∀ i : Fin 2, 0 ≤ c i := by
        intro c hc i
        simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> fin_cases i <;> simp
      have hcols_nonneg : ∀ i e, 0 ≤ (listToVal (runListOnline alg adv pCols pAssign suf).1) i e := by
        intro i e
        dsimp only [listToVal]
        rw [list_getElem_of_eq hres1 e.1 e.2 (by rw [← hres1]; exact e.2)]
        by_cases hk : e.1 < pCols.length
        · rw [List.getElem_append_left hk]; exact hnonneg e.1 hk i
        · rw [List.getElem_append_right (Nat.le_of_not_lt hk)]
          exact hsuf_nonneg _ (List.getElem_mem _) i
      refine ⟨hcols_nonneg, ?_, ?_, ?_⟩
      · rw [listToVal_goodsMMS_coord]
        have hlen_res : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + suf.length := by
          rw [hres1, List.length_append]
        let ι : Fin (r0 ++ [x0, p0]).length → Fin (runListOnline alg adv pCols pAssign suf).1.length :=
          fun e => ⟨e.1, by rw [hlen_res, hlen]; have := e.2; simp [suf] at this ⊢; omega⟩
        apply goodsMMS_row_eq_64_emb _ (r0 ++ [x0, p0]) m0 ι
          (fun a b h => Fin.ext (by simpa [ι] using h))
        · intro e
          dsimp only [listToVal, ι]
          rw [list_getElem_of_eq hres1 e.1 (by exact (ι e).2) (by rw [← hres1]; exact (ι e).2)]
          by_cases hk : e.1 < r0.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hk]
            exact hcol0 e.1 hk
          · have hk' : e.1 = r0.length ∨ e.1 = r0.length + 1 := by
              have := e.2; simp at this; omega
            rcases hk' with h0 | h1
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hs0 : ∀ (a b : ℕ) (_ : a = 0) (_ : b = 0) (ha : a < suf.length) (hb : b < [x0, p0].length),
                  (suf[a]'ha) 0 = (([x0, p0][b]'hb) : ℝ) := by
                intro a b ha hb _ _; subst ha; subst hb; simp [suf]
              exact hs0 (e.1 - pCols.length) (e.1 - r0.length) (by omega) (by omega) _ _
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hs1 : ∀ (a b : ℕ) (_ : a = 1) (_ : b = 1) (ha : a < suf.length) (hb : b < [x0, p0].length),
                  (suf[a]'ha) 0 = (([x0, p0][b]'hb) : ℝ) := by
                intro a b ha hb _ _; subst ha; subst hb; simp [suf]
              exact hs1 (e.1 - pCols.length) (e.1 - r0.length) (by omega) (by omega) _ _
        · intro e he
          dsimp only [listToVal]
          rw [list_getElem_of_eq hres1 e.1 e.2 (by rw [← hres1]; exact e.2)]
          have hge : r0.length + 2 ≤ e.1 := by
            by_contra hlt
            apply he
            refine Finset.mem_image.mpr ⟨⟨e.1, by simp; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          have hlt3 : e.1 - pCols.length < 3 := by
            have he2 := e.isLt
            have : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + 3 := by
              rw [hres1, List.length_append]; simp [suf]
            omega
          rw [List.getElem_append_right (by omega)]
          have hs2 : ∀ (idx : ℕ) (_ : idx = 2) (hidx : idx < suf.length), (suf[idx]'hidx) 0 = 0 := by
            intro idx h _; subst h; simp [suf]
          exact hs2 (e.1 - pCols.length) (by omega) _
        · exact hchk0
      · rw [listToVal_goodsMMS_coord]
        let ι : Fin (r1 ++ [x1, p1]).length → Fin (runListOnline alg adv pCols pAssign suf).1.length :=
          fun e => ⟨if e.1 ≤ r1.length then e.1 else e.1 + 1, by
            have he2 : e.1 < r1.length + 2 := by simpa [List.length_append] using e.isLt
            have hlen_res : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + 3 := by
              rw [hres1, List.length_append]; simp [suf]
            rw [hlen_res, hlen]
            split_ifs <;> omega⟩
        apply goodsMMS_row_eq_64_emb _ (r1 ++ [x1, p1]) m1 ι
        · intro a b hab
          ext
          by_cases ha : a.1 ≤ r1.length <;> by_cases hb : b.1 ≤ r1.length <;>
            simp [ι, ha, hb] at hab <;> omega
        · intro e
          dsimp only [listToVal, ι]
          by_cases hk : e.1 < r1.length
          · have hk_le : e.1 ≤ r1.length := by omega
            have h_get : ∀ {idx : ℕ} (_ : idx = e.1) (h1 : idx < (pCols ++ suf).length),
                ((pCols ++ suf)[idx]'h1) 1 = (r1[e.1]'hk : ℝ) := by
              intro idx h h1; subst h; rw [List.getElem_append_left (by omega)]; exact hcol1 e.1 hk
            have h_l : ((pCols ++ suf)[(ι e).1]'(by rw [← hres1]; exact (ι e).2)) 1 =
                (((r1 ++ [x1, p1])[e.1]'e.2) : ℝ) := by
              rw [List.getElem_append_left hk]
              exact h_get (ite_eq_left_iff.mpr (fun h => absurd hk_le h)) _
            exact (congrArg (fun x => x 1) (list_getElem_of_eq hres1 (ι e).1 (ι e).2 _)).trans h_l
          · have hk' : e.1 = r1.length ∨ e.1 = r1.length + 1 := by
              have := e.2; simp at this; omega
            rcases hk' with h0 | h1
            · have hk_le : e.1 ≤ r1.length := by omega
              have h_get : ∀ {idx : ℕ} (_ : idx = e.1) (h1 : idx < (pCols ++ suf).length),
                  ((pCols ++ suf)[idx]'h1) 1 = (([x1, p1][e.1 - r1.length]'(by simp; omega)) : ℝ) := by
                intro idx h h1; subst h; rw [List.getElem_append_right (by omega)]
                have hs0 : ∀ (a b : ℕ) (_ : a = 0) (_ : b = 0) (ha : a < suf.length) (hb : b < [x1, p1].length),
                    (suf[a]'ha) 1 = (([x1, p1][b]'hb) : ℝ) := by
                  intro a b ha hb _ _; subst ha; subst hb; simp [suf]
                exact hs0 (e.1 - pCols.length) (e.1 - r1.length) (by omega) (by omega) _ _
              have h_l : ((pCols ++ suf)[(ι e).1]'(by rw [← hres1]; exact (ι e).2)) 1 =
                  (((r1 ++ [x1, p1])[e.1]'e.2) : ℝ) := by
                have hge_r1 : r1.length ≤ e.1 := by omega
                rw [List.getElem_append_right hge_r1]
                exact h_get (ite_eq_left_iff.mpr (fun h => absurd hk_le h)) _
              exact (congrArg (fun x => x 1) (list_getElem_of_eq hres1 (ι e).1 (ι e).2 _)).trans h_l
            · have hk_nle : ¬ (e.1 ≤ r1.length) := by omega
              have h_get : ∀ {idx : ℕ} (_ : idx = e.1 + 1) (h1 : idx < (pCols ++ suf).length),
                  ((pCols ++ suf)[idx]'h1) 1 = (([x1, p1][e.1 - r1.length]'(by simp; omega)) : ℝ) := by
                intro idx h h1; subst h; rw [List.getElem_append_right (by omega)]
                have hs2 : ∀ (a b : ℕ) (_ : a = 2) (_ : b = 1) (ha : a < suf.length) (hb : b < [x1, p1].length),
                    (suf[a]'ha) 1 = (([x1, p1][b]'hb) : ℝ) := by
                  intro a b ha hb _ _; subst ha; subst hb; simp [suf]
                exact hs2 (e.1 + 1 - pCols.length) (e.1 - r1.length) (by omega) (by omega) _ _
              have h_l : ((pCols ++ suf)[(ι e).1]'(by rw [← hres1]; exact (ι e).2)) 1 =
                  (((r1 ++ [x1, p1])[e.1]'e.2) : ℝ) := by
                have hge_r1 : r1.length ≤ e.1 := by omega
                rw [List.getElem_append_right hge_r1]
                exact h_get (ite_eq_right_iff.mpr (fun h => absurd h hk_nle)) _
              exact (congrArg (fun x => x 1) (list_getElem_of_eq hres1 (ι e).1 (ι e).2 _)).trans h_l
        · intro e he
          dsimp only [listToVal]
          rw [list_getElem_of_eq hres1 e.1 e.2 (by rw [← hres1]; exact e.2)]
          have heq1 : e.1 - pCols.length = 1 := by
            by_contra hne
            apply he
            by_cases hlt : e.1 ≤ pCols.length
            · have hlt' : e.1 ≤ r1.length := by omega
              refine Finset.mem_image.mpr ⟨⟨e.1, by simp; omega⟩, Finset.mem_univ _, Fin.ext (by simp [ι, hlt'])⟩
            · have hlt3 : e.1 < pCols.length + 3 := by
                have he2 := e.isLt
                have : (runListOnline alg adv pCols pAssign suf).1.length = pCols.length + 3 := by
                  rw [hres1, List.length_append]; simp [suf]
                omega
              have heq2 : e.1 = pCols.length + 2 := by omega
              refine Finset.mem_image.mpr ⟨⟨r1.length + 1, by simp⟩, Finset.mem_univ _, Fin.ext ?_⟩
              have hnle : ¬ (r1.length + 1 ≤ r1.length) := by omega
              simp [ι, hnle]; omega
          rw [List.getElem_append_right (by omega)]
          have hs1 : ∀ (idx : ℕ) (_ : idx = 1) (hidx : idx < suf.length), (suf[idx]'hidx) 1 = 0 := by
            intro idx h _; subst h; simp [suf]
          exact hs1 (e.1 - pCols.length) heq1 _
        · exact hchk1
      · set res := runListOnline alg adv pCols pAssign suf
        set A : Allocation 2 res.1.length := fun e => res.2.getD e.1 (alg.choose adv 0 (fun _ _ => 0))
        have hagree : ∀ k (hk : k < pCols.length), A ⟨k, by rw [hres1]; simp; omega⟩ = pAssign[k]'(by omega) := by
          intro k hk
          have hk' : k < pAssign.length := by omega
          simp only [A, List.getD_eq_getElem?_getD, hres3 k hk', List.getElem?_eq_getElem hk', Option.getD_some]
        have hu0_cols : (∑ k : Fin pCols.length, if pAssign[k.1]'(by omega) = 0 then pCols[k.1] 0 else 0) = (u0 : ℝ) := by
          rw [← hu0]
          refine Eq.trans ?_ (Fin.sum_congr' (fun k : Fin r0.length =>
            if pAssign[k.1]'(by omega) = 0 then (r0[k.1] : ℝ) else 0) hlen)
          apply Finset.sum_congr rfl; intro k _
          rw [hcol0 k.1 (by rw [← hlen]; exact k.2)]
          rfl
        have hu1_cols : (∑ k : Fin pCols.length, if pAssign[k.1]'(by omega) = 1 then pCols[k.1] 1 else 0) = (u1 : ℝ) := by
          have hlen1' : pCols.length = r1.length := by omega
          rw [← hu1]
          refine Eq.trans ?_ (Fin.sum_congr' (fun k : Fin r1.length =>
            if pAssign[k.1]'(by omega) = 1 then (r1[k.1] : ℝ) else 0) hlen1')
          apply Finset.sum_congr rfl; intro k _
          rw [hcol1 k.1 (by rw [← hlen1']; exact k.2)]
          rfl
        have h0_eq : ∀ b, bundleValue (listToVal res.1) b A b =
            bundleValue (listToVal (pCols ++ suf)) b (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) b := by
          intro b
          unfold bundleValue bundle
          simp only [Finset.sum_filter]
          have hlen_res : (pCols ++ suf).length = res.1.length := (congrArg List.length hres1).symm
          rw [← Fin.sum_congr' (fun e : Fin res.1.length => if A e = b then (listToVal res.1) b e else 0) hlen_res]
          apply Finset.sum_congr rfl; intro e _
          dsimp only [listToVal, Fin.cast]
          rw [list_getElem_of_eq hres1 e.1 (by rw [hres1]; exact e.2) e.2]
        set c_common := A ⟨pCols.length, by rw [hres1, List.length_append]; simp [suf]⟩
        rcases (show c_common = 0 ∨ c_common = 1 from by omega) with c_common_eq | c_common_eq
        · have hb0 : bundleValue (listToVal res.1) 0 A 0 ≤ ((u0 + p0 + x0 : ℕ) : ℝ) := by
            rw [h0_eq 0]
            have h := prefix_bundle_le (cols := pCols) (suf := suf)
              (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) (by omega)
              (fun k hk => hagree k hk) 0 u0 hu0_cols (p0 + x0 : ℝ) (by
                dsimp only
                have hle_sum : ∑ k : Fin suf.length,
                    (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left k.2 _⟩ = 0
                      then suf[k.1] 0 else 0) ≤ ∑ k : Fin suf.length, suf[k.1] 0 := by
                  apply Finset.sum_le_sum; intro k _
                  split_ifs
                  · exact le_refl _
                  · exact hsuf_nonneg _ (List.getElem_mem _) 0
                have hsum3 : ∑ k : Fin suf.length, suf[k.1] 0 = p0 + x0 := by
                  have hlen3 : suf.length = 3 := rfl
                  have : ∑ k : Fin suf.length, suf[k.1] 0 =
                      ∑ k : Fin 3, (suf[k.1]'(by rw [hlen3]; exact k.2)) 0 :=
                    Fin.sum_congr' (fun k : Fin 3 => (suf[k.1]'(by rw [hlen3]; exact k.2)) 0) hlen3
                  rw [this, Fin.sum_univ_three]
                  simp [suf]; ring
                linarith)
            exact h.trans_eq (by push_cast; ring)
          have hb1 : bundleValue (listToVal res.1) 1 A 1 ≤ ((u1 + p1 : ℕ) : ℝ) := by
            rw [h0_eq 1]
            have h := prefix_bundle_le (cols := pCols) (suf := suf)
              (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) (by omega)
              (fun k hk => hagree k hk) 1 u1 hu1_cols (p1 : ℝ) (by
                dsimp only
                have hlen3 : suf.length = 3 := rfl
                have hrewrite : ∑ k : Fin suf.length,
                    (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left k.2 _⟩ = 1
                      then suf[k.1] 1 else 0) =
                    ∑ k : Fin 3, (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left (by rw [hlen3]; exact k.2) _⟩ = 1
                      then (suf[k.1]'(by rw [hlen3]; exact k.2)) 1 else 0) :=
                  Fin.sum_congr' (fun k : Fin 3 =>
                    if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left (by rw [hlen3]; exact k.2) _⟩ = 1
                    then (suf[k.1]'(by rw [hlen3]; exact k.2)) 1 else 0) hlen3
                rw [hrewrite, Fin.sum_univ_three]
                have hA0 : A ⟨pCols.length + (0 : Fin 3).1, by rw [hres1, List.length_append]; simp [suf]⟩ = 0 := by
                  simpa using c_common_eq
                simp only [hA0]
                have hne01 : ¬ ((0 : Fin 2) = 1) := by decide
                simp only [hne01, ↓reduceIte, zero_add]
                have h1_le : (if A ⟨pCols.length + (1 : Fin 3).1, by rw [hres1, List.length_append]; simp [suf]⟩ = 1
                    then (suf[(1 : Fin 3).1]'(by simp [suf])) 1 else 0) ≤
                    (suf[(1 : Fin 3).1]'(by simp [suf])) 1 := by
                  split_ifs; exact le_refl _; exact hsuf_nonneg _ (List.getElem_mem _) 1
                have h2_le : (if A ⟨pCols.length + (2 : Fin 3).1, by rw [hres1, List.length_append]; simp [suf]⟩ = 1
                    then (suf[(2 : Fin 3).1]'(by simp [suf])) 1 else 0) ≤
                    (suf[(2 : Fin 3).1]'(by simp [suf])) 1 := by
                  split_ifs; exact le_refl _; exact hsuf_nonneg _ (List.getElem_mem _) 1
                have hs12 : (suf[(1 : Fin 3).1]'(by simp [suf])) 1 + (suf[(2 : Fin 3).1]'(by simp [suf])) 1 = p1 := by
                  simp [suf]
                linarith)
            exact h.trans_eq (by push_cast; ring)
          have hcapR : (min (u0 + p0 + x0) (u1 + p1) : ℝ) ≤ 40 := by exact_mod_cast hcap0
          exact le_trans (min_le_min hb0 hb1) (by push_cast; exact hcapR)
        · have hb0 : bundleValue (listToVal res.1) 0 A 0 ≤ ((u0 + p0 : ℕ) : ℝ) := by
            rw [h0_eq 0]
            have h := prefix_bundle_le (cols := pCols) (suf := suf)
              (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) (by omega)
              (fun k hk => hagree k hk) 0 u0 hu0_cols (p0 : ℝ) (by
                dsimp only
                have hlen3 : suf.length = 3 := rfl
                have hrewrite : ∑ k : Fin suf.length,
                    (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left k.2 _⟩ = 0
                      then suf[k.1] 0 else 0) =
                    ∑ k : Fin 3, (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left (by rw [hlen3]; exact k.2) _⟩ = 0
                      then (suf[k.1]'(by rw [hlen3]; exact k.2)) 0 else 0) :=
                  Fin.sum_congr' (fun k : Fin 3 =>
                    if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left (by rw [hlen3]; exact k.2) _⟩ = 0
                    then (suf[k.1]'(by rw [hlen3]; exact k.2)) 0 else 0) hlen3
                rw [hrewrite, Fin.sum_univ_three]
                have hA1 : A ⟨pCols.length + (0 : Fin 3).1, by rw [hres1, List.length_append]; simp [suf]⟩ = 1 := by
                  simpa using c_common_eq
                simp only [hA1]
                have hne10 : ¬ ((1 : Fin 2) = 0) := by decide
                simp only [hne10, ↓reduceIte, zero_add]
                have h1_le : (if A ⟨pCols.length + (1 : Fin 3).1, by rw [hres1, List.length_append]; simp [suf]⟩ = 0
                    then (suf[(1 : Fin 3).1]'(by simp [suf])) 0 else 0) ≤
                    (suf[(1 : Fin 3).1]'(by simp [suf])) 0 := by
                  split_ifs; exact le_refl _; exact hsuf_nonneg _ (List.getElem_mem _) 0
                have h2_le : (if A ⟨pCols.length + (2 : Fin 3).1, by rw [hres1, List.length_append]; simp [suf]⟩ = 0
                    then (suf[(2 : Fin 3).1]'(by simp [suf])) 0 else 0) ≤
                    (suf[(2 : Fin 3).1]'(by simp [suf])) 0 := by
                  split_ifs; exact le_refl _; exact hsuf_nonneg _ (List.getElem_mem _) 0
                have hs12 : (suf[(1 : Fin 3).1]'(by simp [suf])) 0 + (suf[(2 : Fin 3).1]'(by simp [suf])) 0 = p0 := by
                  simp [suf]
                linarith)
            exact h.trans_eq (by push_cast; ring)
          have hb1 : bundleValue (listToVal res.1) 1 A 1 ≤ ((u1 + p1 + x1 : ℕ) : ℝ) := by
            rw [h0_eq 1]
            have h := prefix_bundle_le (cols := pCols) (suf := suf)
              (fun e => A ⟨e.1, by rw [hres1]; exact e.2⟩) (by omega)
              (fun k hk => hagree k hk) 1 u1 hu1_cols (p1 + x1 : ℝ) (by
                dsimp only
                have hle_sum : ∑ k : Fin suf.length,
                    (if A ⟨pCols.length + k.1, by rw [hres1, List.length_append]; exact Nat.add_lt_add_left k.2 _⟩ = 1
                      then suf[k.1] 1 else 0) ≤ ∑ k : Fin suf.length, suf[k.1] 1 := by
                  apply Finset.sum_le_sum; intro k _
                  split_ifs
                  · exact le_refl _
                  · exact hsuf_nonneg _ (List.getElem_mem _) 1
                have hsum3 : ∑ k : Fin suf.length, suf[k.1] 1 = p1 + x1 := by
                  have hlen3 : suf.length = 3 := rfl
                  have : ∑ k : Fin suf.length, suf[k.1] 1 =
                      ∑ k : Fin 3, (suf[k.1]'(by rw [hlen3]; exact k.2)) 1 :=
                    Fin.sum_congr' (fun k : Fin 3 => (suf[k.1]'(by rw [hlen3]; exact k.2)) 1) hlen3
                  rw [this, Fin.sum_univ_three]
                  simp [suf]; ring
                linarith)
            exact h.trans_eq (by push_cast; ring)
          have hcapR : (min (u0 + p0) (u1 + p1 + x1) : ℝ) ≤ 40 := by exact_mod_cast hcap1
          exact le_trans (min_le_min hb0 hb1) (by push_cast; exact hcapR)

noncomputable def swapAlg {Adv : Type*} (alg : OnlineAllocator 2 Adv) : OnlineAllocator 2 Adv :=
  ⟨fun adv k cols => Equiv.swap 0 1 (alg.choose adv k (fun s => swapVec (cols s)))⟩

theorem choose_congr {n : ℕ} {Adv : Type*} (alg : OnlineAllocator n Adv) (adv : Adv)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (f₁ : Fin (k₁ + 1) → Fin n → ℝ) (f₂ : Fin (k₂ + 1) → Fin n → ℝ)
    (hf : ∀ s : Fin (k₁ + 1), f₁ s = f₂ ⟨s.1, hk ▸ s.2⟩) :
    alg.choose adv k₁ f₁ = alg.choose adv k₂ f₂ := by
  subst hk
  congr 1
  funext s
  exact hf s

theorem runListOnline_swap {Adv : Type*} (alg : OnlineAllocator 2 Adv) (adv : Adv)
    (pCols : List (Fin 2 → ℝ)) (pAssign : List (Fin 2)) (suf : List (Fin 2 → ℝ)) :
    runListOnline alg adv (pCols.map swapVec) (pAssign.map (Equiv.swap 0 1)) (suf.map swapVec) =
      let res := runListOnline (swapAlg alg) adv pCols pAssign suf
      (res.1.map swapVec, res.2.map (Equiv.swap 0 1)) := by
  induction suf generalizing pCols pAssign with
  | nil => simp [runListOnline]
  | cons c cs ih =>
    simp only [List.map_cons, runListOnline]
    have hch : alg.choose adv (pCols.map swapVec).length (fun s =>
          if h : s.1 < (pCols.map swapVec).length then (pCols.map swapVec)[s.1] else swapVec c) =
        Equiv.swap 0 1 ((swapAlg alg).choose adv pCols.length (fun s =>
          if h : s.1 < pCols.length then pCols[s.1] else c)) := by
      dsimp only [swapAlg]
      rw [Equiv.swap_apply_self]
      apply choose_congr alg adv (List.length_map _)
      intro s
      by_cases h1 : s.1 < (pCols.map swapVec).length <;> by_cases h2 : s.1 < pCols.length
      · simp [h2]
      · simp only [List.length_map] at h1; omega
      · simp only [List.length_map] at h1; omega
      · simp [h2]
    rw [hch]
    simpa [List.map_append] using ih (pCols ++ [c]) (pAssign ++ [(swapAlg alg).choose adv pCols.length
      (fun s => if h : s.1 < pCols.length then pCols[s.1] else c)])

theorem runAux_swap {Adv : Type*} (alg : OnlineAllocator 2 Adv) (adv : Adv)
    (pCols : List (Fin 2 → ℝ)) (pAssign : List (Fin 2)) (T : ArrivalTree 2) :
    ArrivalTree.runAux alg adv (pCols.map swapVec) (pAssign.map (Equiv.swap 0 1)) (swapArrivalTree T) =
      let res := ArrivalTree.runAux (swapAlg alg) adv pCols pAssign T
      (res.1.map swapVec, res.2.map (Equiv.swap 0 1)) := by
  induction T generalizing pCols pAssign with
  | leaf suf =>
    simp only [swapArrivalTree, ArrivalTree.runAux]
    exact runListOnline_swap alg adv pCols pAssign suf
  | node col next ih =>
    simp only [swapArrivalTree, ArrivalTree.runAux]
    have hch : alg.choose adv (pCols.map swapVec).length (fun s =>
          if h : s.1 < (pCols.map swapVec).length then (pCols.map swapVec)[s.1] else swapVec col) =
        Equiv.swap 0 1 ((swapAlg alg).choose adv pCols.length (fun s =>
          if h : s.1 < pCols.length then pCols[s.1] else col)) := by
      dsimp only [swapAlg]
      rw [Equiv.swap_apply_self]
      apply choose_congr alg adv (List.length_map _)
      intro s
      by_cases h1 : s.1 < (pCols.map swapVec).length <;> by_cases h2 : s.1 < pCols.length
      · simp [h2]
      · simp only [List.length_map] at h1; omega
      · simp only [List.length_map] at h1; omega
      · simp [h2]
    rw [hch, Equiv.swap_apply_self]
    simpa [List.map_append] using ih ((swapAlg alg).choose adv pCols.length
      (fun s => if h : s.1 < pCols.length then pCols[s.1] else col))
      (pCols ++ [col]) (pAssign ++ [(swapAlg alg).choose adv pCols.length
      (fun s => if h : s.1 < pCols.length then pCols[s.1] else col)])

theorem runAux_length {n : ℕ} {Adv : Type*} (alg : OnlineAllocator n Adv) (adv : Adv)
    (pCols : List (Fin n → ℝ)) (pAssign : List (Fin n)) (T : ArrivalTree n)
    (h : pCols.length = pAssign.length) :
    (ArrivalTree.runAux alg adv pCols pAssign T).1.length =
    (ArrivalTree.runAux alg adv pCols pAssign T).2.length := by
  induction T generalizing pCols pAssign with
  | leaf suf =>
    simp only [ArrivalTree.runAux]
    rcases runListOnline_length alg adv pCols pAssign suf with ⟨h1, h2, _⟩
    rw [h1, List.length_append, h2, h]
  | node col next ih =>
    simp only [ArrivalTree.runAux]
    apply ih
    simp [h]

theorem twoAgentTree_main {Adv : Type*} (alg : OnlineAllocator 2 Adv) (adv : Adv) :
    let ⟨_, v, A⟩ := twoAgentTree.run alg adv
    (∀ i e, 0 ≤ v i e) ∧
    goodsMMS v 0 = 64 ∧ goodsMMS v 1 = 64 ∧
    ∃ i : Fin 2, bundleValue v i A i ≤ (5 / 8 : ℝ) * goodsMMS v i := by
  dsimp only [ArrivalTree.run, twoAgentTree, ArrivalTree.runAux]
  generalize alg.choose adv [].length (fun s =>
    if h : s.1 < ([] : List (Fin 2 → ℝ)).length then ([] : List (Fin 2 → ℝ))[s.1] else ![20, 20]) = rootChoice
  generalize hres_top_def : ArrivalTree.runAux alg adv ([] ++ [![20, 20]]) ([] ++ [rootChoice])
    (if rootChoice = 0 then halfTreeToArrival theHalfTree
     else swapArrivalTree (halfTreeToArrival theHalfTree)) = res_top
  have hbase_len : ([![(20 : ℝ), 20]] : List (Fin 2 → ℝ)).length = ([20] : List ℕ).length := rfl
  have hbase_len1 : ([20] : List ℕ).length = ([20] : List ℕ).length := rfl
  have hbase_lenA : ([0] : List (Fin 2)).length = ([20] : List ℕ).length := rfl
  have hbase_col0 : ∀ k (hk : k < ([20] : List ℕ).length),
      (([![(20 : ℝ), 20]] : List (Fin 2 → ℝ))[k]'(by simp at hk; simp [hk])) 0 = (([20] : List ℕ)[k] : ℝ) := by
    intro k hk; simp at hk; subst hk; simp
  have hbase_col1 : ∀ k (hk : k < ([20] : List ℕ).length),
      (([![(20 : ℝ), 20]] : List (Fin 2 → ℝ))[k]'(by simp at hk; simp [hk])) 1 = (([20] : List ℕ)[k] : ℝ) := by
    intro k hk; simp at hk; subst hk; simp
  have hbase_nonneg : ∀ k (hk : k < ([![(20 : ℝ), 20]] : List (Fin 2 → ℝ)).length) (i : Fin 2),
      0 ≤ ([![(20 : ℝ), 20]] : List (Fin 2 → ℝ))[k] i := by
    intro k hk i; simp at hk; subst hk; fin_cases i <;> simp
  have hbase_u0 : (∑ k : Fin ([20] : List ℕ).length,
      if ([0] : List (Fin 2))[k.1]'(by omega) = 0 then (([20] : List ℕ)[k.1] : ℝ) else 0) = (20 : ℕ) := by
    simp
  have hbase_u1 : (∑ k : Fin ([20] : List ℕ).length,
      if ([0] : List (Fin 2))[k.1]'(by omega) = 1 then (([20] : List ℕ)[k.1] : ℝ) else 0) = (0 : ℕ) := by
    simp
  rcases (show rootChoice = 0 ∨ rootChoice = 1 from by omega) with hrc | hrc
  · have hres_eq : res_top = ArrivalTree.runAux alg adv [![20, 20]] [0] (halfTreeToArrival theHalfTree) := by
      rw [← hres_top_def, hrc]
      simp
    clear hres_top_def
    subst hres_eq
    set res0 := ArrivalTree.runAux alg adv [![20, 20]] [0] (halfTreeToArrival theHalfTree)
    set A0 : Allocation 2 res0.1.length := fun e => res0.2.getD e.1 (alg.choose adv 0 (fun _ _ => 0))
    rcases halfTree_runAux_correct alg adv theHalfTree [20] [20] 20 0 [![20, 20]] [0]
      theHalfTree_verified hbase_len hbase_len1 hbase_lenA hbase_col0 hbase_col1
      hbase_nonneg hbase_u0 hbase_u1 with ⟨hnn, hm0, hm1, hmin⟩
    refine ⟨hnn, hm0, hm1, ?_⟩
    rcases le_or_gt (bundleValue (listToVal res0.1) 0 A0 0)
      (bundleValue (listToVal res0.1) 1 A0 1) with h01 | h10
    · refine ⟨0, ?_⟩
      rw [hm0]; rw [min_eq_left h01] at hmin; linarith
    · refine ⟨1, ?_⟩
      rw [hm1]; rw [min_eq_right h10.le] at hmin; linarith
  · have hres_eq : res_top =
        let res := ArrivalTree.runAux (swapAlg alg) adv [![20, 20]] [0] (halfTreeToArrival theHalfTree)
        (res.1.map swapVec, res.2.map (Equiv.swap 0 1)) := by
      rw [← hres_top_def, hrc]
      have hif : (if (1 : Fin 2) = 0 then halfTreeToArrival theHalfTree
          else swapArrivalTree (halfTreeToArrival theHalfTree)) =
          swapArrivalTree (halfTreeToArrival theHalfTree) := by simp
      rw [List.nil_append, List.nil_append, hif]
      have hmap_cols : ([![(20 : ℝ), 20]] : List (Fin 2 → ℝ)) =
          ([![(20 : ℝ), 20]] : List (Fin 2 → ℝ)).map swapVec := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        funext i
        fin_cases i <;> simp [swapVec]
      have hmap_assign : ([1] : List (Fin 2)) = ([0] : List (Fin 2)).map (Equiv.swap 0 1) := by simp
      conv_lhs => rw [hmap_cols, hmap_assign, runAux_swap]
    clear hres_top_def
    generalize hres_def : ArrivalTree.runAux (swapAlg alg) adv [![20, 20]] [0] (halfTreeToArrival theHalfTree) = res
    rw [hres_def] at hres_eq
    dsimp only at hres_eq
    subst hres_eq
    have hlen_res : res.1.length = res.2.length := by
      rw [← hres_def]
      exact runAux_length (swapAlg alg) adv [![20, 20]] [0] (halfTreeToArrival theHalfTree) rfl
    have hcore := halfTree_runAux_correct (swapAlg alg) adv theHalfTree [20] [20] 20 0 [![20, 20]] [0]
      theHalfTree_verified hbase_len hbase_len1 hbase_lenA hbase_col0 hbase_col1
      hbase_nonneg hbase_u0 hbase_u1
    dsimp only at hcore
    rw [hres_def] at hcore
    rcases hcore with ⟨hnn, hm0, hm1, hmin⟩
    have hnn' : ∀ i e, 0 ≤ listToVal (res.1.map swapVec) i e := by
      intro i e; dsimp only [listToVal]; rw [List.getElem_map]; exact hnn (Equiv.swap 0 1 i) ⟨e.1, by simpa using e.isLt⟩
    have hm0' : goodsMMS (listToVal (res.1.map swapVec)) 0 = 64 := by
      rw [listToVal_swap_goodsMMS]; rw [show (Equiv.swap 0 1) (0 : Fin 2) = 1 by decide]; exact hm1
    have hm1' : goodsMMS (listToVal (res.1.map swapVec)) 1 = 64 := by
      rw [listToVal_swap_goodsMMS]; rw [show (Equiv.swap 0 1) (1 : Fin 2) = 0 by decide]; exact hm0
    refine ⟨hnn', hm0', hm1', ?_⟩
    set A' : Allocation 2 (res.1.map swapVec).length :=
      fun e => (res.2.map (Equiv.swap 0 1)).getD e.1 (alg.choose adv 0 (fun _ _ => 0))
    set A : Allocation 2 res.1.length :=
      fun e => res.2.getD e.1 ((swapAlg alg).choose adv 0 (fun _ _ => 0))
    have hbv : ∀ i : Fin 2, bundleValue (listToVal (res.1.map swapVec)) i A' i =
        bundleValue (listToVal res.1) (Equiv.swap 0 1 i) A (Equiv.swap 0 1 i) := by
      intro i
      unfold bundleValue bundle
      simp only [Finset.sum_filter]
      have hml : res.1.length = (res.1.map swapVec).length := (List.length_map _).symm
      rw [← Fin.sum_congr' (fun e => if A' e = i then listToVal (res.1.map swapVec) i e else 0) hml]
      apply Finset.sum_congr rfl
      intro e _
      have he2 : e.1 < res.2.length := by rw [← hlen_res]; exact e.2
      have hA_eq : A' (Fin.cast hml e) = Equiv.swap 0 1 (A e) := by
        simp only [A', A, Fin.val_cast, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem he2, Option.map_some, Option.getD_some]
      have hsw : ∀ a b : Fin 2, (Equiv.swap 0 1 a = b) ↔ (a = Equiv.swap 0 1 b) := by decide
      simp only [hA_eq, hsw, listToVal, List.getElem_map, Fin.val_cast, swapVec]
    rcases le_or_gt (bundleValue (listToVal res.1) 0 A 0) (bundleValue (listToVal res.1) 1 A 1) with h01 | h10
    · refine ⟨1, ?_⟩
      rw [hm1', hbv 1]
      simp only [Equiv.swap_apply_right]
      rw [min_eq_left h01] at hmin
      linarith
    · refine ⟨0, ?_⟩
      rw [hm0', hbv 0]
      simp only [Equiv.swap_apply_left]
      rw [min_eq_right h10.le] at hmin
      linarith

theorem twoAgentTree_valid_mms : twoAgentTree.AllValidMMS (fun _ => 64) := by
  intro Adv alg adv
  rcases twoAgentTree_main alg adv with ⟨hnn, hm0, hm1, _⟩
  refine ⟨hnn, fun i => by fin_cases i <;> assumption⟩

theorem twoAgentTree_upper_bound {Adv : Type*} (alg : OnlineAllocator 2 Adv) (adv : Adv) :
    let ⟨_, v, A⟩ := twoAgentTree.run alg adv
    ∃ i : Fin 2, bundleValue v i A i ≤ (5 / 8 : ℝ) * goodsMMS v i :=
  (twoAgentTree_main alg adv).2.2.2

theorem twoAgentTree_beats_12_19 : (5 / 8 : ℝ) < 12 / 19 := by norm_num
theorem improvement_over_12_19 : (12 / 19 : ℝ) - 5 / 8 = 1 / 152 := by norm_num

end TwoAgentTree

/-! ## Section 4: Oblivious Expected Full-MMS Count (`1` for `n=2`, `2` for `n=3`) -/

section ObliviousFullCount

structure OnlineMachine (n : ℕ) (Adv State : Type*) where
  init : Adv → State
  step : Adv → State → (Fin n → ℝ) → State × Fin n

noncomputable def OnlineMachine.runPrefix {n : ℕ} {Adv State : Type*}
    (M : OnlineMachine n Adv State) (adv : Adv) : (k : ℕ) → (Fin k → Fin n → ℝ) → State
  | 0, _ => M.init adv
  | k + 1, cols =>
    let st := M.runPrefix adv k (fun s => cols (Fin.castSucc s))
    (M.step adv st (cols (Fin.last k))).1

noncomputable def OnlineMachine.toAllocator {n : ℕ} {Adv State : Type*}
    (M : OnlineMachine n Adv State) : OnlineAllocator n Adv where
  choose adv k cols :=
    let st := M.runPrefix adv k (fun s => cols (Fin.castSucc s))
    (M.step adv st (cols (Fin.last k))).2

noncomputable def OnlineMachine.stateAt {n m : ℕ} {Adv State : Type*}
    (M : OnlineMachine n Adv State) (adv : Adv) (v : Valuation n m)
    (k : ℕ) (hk : k ≤ m) : State :=
  M.runPrefix adv k (fun s i => v i ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩)

theorem OnlineMachine.stateAt_zero {n m : ℕ} {Adv State : Type*}
    (M : OnlineMachine n Adv State) (adv : Adv) (v : Valuation n m) :
    M.stateAt adv v 0 (Nat.zero_le m) = M.init adv := rfl

theorem OnlineMachine.stateAt_succ {n m : ℕ} {Adv State : Type*}
    (M : OnlineMachine n Adv State) (adv : Adv) (v : Valuation n m)
    (t : ℕ) (ht : t < m) :
    M.stateAt adv v (t + 1) ht =
      (M.step adv (M.stateAt adv v t (Nat.le_of_lt ht)) (fun i => v i ⟨t, ht⟩)).1 := rfl

theorem OnlineMachine.runOnline_eq {n m : ℕ} {Adv State : Type*}
    (M : OnlineMachine n Adv State) (adv : Adv) (v : Valuation n m) (t : Fin m) :
    runOnline M.toAllocator adv v t =
      (M.step adv (M.stateAt adv v t.1 (Nat.le_of_lt t.2)) (fun i => v i t)).2 := rfl

noncomputable def designatedFullMachine (n : ℕ) (hn : 0 < n) :
    OnlineMachine n (Fin n → ℝ) (Fin n → ℝ) where
  init _ := 0
  step μ loads col := by
    classical
    let p := (n + 1) / 2
    let cand : Finset (Fin n) := Finset.univ.filter fun i => i.1 < p ∧ 0 < μ i ∧ loads i < μ i
    exact if h : cand.Nonempty then
      let pick := Classical.choose (Finset.exists_max_image cand (fun i => col i / μ i) h)
      (Function.update loads pick (loads pick + col pick), pick)
    else
      (Function.update loads ⟨0, hn⟩ (loads ⟨0, hn⟩ + col ⟨0, hn⟩), ⟨0, hn⟩)

noncomputable def designatedFullAlg (n : ℕ) (hn : 0 < n) : OnlineAllocator n (Fin n → ℝ) :=
  (designatedFullMachine n hn).toAllocator

theorem designatedFullAlg_state_loads {n m : ℕ} (hn : 0 < n) (v : Valuation n m)
    (μ : Fin n → ℝ) (k : ℕ) (hk : k ≤ m) (j : Fin n) :
    (designatedFullMachine n hn).stateAt μ v k hk j =
      ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.1 < k ∧
        runOnline (designatedFullAlg n hn) μ v e = j), v j e := by
  classical
  induction k with
  | zero =>
    rw [OnlineMachine.stateAt_zero]
    simp [designatedFullMachine]
  | succ t ih =>
    rw [OnlineMachine.stateAt_succ]
    have ht_lt : t < m := hk
    set st := (designatedFullMachine n hn).stateAt μ v t (Nat.le_of_lt ht_lt)
    set tFin : Fin m := ⟨t, ht_lt⟩
    have hA_t : runOnline (designatedFullAlg n hn) μ v tFin =
        ((designatedFullMachine n hn).step μ st (fun i => v i tFin)).2 :=
      OnlineMachine.runOnline_eq _ _ _ tFin
    have hfilt : Finset.univ.filter (fun e : Fin m => e.1 < t + 1 ∧
          runOnline (designatedFullAlg n hn) μ v e = j) =
        (Finset.univ.filter (fun e : Fin m => e.1 < t ∧
          runOnline (designatedFullAlg n hn) μ v e = j)) ∪
        (if runOnline (designatedFullAlg n hn) μ v tFin = j then {tFin} else ∅) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with heq
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hlt, hAe⟩
          by_cases het : e.1 < t
          · left; exact ⟨het, hAe⟩
          · right; ext; dsimp only [tFin]; omega
        · rintro (⟨hlt, hAe⟩ | rfl)
          · exact ⟨by omega, hAe⟩
          · exact ⟨Nat.lt_succ_self t, heq⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hlt, hAe⟩
          refine ⟨?_, hAe⟩
          by_contra hge
          have he_eq : e = tFin := Fin.ext (by dsimp only [tFin]; omega)
          subst he_eq
          exact heq hAe
        · rintro ⟨hlt, hAe⟩
          exact ⟨by omega, hAe⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun e : Fin m => e.1 < t ∧
          runOnline (designatedFullAlg n hn) μ v e = j))
        (if runOnline (designatedFullAlg n hn) μ v tFin = j then {tFin} else ∅) := by
      split_ifs with heq
      · simp [tFin]
      · exact Finset.disjoint_empty_right _
    rw [hfilt, Finset.sum_union hdisj, ← ih (Nat.le_of_lt ht_lt)]
    have hsum_ite : ∑ x ∈ (if runOnline (designatedFullAlg n hn) μ v tFin = j then {tFin} else ∅), v j x =
        if runOnline (designatedFullAlg n hn) μ v tFin = j then v j tFin else 0 := by
      split_ifs <;> simp
    rw [hsum_ite]
    change ((designatedFullMachine n hn).step μ st (fun i => v i tFin)).1 j =
      st j + if runOnline (designatedFullAlg n hn) μ v tFin = j then v j tFin else 0
    rw [hA_t]
    dsimp only [designatedFullMachine]
    by_cases hcand : (Finset.univ.filter fun i : Fin n => i.1 < (n + 1) / 2 ∧ 0 < μ i ∧ st i < μ i).Nonempty
    · simp only [hcand, ↓reduceDIte]
      set pick := Classical.choose (Finset.exists_max_image _ (fun i => v i tFin / μ i) hcand)
      by_cases hj : pick = j
      · subst hj; simp [Function.update_self]
      · simp [hj, Function.update_of_ne (Ne.symm hj)]
    · simp only [hcand, ↓reduceDIte]
      by_cases hj : (⟨0, hn⟩ : Fin n) = j
      · subst hj; simp [Function.update_self]
      · simp [hj, Function.update_of_ne (Ne.symm hj)]

theorem designatedFullAlg_achieves_half_ceil {n m : ℕ} (hn : 0 < n)
    (v : Valuation n m) (hv : ∀ i e, 0 ≤ v i e) :
    (n + 1) / 2 ≤ fullMMSCount v (runOnline (designatedFullAlg n hn) (goodsMMS v) v) := by
  classical
  set A := runOnline (designatedFullAlg n hn) (goodsMMS v) v
  set μ := goodsMMS v
  let p := (n + 1) / 2
  have hp_le : p ≤ n := by omega
  let Pset : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < p
  have hPset_card : Pset.card = p := by
    have hinj : Function.Injective (fun k : Fin p => (⟨k.1, Nat.lt_of_lt_of_le k.2 hp_le⟩ : Fin n)) := by
      intro a b hab; ext; simpa using hab
    have hEq : Pset = Finset.univ.image (fun k : Fin p => (⟨k.1, Nat.lt_of_lt_of_le k.2 hp_le⟩ : Fin n)) := by
      ext i
      simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hPset_eq : (n + 1) / 2 = Pset.card := hPset_card.symm
  rw [hPset_eq]
  apply Finset.card_le_card
  intro i hi
  simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hlt
  push Not at hlt
  have hμ_nonneg : 0 ≤ μ i := goodsMMS_nonneg v hv i
  have hbv_nonneg : 0 ≤ bundleValue v i A i := bundleValue_nonneg v hv i A i
  have hμ_pos : 0 < μ i := lt_of_le_of_lt hbv_nonneg hlt
  have hst_lt : ∀ t : Fin m, (designatedFullMachine n hn).stateAt μ v t.1 (Nat.le_of_lt t.2) i < μ i := by
    intro t
    rw [designatedFullAlg_state_loads]
    calc ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.1 < t.1 ∧ A e = i), v i e
        ≤ ∑ e ∈ bundle A i, v i e := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩
          · intro e _ _; exact hv i e
      _ < μ i := hlt
  have hstep_prop : ∀ t : Fin m,
      (A t).1 < p ∧ 0 < μ (A t) ∧
      (designatedFullMachine n hn).stateAt μ v t.1 (Nat.le_of_lt t.2) (A t) < μ (A t) ∧
      v i t / μ i ≤ v (A t) t / μ (A t) := by
    intro t
    set st := (designatedFullMachine n hn).stateAt μ v t.1 (Nat.le_of_lt t.2)
    let cand : Finset (Fin n) := Finset.univ.filter fun j => j.1 < p ∧ 0 < μ j ∧ st j < μ j
    have hi_cand : i ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hμ_pos, hst_lt t⟩
    have hne : cand.Nonempty := ⟨i, hi_cand⟩
    have hA_eq : A t = Classical.choose (Finset.exists_max_image cand (fun j => v j t / μ j) hne) := by
      change runOnline (designatedFullAlg n hn) μ v t = _
      unfold designatedFullAlg
      rw [OnlineMachine.runOnline_eq]
      dsimp only [designatedFullMachine]
      dsimp only [cand, st] at hne
      split_ifs with hcand
      · rfl
      · exact absurd hne hcand
    have hspec := Classical.choose_spec (Finset.exists_max_image cand (fun j => v j t / μ j) hne)
    rw [← hA_eq] at hspec
    rcases hspec with ⟨hAt_mem, hAt_max⟩
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hAt_mem
    exact ⟨hAt_mem.1, hAt_mem.2.1, hAt_mem.2.2, hAt_max i hi_cand⟩
  let opp : Finset (Fin n) := Finset.univ.filter fun j => j ≠ i ∧ (bundle A j).Nonempty
  have hopp_lt : ∀ j ∈ opp, j.1 < p := by
    intro j hj
    simp only [opp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj.2 with ⟨e, he⟩
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [← he]
    exact (hstep_prop e).1
  have hopp_card : opp.card ≤ p - 1 := by
    have hsub : opp ⊆ Pset \ {i} := by
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopp_lt j hj⟩, ?_⟩
      simp only [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hj).2.1
    have hmem_i : i ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hmem_i, Finset.card_singleton, hPset_card] at hle
    exact hle
  by_cases hopp_empty : opp = ∅
  · have hAll_i : ∀ e : Fin m, A e = i := by
      intro e
      by_contra hne
      have he_mem : A e ∈ opp :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      rw [hopp_empty] at he_mem
      exact Finset.notMem_empty _ he_mem
    have htot : bundleValue v i A i = ∑ e, v i e := by
      unfold bundleValue bundle
      refine Finset.sum_congr (by ext e; simp [hAll_i e]) fun _ _ => rfl
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) * μ i ≤ ∑ e, v i e := total_ge_n_mul_goodsMMS v i
    have h2 : μ i ≤ (n : ℝ) * μ i := by nlinarith
    linarith
  · have hopp_ne : opp.Nonempty := Finset.nonempty_iff_ne_empty.mpr hopp_empty
    let lastOf : Fin n → Fin m := fun j =>
      if h : (bundle A j).Nonempty then (bundle A j).max' h else ⟨0, by
        rcases hopp_ne with ⟨j0, hj0⟩
        rcases (Finset.mem_filter.mp hj0).2.2 with ⟨e0, _⟩
        exact Fin.pos e0⟩
    let S : Finset (Fin m) := opp.image lastOf
    have hS_card : S.card ≤ opp.card := Finset.card_image_le
    have hS_lt_n : S.card < n := by omega
    have hlast_prop : ∀ j ∈ opp, lastOf j ∈ bundle A j := by
      intro j hj
      have hne : (bundle A j).Nonempty := (Finset.mem_filter.mp hj).2.2
      simp only [lastOf, hne, ↓reduceDIte]
      exact Finset.max'_mem _ hne
    have hopp_bound : ∀ j ∈ opp, ∑ e ∈ (bundle A j) \ {lastOf j}, v i e < μ i := by
      intro j hj
      have hne : (bundle A j).Nonempty := (Finset.mem_filter.mp hj).2.2
      have hlast_mem := hlast_prop j hj
      have hA_last : A (lastOf j) = j := (Finset.mem_filter.mp hlast_mem).2
      have hprop_last := hstep_prop (lastOf j)
      rw [hA_last] at hprop_last
      rcases hprop_last with ⟨_, hμj_pos, hst_j_lt, _⟩
      have hsub_j : (bundle A j) \ {lastOf j} ⊆
          Finset.univ.filter (fun e : Fin m => e.1 < (lastOf j).1 ∧ A e = j) := by
        intro e he
        rw [Finset.mem_sdiff, Finset.mem_singleton] at he
        have he_b := (Finset.mem_filter.mp he.1).2
        have he_le : e ≤ lastOf j := by
          simp only [lastOf, hne, ↓reduceDIte] at he ⊢
          exact Finset.le_max' _ _ he.1
        have he_lt : e < lastOf j := lt_of_le_of_ne he_le he.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_lt, he_b⟩
      have hsum_j : ∑ e ∈ (bundle A j) \ {lastOf j}, v j e < μ j := by
        calc ∑ e ∈ (bundle A j) \ {lastOf j}, v j e
            ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.1 < (lastOf j).1 ∧ A e = j), v j e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_j fun e _ _ => hv j e
          _ = (designatedFullMachine n hn).stateAt μ v (lastOf j).1 (Nat.le_of_lt (lastOf j).2) j :=
              (designatedFullAlg_state_loads hn v μ _ _ j).symm
          _ < μ j := hst_j_lt
      have hle_ratio : ∑ e ∈ (bundle A j) \ {lastOf j}, v i e ≤
          (μ i / μ j) * ∑ e ∈ (bundle A j) \ {lastOf j}, v j e := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro e he
        have he_b : A e = j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
        have hratio := (hstep_prop e).2.2.2
        rw [he_b] at hratio
        rw [div_le_div_iff₀ hμ_pos hμj_pos] at hratio
        calc v i e = (μ i / μ j) * (v i e * μ j / μ i) := by field_simp [hμ_pos.ne', hμj_pos.ne']
          _ ≤ (μ i / μ j) * v j e := by
              gcongr
              rw [div_le_iff₀ hμ_pos]
              linarith
      calc ∑ e ∈ (bundle A j) \ {lastOf j}, v i e
          ≤ (μ i / μ j) * ∑ e ∈ (bundle A j) \ {lastOf j}, v j e := hle_ratio
        _ < (μ i / μ j) * μ j := mul_lt_mul_of_pos_left hsum_j (div_pos hμ_pos hμj_pos)
        _ = μ i := div_mul_cancel₀ _ hμj_pos.ne'
    have hcover : Finset.univ \ S ⊆ bundle A i ∪ opp.biUnion (fun j => (bundle A j) \ {lastOf j}) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_cases hei : A e = i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨A e, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
          rw [Finset.mem_singleton]
          intro heq
          apply he.2
          rw [heq]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei,
            ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)
    have hdel : ((n - S.card : ℕ) : ℝ) * μ i ≤ ∑ e ∈ Finset.univ \ S, v i e :=
      deletion_lemma v hv i S hS_lt_n
    have hupper : ∑ e ∈ Finset.univ \ S, v i e < (1 + opp.card : ℝ) * μ i := by
      calc ∑ e ∈ Finset.univ \ S, v i e
          ≤ ∑ e ∈ bundle A i ∪ opp.biUnion (fun j => (bundle A j) \ {lastOf j}), v i e :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun e _ _ => hv i e
        _ ≤ (∑ e ∈ bundle A i, v i e) + ∑ e ∈ opp.biUnion (fun j => (bundle A j) \ {lastOf j}), v i e := by
            rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
            exact add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun e _ _ => hv i e))
        _ ≤ bundleValue v i A i + ∑ j ∈ opp, ∑ e ∈ (bundle A j) \ {lastOf j}, v i e := by
            refine add_le_add (le_refl _) ?_
            induction opp using Finset.induction_on with
            | empty =>
              rw [Finset.biUnion_empty, Finset.sum_empty, Finset.sum_empty]
            | @insert j s hjs ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert hjs]
              calc ∑ e ∈ (bundle A j \ {lastOf j}) ∪ s.biUnion (fun k => bundle A k \ {lastOf k}), v i e
                  ≤ ∑ e ∈ bundle A j \ {lastOf j}, v i e +
                      ∑ e ∈ s.biUnion (fun k => bundle A k \ {lastOf k}), v i e := by
                    rw [← Finset.union_sdiff_self_eq_union,
                      Finset.sum_union disjoint_sdiff_self_right]
                    exact add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                      (fun e _ _ => hv i e))
                _ ≤ _ := add_le_add (le_refl _) ih
        _ < μ i + ∑ _ ∈ opp, μ i := by
            apply add_lt_add hlt
            exact Finset.sum_lt_sum_of_nonempty hopp_ne hopp_bound
        _ = (1 + opp.card : ℝ) * μ i := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcmp : ((n - S.card : ℕ) : ℝ) < (1 + opp.card : ℝ) := by
      nlinarith
    have hcmp_nat : n - S.card < 1 + opp.card := by exact_mod_cast hcmp
    omega

/-! ### Hidden-Split Oblivious Upper Bound and Optimality at n=2, 3 -/

def hiddenSplitCols (n K : ℕ) (j : Fin K) : Fin (2 * (K - 1) + n) → Fin n → ℝ :=
  fun t _ =>
    let s := 2 * (K - 1)
    let D := s + 1
    if t.1 < s then 1
    else if t.1 = s then ((D - j.1 : ℕ) : ℝ)
    else if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ)
    else (D : ℝ)

def hiddenSplitVal (n K : ℕ) (j : Fin K) : Valuation n (2 * (K - 1) + n) :=
  fun i t => hiddenSplitCols n K j t i

theorem hiddenSplitVal_nonneg (n K : ℕ) (j : Fin K) (i : Fin n)
    (t : Fin (2 * (K - 1) + n)) : 0 ≤ hiddenSplitVal n K j i t := by
  dsimp only [hiddenSplitVal, hiddenSplitCols]
  split_ifs <;> positivity

def hiddenSplit_P (n K : ℕ) (hn : 2 ≤ n) (j : Fin K) :
    Allocation n (2 * (K - 1) + n) := fun t =>
  let s := 2 * (K - 1)
  if t.1 < j.1 then ⟨0, by omega⟩
  else if t.1 < s then ⟨1, by omega⟩
  else if t.1 = s then ⟨0, by omega⟩
  else if t.1 = s + 1 then ⟨1, by omega⟩
  else ⟨t.1 - s, by have := t.2; omega⟩

theorem hiddenSplit_equipartition (n K : ℕ) (hn : 2 ≤ n) (hK : 2 ≤ K) (j : Fin K) (i : Fin n) :
    ∀ b : Fin n, bundleValue (hiddenSplitVal n K j) i (hiddenSplit_P n K hn j) b =
      ((2 * (K - 1) + 1 : ℕ) : ℝ) := by
  set s := 2 * (K - 1)
  set D := s + 1
  set P := hiddenSplit_P n K hn j
  intro b
  unfold bundleValue bundle hiddenSplitVal hiddenSplitCols
  simp only [Finset.sum_filter]
  have hj_le : j.1 ≤ K - 1 := by omega
  have hj_le_s : j.1 ≤ s := by omega
  by_cases hb0 : b.1 = 0
  · have hb_eq : b = ⟨0, by omega⟩ := Fin.ext hb0
    rw [hb_eq]
    have hsum : (∑ t : Fin (s + n), if P t = ⟨0, by omega⟩ then
          (if t.1 < s then (1 : ℝ) else if t.1 = s then ((D - j.1 : ℕ) : ℝ)
          else if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ) else (D : ℝ)) else 0) =
        (∑ t : Fin (s + n), if t.1 < j.1 then (1 : ℝ) else 0) + ((D - j.1 : ℕ) : ℝ) := by
      have hsplit : (∑ t : Fin (s + n), if P t = ⟨0, by omega⟩ then
            (if t.1 < s then (1 : ℝ) else if t.1 = s then ((D - j.1 : ℕ) : ℝ)
            else if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ) else (D : ℝ)) else 0) =
          ∑ t : Fin (s + n), ((if t.1 < j.1 then (1 : ℝ) else 0) +
            (if t.1 = s then ((D - j.1 : ℕ) : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [P, hiddenSplit_P]
        have hs : 2 * (K - 1) = s := rfl
        simp only [hs]
        by_cases h1 : t.1 < j.1
        · have h1s : t.1 < s := lt_of_lt_of_le h1 hj_le_s
          have h1ns : t.1 ≠ s := h1s.ne
          simp only [h1, h1s, h1ns, ↓reduceIte, add_zero]
        · by_cases h2 : t.1 < s
          · have h2ns : t.1 ≠ s := h2.ne
            have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
            simp only [h1, h2, h2ns, hne10, ↓reduceIte, add_zero]
          · by_cases h3 : t.1 = s
            · have hss : ¬ (s < s) := Nat.lt_irrefl s
              have hsj : ¬ (s < j.1) := by dsimp only [s] at *; omega
              simp only [h3, hsj, hss, ↓reduceIte, zero_add]
            · by_cases h4 : t.1 = s + 1
              · have hs1 : ¬ (s + 1 < s) := by omega
                have hs1e : s + 1 ≠ s := by omega
                have hs1j : ¬ (s + 1 < j.1) := by dsimp only [s] at *; omega
                have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
                simp only [h4, hs1j, hs1, hs1e, hne10, ↓reduceIte, add_zero]
              · have hge2 : t.1 - s ≠ 0 := by dsimp only [s] at *; omega
                simp only [h1, h2, h3, h4, Fin.mk.injEq, hge2, ↓reduceIte, add_zero]
      rw [hsplit, Finset.sum_add_distrib]
      congr 1
      have huniq : ∑ t : Fin (s + n), (if t.1 = s then ((D - j.1 : ℕ) : ℝ) else 0) =
          ∑ t ∈ ({⟨s, by omega⟩} : Finset (Fin (s + n))), ((D - j.1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t; simp [Fin.ext_iff]
      rw [huniq, Finset.sum_singleton]
    have hcard_j : (∑ t : Fin (s + n), if t.1 < j.1 then (1 : ℝ) else 0) = (j.1 : ℝ) := by
      rw [← Finset.sum_filter]
      have hsub : Finset.univ.filter (fun t : Fin (s + n) => t.1 < j.1) =
          Finset.univ.image (fun k : Fin j.1 => (⟨k.1, by omega⟩ : Fin (s + n))) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ht => ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.2⟩
      rw [hsub, Finset.sum_const, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h)),
        Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum, hcard_j]
    have hDj : j.1 ≤ D := by omega
    rw [Nat.cast_sub hDj]
    ring
  · by_cases hb1 : b.1 = 1
    · have hb_eq : b = ⟨1, by omega⟩ := Fin.ext hb1
      rw [hb_eq]
      have hsum : (∑ t : Fin (s + n), if P t = ⟨1, by omega⟩ then
            (if t.1 < s then (1 : ℝ) else if t.1 = s then ((D - j.1 : ℕ) : ℝ)
            else if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ) else (D : ℝ)) else 0) =
          (∑ t : Fin (s + n), if j.1 ≤ t.1 ∧ t.1 < s then (1 : ℝ) else 0) + ((D - (s - j.1) : ℕ) : ℝ) := by
        have hsplit : (∑ t : Fin (s + n), if P t = ⟨1, by omega⟩ then
              (if t.1 < s then (1 : ℝ) else if t.1 = s then ((D - j.1 : ℕ) : ℝ)
              else if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ) else (D : ℝ)) else 0) =
            ∑ t : Fin (s + n), ((if j.1 ≤ t.1 ∧ t.1 < s then (1 : ℝ) else 0) +
              (if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro t _
          dsimp only [P, hiddenSplit_P]
          have hs : 2 * (K - 1) = s := rfl
          simp only [hs]
          by_cases h1 : t.1 < j.1
          · have h1s : t.1 < s := lt_of_lt_of_le h1 hj_le_s
            have h1ns1 : t.1 ≠ s + 1 := by omega
            have h1nj : ¬ (j.1 ≤ t.1) := Nat.not_le_of_gt h1
            have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
            simp only [h1, h1s, h1ns1, h1nj, false_and, hne01, ↓reduceIte, add_zero]
          · by_cases h2 : t.1 < s
            · have h2ns1 : t.1 ≠ s + 1 := by omega
              have hjle : j.1 ≤ t.1 := by omega
              simp only [h1, h2, h2ns1, hjle, and_self, ↓reduceIte, add_zero]
            · by_cases h3 : t.1 = s
              · have hss : ¬ (s < s) := Nat.lt_irrefl s
                have hsj : ¬ (s < j.1) := by dsimp only [s] at *; omega
                have h3ns1 : s ≠ s + 1 := by omega
                have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
                simp only [h3, hsj, hss, h3ns1, and_false, hne01, ↓reduceIte, add_zero]
              · by_cases h4 : t.1 = s + 1
                · have hs1 : ¬ (s + 1 < s) := by omega
                  have hs1e : s + 1 ≠ s := by omega
                  have hs1j : ¬ (s + 1 < j.1) := by dsimp only [s] at *; omega
                  simp only [h4, hs1j, hs1, hs1e, and_false, ↓reduceIte, zero_add]
                · have hge2 : t.1 - s ≠ 1 := by dsimp only [s] at *; omega
                  simp only [h1, h2, h3, h4, Fin.mk.injEq, hge2, and_false, ↓reduceIte, add_zero]
        rw [hsplit, Finset.sum_add_distrib]
        congr 1
        have huniq : ∑ t : Fin (s + n), (if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ) else 0) =
            ∑ t ∈ ({⟨s + 1, by omega⟩} : Finset (Fin (s + n))), ((D - (s - j.1) : ℕ) : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp [Fin.ext_iff]
        rw [huniq, Finset.sum_singleton]
      have hcard_sj : (∑ t : Fin (s + n), if j.1 ≤ t.1 ∧ t.1 < s then (1 : ℝ) else 0) =
          ((s - j.1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]
        have hsub : Finset.univ.filter (fun t : Fin (s + n) => j.1 ≤ t.1 ∧ t.1 < s) =
            Finset.univ.image (fun k : Fin (s - j.1) => (⟨j.1 + k.1, by omega⟩ : Fin (s + n))) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨t.1 - j.1, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨k, hk⟩; rw [← hk]; exact ⟨Nat.le_add_right _ _, by have hklt := k.isLt; dsimp only [s] at hklt ⊢; omega⟩
        rw [hsub, Finset.sum_const, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp only [Fin.ext_iff] at h; omega)),
          Finset.card_fin, nsmul_eq_mul, mul_one]
      rw [hsum, hcard_sj]
      have hDsj : s - j.1 ≤ D := by omega
      rw [Nat.cast_sub hDsj]
      ring
    · have hb2 : 2 ≤ b.1 := by omega
      have huniq : (∑ t : Fin (s + n), if P t = b then
            (if t.1 < s then (1 : ℝ) else if t.1 = s then ((D - j.1 : ℕ) : ℝ)
            else if t.1 = s + 1 then ((D - (s - j.1) : ℕ) : ℝ) else (D : ℝ)) else 0) =
          ∑ t ∈ ({⟨s + b.1, by omega⟩} : Finset (Fin (s + n))), (D : ℝ) := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun t : Fin (s + n) => P t = b) = {⟨s + b.1, by omega⟩} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          dsimp only [P, hiddenSplit_P]
          have hs : 2 * (K - 1) = s := rfl
          simp only [hs]
          split_ifs <;> dsimp only [s] at * <;> omega
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_singleton] at ht
        subst ht
        have hns : ¬ (s + b.1 < s) := by omega
        simp [hns, hb0, hb1]
      rw [huniq, Finset.sum_singleton]

theorem hiddenSplitVal_mms (n K : ℕ) (hn : 2 ≤ n) (hK : 2 ≤ K) (j : Fin K) (i : Fin n) :
    goodsMMS (hiddenSplitVal n K j) i = ((2 * (K - 1) + 1 : ℕ) : ℝ) :=
  (equipartition_mms (hiddenSplitVal n K j) i (hiddenSplit_P n K hn j)
    ((2 * (K - 1) + 1 : ℕ) : ℝ) (hiddenSplit_equipartition n K hn hK j i)).1

theorem hiddenSplit_prefix_indep {n K : ℕ} {Adv : Type*}
    (alg : OnlineAllocator n Adv) (adv : Adv) (j₁ j₂ : Fin K)
    (t : Fin (2 * (K - 1) + n)) (ht : t.1 < 2 * (K - 1)) :
    runOnline alg adv (hiddenSplitVal n K j₁) t =
    runOnline alg adv (hiddenSplitVal n K j₂) t := by
  unfold runOnline
  congr 1
  funext u i
  dsimp only [hiddenSplitVal, hiddenSplitCols]
  have hu : u.1 < 2 * (K - 1) := lt_of_le_of_lt (Nat.le_of_lt_succ u.2) ht
  simp [hu]

theorem hiddenSplit_det_sum_le {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) {Adv : Type*}
    (alg : OnlineAllocator n Adv) (adv : Adv) :
    ∑ j : Fin K, (fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) : ℝ) ≤
      (K : ℝ) * (n - 1) + 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set s := 2 * (K - 1)
  set D := s + 1
  let j0 : Fin K := ⟨0, by omega⟩
  let pref : Fin s → Fin n := fun t => runOnline alg adv (hiddenSplitVal n K j0) ⟨t.1, by omega⟩
  let L : Fin n → ℕ := fun i => (Finset.univ.filter fun t : Fin s => pref t = i).card
  have hL_le : ∀ i : Fin n, L i ≤ s := fun i =>
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin s)
  have hL_pref : ∀ (j : Fin K) (i : Fin n),
      ∑ t : Fin s, (if runOnline alg adv (hiddenSplitVal n K j) ⟨t.1, by omega⟩ = i then (1 : ℝ) else 0) =
      (L i : ℝ) := by
    intro j i
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun t : Fin s =>
          runOnline alg adv (hiddenSplitVal n K j) ⟨t.1, by omega⟩ = i) =
        Finset.univ.filter (fun t : Fin s => pref t = i) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pref]
      rw [hiddenSplit_prefix_indep alg adv j j0 ⟨t.1, by omega⟩ t.2]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hunique : ∀ j₁ j₂ : Fin K,
      fullMMSCount (hiddenSplitVal n K j₁) (runOnline alg adv (hiddenSplitVal n K j₁)) = n →
      fullMMSCount (hiddenSplitVal n K j₂) (runOnline alg adv (hiddenSplitVal n K j₂)) = n →
      j₁ = j₂ := by
    have hrec : ∀ j : Fin K,
        fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) = n →
        Finset.univ.sup' Finset.univ_nonempty L = s - j.1 := by
      intro j hfull
      set A := runOnline alg adv (hiddenSplitVal n K j)
      have hall : ∀ i : Fin n, (D : ℝ) ≤ bundleValue (hiddenSplitVal n K j) i A i := by
        intro i
        have hmem : i ∈ Finset.univ.filter (fun i : Fin n =>
            goodsMMS (hiddenSplitVal n K j) i ≤ bundleValue (hiddenSplitVal n K j) i A i) := by
          have hcard : (Finset.univ.filter (fun i : Fin n =>
              goodsMMS (hiddenSplitVal n K j) i ≤ bundleValue (hiddenSplitVal n K j) i A i)).card =
              (Finset.univ : Finset (Fin n)).card := by
            rw [Finset.card_fin]; exact hfull
          rw [Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge]
          exact Finset.mem_univ i
        have := (Finset.mem_filter.mp hmem).2
        rwa [hiddenSplitVal_mms n K hn hK j i] at this
      have hbv_eq : ∀ i : Fin n, bundleValue (hiddenSplitVal n K j) i A i =
          (L i : ℝ) + ∑ u : Fin n, if A ⟨s + u.1, by omega⟩ = i then
            hiddenSplitVal n K j i ⟨s + u.1, by omega⟩ else 0 := by
        intro i
        unfold bundleValue bundle
        simp only [Finset.sum_filter]
        rw [Fin.sum_univ_add]
        congr 1
        rw [← hL_pref j i]
        apply Finset.sum_congr rfl; intro t _
        have hcast : Fin.castAdd n t = ⟨t.1, by omega⟩ := Fin.ext rfl
        rw [hcast]
        dsimp only [hiddenSplitVal, hiddenSplitCols]
        simp [t.2]
        rfl
      have hsuf_nonempty : ∀ i : Fin n,
          (Finset.univ.filter fun u : Fin n => A ⟨s + u.1, by omega⟩ = i).Nonempty := by
        intro i
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : (∑ u : Fin n, if A ⟨s + u.1, by omega⟩ = i then
            hiddenSplitVal n K j i ⟨s + u.1, by omega⟩ else 0) = 0 := by
          rw [← Finset.sum_filter, hempty, Finset.sum_empty]
        have h1 := hall i
        rw [hbv_eq i, h0, add_zero] at h1
        have h1_nat : D ≤ L i := by exact_mod_cast h1
        have := hL_le i
        omega
      let f : Fin n → Fin n := fun u => A ⟨s + u.1, by omega⟩
      have hf_surj : Function.Surjective f := fun i => by
        rcases hsuf_nonempty i with ⟨u, hu⟩
        exact ⟨u, (Finset.mem_filter.mp hu).2⟩
      have hf_bij : Function.Bijective f := (Finite.injective_iff_surjective.mpr hf_surj) |> fun hinj => ⟨hinj, hf_surj⟩
      have htot_eq : ∑ i : Fin n, bundleValue (hiddenSplitVal n K j) i A i = (n : ℝ) * D := by
        have h1 : ∀ i : Fin n, bundleValue (hiddenSplitVal n K j) i A i =
            bundleValue (hiddenSplitVal n K j) ⟨0, by omega⟩ A i := by
          intro i
          unfold bundleValue
          apply Finset.sum_congr rfl; intro t _; rfl
        calc ∑ i : Fin n, bundleValue (hiddenSplitVal n K j) i A i
            = ∑ i : Fin n, bundleValue (hiddenSplitVal n K j) ⟨0, by omega⟩ A i :=
              Finset.sum_congr rfl fun i _ => h1 i
          _ = ∑ t : Fin (s + n), hiddenSplitVal n K j ⟨0, by omega⟩ t := sum_bundles _ _
          _ = ∑ b : Fin n, bundleValue (hiddenSplitVal n K j) ⟨0, by omega⟩
                (hiddenSplit_P n K hn j) b := (sum_bundles _ _).symm
          _ = ∑ _b : Fin n, (D : ℝ) :=
              Finset.sum_congr rfl fun b _ => hiddenSplit_equipartition n K hn hK j ⟨0, by omega⟩ b
          _ = (n : ℝ) * D := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hexact : ∀ i : Fin n, bundleValue (hiddenSplitVal n K j) i A i = D := by
        intro i
        by_contra hne
        have hgt : (D : ℝ) < bundleValue (hiddenSplitVal n K j) i A i := lt_of_le_of_ne (hall i) (Ne.symm hne)
        have hlt_sum : (n : ℝ) * D < ∑ i' : Fin n, bundleValue (hiddenSplitVal n K j) i' A i' := by
          calc (n : ℝ) * D = ∑ _ : Fin n, (D : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ < ∑ i' : Fin n, bundleValue (hiddenSplitVal n K j) i' A i' :=
              Finset.sum_lt_sum (fun i' _ => hall i') ⟨i, Finset.mem_univ _, hgt⟩
        linarith
      have hL_f0 : L (f ⟨0, by omega⟩) = j.1 := by
        have hx := hexact (f ⟨0, by omega⟩)
        rw [hbv_eq] at hx
        have huniq : (∑ u : Fin n, if A ⟨s + u.1, by omega⟩ = f ⟨0, by omega⟩ then
            hiddenSplitVal n K j (f ⟨0, by omega⟩) ⟨s + u.1, by omega⟩ else 0) = ((D - j.1 : ℕ) : ℝ) := by
          have hfilt : Finset.univ.filter (fun u : Fin n => A ⟨s + u.1, by omega⟩ = f ⟨0, by omega⟩) = {⟨0, by omega⟩} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hf_bij.1 h, fun h => by dsimp only [f] at *; rw [h]⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
          dsimp only [hiddenSplitVal, hiddenSplitCols]
          have hs : 2 * (K - 1) = s := rfl
          have hD : s + 1 = D := rfl
          simp only [hs, hD]
          simp
        rw [huniq, Nat.cast_sub (by omega)] at hx
        have : (L (f ⟨0, by omega⟩) : ℝ) = j.1 := by linarith
        exact_mod_cast this
      have hL_f1 : L (f ⟨1, by omega⟩) = s - j.1 := by
        have hx := hexact (f ⟨1, by omega⟩)
        rw [hbv_eq] at hx
        have huniq : (∑ u : Fin n, if A ⟨s + u.1, by omega⟩ = f ⟨1, by omega⟩ then
            hiddenSplitVal n K j (f ⟨1, by omega⟩) ⟨s + u.1, by omega⟩ else 0) = ((D - (s - j.1) : ℕ) : ℝ) := by
          have hfilt : Finset.univ.filter (fun u : Fin n => A ⟨s + u.1, by omega⟩ = f ⟨1, by omega⟩) = {⟨1, by omega⟩} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hf_bij.1 h, fun h => by dsimp only [f] at *; rw [h]⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
          dsimp only [hiddenSplitVal, hiddenSplitCols]
          have hs : 2 * (K - 1) = s := rfl
          have hD : s + 1 = D := rfl
          simp only [hs, hD]
          have h1 : ¬ D < s := by dsimp [D, s]; omega
          have h2 : D ≠ s := by dsimp [D, s]; omega
          simp [h1, h2]
        have hjs : j.1 ≤ s := by omega
        have hsj : s - j.1 ≤ D := by omega
        rw [huniq, Nat.cast_sub hsj] at hx
        have : (L (f ⟨1, by omega⟩) : ℝ) = ((s - j.1 : ℕ) : ℝ) := by
          have hDs : (D : ℝ) = (s : ℝ) + 1 := by dsimp [D]; push_cast; rfl
          linarith
        exact_mod_cast this
      have hL_fge2 : ∀ u : Fin n, 2 ≤ u.1 → L (f u) = 0 := by
        intro u hu
        have hx := hexact (f u)
        rw [hbv_eq] at hx
        have huniq : (∑ u' : Fin n, if A ⟨s + u'.1, by omega⟩ = f u then
            hiddenSplitVal n K j (f u) ⟨s + u'.1, by omega⟩ else 0) = (D : ℝ) := by
          have hfilt : Finset.univ.filter (fun u' : Fin n => A ⟨s + u'.1, by omega⟩ = f u) = {u} := by
            ext u'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hf_bij.1 h, fun h => by dsimp only [f] at *; rw [h]⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
          dsimp only [hiddenSplitVal, hiddenSplitCols]
          have hs : 2 * (K - 1) = s := rfl
          simp only [hs]
          simp [show ¬ (s + u.1 < s) by omega, show u.1 ≠ 0 by omega, show u.1 ≠ 1 by omega]
          dsimp [D]; push_cast; rfl
        rw [huniq] at hx
        have : (L (f u) : ℝ) = 0 := by linarith
        exact_mod_cast this
      apply le_antisymm
      · apply Finset.sup'_le
        intro i _
        obtain ⟨u, rfl⟩ := hf_surj i
        by_cases hu0 : u.1 = 0
        · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
          rw [hu_eq, hL_f0]; omega
        · by_cases hu1 : u.1 = 1
          · have hu_eq : u = ⟨1, by omega⟩ := Fin.ext hu1
            rw [hu_eq, hL_f1]
          · rw [hL_fge2 u (by omega)]; omega
      · rw [← hL_f1]
        exact Finset.le_sup' L (Finset.mem_univ (f ⟨1, by omega⟩))
    intro j₁ j₂ h1 h2
    have e1 := hrec j₁ h1
    have e2 := hrec j₂ h2
    ext; omega
  let fullSet : Finset (Fin K) := Finset.univ.filter fun j =>
    fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) = n
  have hfull_card : fullSet.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hunique a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hbound_each : ∀ j : Fin K,
      (fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) : ℝ) ≤
        (n - 1 : ℝ) + (if j ∈ fullSet then 1 else 0) := by
    intro j
    by_cases hj : j ∈ fullSet
    · have hle : fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
      simp only [hj, ↓reduceIte]
      have hleR : (fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) : ℝ) ≤ n := by
        exact_mod_cast hle
      linarith
    · simp only [hj, ↓reduceIte, add_zero]
      have hlt : fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) < n := by
        have hle : fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) ≤ n :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
        have hne : fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) ≠ n := by
          intro heq; apply hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        omega
      have hle_sub : fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) ≤ n - 1 := by omega
      have hleR : (fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) : ℝ) ≤ (n - 1 : ℕ) := by
        exact_mod_cast hle_sub
      rwa [Nat.cast_sub (by omega)] at hleR
  calc ∑ j : Fin K, (fullMMSCount (hiddenSplitVal n K j) (runOnline alg adv (hiddenSplitVal n K j)) : ℝ)
      ≤ ∑ j : Fin K, ((n - 1 : ℝ) + if j ∈ fullSet then 1 else 0) :=
        Finset.sum_le_sum fun j _ => hbound_each j
    _ = (K : ℝ) * (n - 1) + (fullSet.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfilt_eq : Finset.univ.filter (fun j : Fin K => j ∈ fullSet) = fullSet := by
          ext j; simp
        rw [hfilt_eq]
    _ ≤ (K : ℝ) * (n - 1) + 1 := by gcongr; exact_mod_cast hfull_card

theorem oblivious_expected_full_count_le {n K R : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) {Adv : Type*}
    (alg : RandomizedAllocator n Adv R) (adv : Adv) :
    ∃ j : Fin K, expectedFullMMSCount alg adv (hiddenSplitVal n K j) ≤ (n - 1 : ℝ) + 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsum : ∑ j : Fin K, expectedFullMMSCount alg adv (hiddenSplitVal n K j) ≤
      (K : ℝ) * ((n - 1 : ℝ) + 1 / (K : ℝ)) := by
    unfold expectedFullMMSCount
    rw [Finset.sum_comm]
    calc ∑ r : Fin R, ∑ j : Fin K, alg.probs r *
          (fullMMSCount (hiddenSplitVal n K j) (runOnline (alg.algs r) adv (hiddenSplitVal n K j)) : ℝ)
        = ∑ r : Fin R, alg.probs r * ∑ j : Fin K,
            (fullMMSCount (hiddenSplitVal n K j) (runOnline (alg.algs r) adv (hiddenSplitVal n K j)) : ℝ) := by
          apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
      _ ≤ ∑ r : Fin R, alg.probs r * ((K : ℝ) * (n - 1) + 1) := by
          apply Finset.sum_le_sum; intro r _
          exact mul_le_mul_of_nonneg_left (hiddenSplit_det_sum_le hn hK (alg.algs r) adv) (alg.probs_nonneg r)
      _ = (∑ r : Fin R, alg.probs r) * ((K : ℝ) * (n - 1) + 1) := (Finset.sum_mul _ _ _).symm
      _ = (K : ℝ) * ((n - 1 : ℝ) + 1 / (K : ℝ)) := by
          rw [alg.probs_sum_one, one_mul]; field_simp [hK_pos.ne']
  by_contra hmin
  push Not at hmin
  have hgt : (K : ℝ) * ((n - 1 : ℝ) + 1 / (K : ℝ)) <
      ∑ j : Fin K, expectedFullMMSCount alg adv (hiddenSplitVal n K j) := by
    calc (K : ℝ) * ((n - 1 : ℝ) + 1 / (K : ℝ))
        = ∑ _ : Fin K, ((n - 1 : ℝ) + 1 / (K : ℝ)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ < ∑ j : Fin K, expectedFullMMSCount alg adv (hiddenSplitVal n K j) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j _ => hmin j)
  linarith

theorem oblivious_optimal_n2 :
    (∀ m (v : Valuation 2 m), (∀ i e, 0 ≤ v i e) →
      1 ≤ fullMMSCount v (runOnline (designatedFullAlg 2 (by omega)) (goodsMMS v) v)) ∧
    (∀ (R : ℕ), ∀ {Adv : Type*} (alg : RandomizedAllocator 2 Adv R) (adv : Adv) (c : ℝ),
      1 < c → ∃ (m : ℕ) (v : Valuation 2 m), (∀ i e, 0 ≤ v i e) ∧
        expectedFullMMSCount alg adv v < c) := by
  refine ⟨fun m v hv => designatedFullAlg_achieves_half_ceil (by omega) v hv, ?_⟩
  intro R Adv alg adv c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (c - 1))
  let K' := max K 2
  have hK2 : 2 ≤ K' := le_max_right _ _
  have hK_pos : (0 : ℝ) < K' := by exact_mod_cast (by omega : 0 < K')
  have h1K : 1 / (K' : ℝ) < c - 1 := by
    have hK_gt : 1 / (c - 1) < K' := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 2)
    rw [div_lt_iff₀ hK_pos]
    rw [div_lt_iff₀ (by linarith)] at hK_gt
    linarith
  obtain ⟨j, hj⟩ := oblivious_expected_full_count_le (n := 2) (K := K') (by omega) hK2 alg adv
  refine ⟨2 * (K' - 1) + 2, hiddenSplitVal 2 K' j, hiddenSplitVal_nonneg 2 K' j, ?_⟩
  linarith

theorem oblivious_optimal_n3 :
    (∀ m (v : Valuation 3 m), (∀ i e, 0 ≤ v i e) →
      2 ≤ fullMMSCount v (runOnline (designatedFullAlg 3 (by omega)) (goodsMMS v) v)) ∧
    (∀ (R : ℕ), ∀ {Adv : Type*} (alg : RandomizedAllocator 3 Adv R) (adv : Adv) (c : ℝ),
      2 < c → ∃ (m : ℕ) (v : Valuation 3 m), (∀ i e, 0 ≤ v i e) ∧
        expectedFullMMSCount alg adv v < c) := by
  refine ⟨fun m v hv => designatedFullAlg_achieves_half_ceil (by omega) v hv, ?_⟩
  intro R Adv alg adv c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (c - 2))
  let K' := max K 2
  have hK2 : 2 ≤ K' := le_max_right _ _
  have hK_pos : (0 : ℝ) < K' := by exact_mod_cast (by omega : 0 < K')
  have h1K : 1 / (K' : ℝ) < c - 2 := by
    have hK_gt : 1 / (c - 2) < K' := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 2)
    rw [div_lt_iff₀ hK_pos]
    rw [div_lt_iff₀ (by linarith)] at hK_gt
    linarith
  obtain ⟨j, hj⟩ := oblivious_expected_full_count_le (n := 3) (K := K') (by omega) hK2 alg adv
  refine ⟨2 * (K' - 1) + 3, hiddenSplitVal 3 K' j, hiddenSplitVal_nonneg 3 K' j, ?_⟩
  linarith

theorem three_scale_asymptotic_bound (n : ℕ) (L : Fin n → ℕ) (hL_sum : ∑ i, L i = n) :
    let N : ℕ → ℕ := fun h => (Finset.univ.filter fun i : Fin n => h ≤ L i).card
    (N 1 + N 2 + N 3 ≤ n) ∧
    ((n : ℝ) - ((n / 1 + n / 2 + n / 3 : ℕ) - n : ℝ) / 6 ≤ (31 / 36 : ℝ) * n + 1) := by
  constructor
  · have hbind : ∀ i : Fin n,
        (if 1 ≤ L i then 1 else 0) + (if 2 ≤ L i then 1 else 0) + (if 3 ≤ L i then 1 else 0) ≤ L i := by
      intro i; split_ifs <;> omega
    calc (Finset.univ.filter fun i : Fin n => 1 ≤ L i).card +
          (Finset.univ.filter fun i : Fin n => 2 ≤ L i).card +
          (Finset.univ.filter fun i : Fin n => 3 ≤ L i).card
        = ∑ i : Fin n, ((if 1 ≤ L i then 1 else 0) + (if 2 ≤ L i then 1 else 0) + (if 3 ≤ L i then 1 else 0)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ i : Fin n, L i := Finset.sum_le_sum fun i _ => hbind i
      _ = n := hL_sum
  · have h2 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      linarith
    have h3 : (n : ℝ) - 2 ≤ 3 * ((n / 3 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : n ≤ 3 * (n / 3) + 2)
      linarith
    push_cast
    rw [Nat.div_one]
    linarith

end ObliviousFullCount


lemma sum_Icc_id (m : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith

lemma sum_Icc_sq (m : ℕ) : 6 * ∑ k ∈ Finset.Icc 1 m, (k : ℝ)^2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith

noncomputable def a_univ : ℝ := 15 / 17
noncomputable def K_univ : ℝ := 1 + 2 * a_univ
noncomputable def B_univ : ℝ := a_univ * K_univ - 1
noncomputable def d_param (m : ℕ) : ℝ := 1 + m * B_univ
noncomputable def w_weight (m k : ℕ) : ℝ := (d_param m - k * a_univ) / (d_param m + k)

lemma w_weight_zero (m : ℕ) : w_weight m 0 = 1 := by
  have hd : 0 < d_param m := by
    unfold d_param B_univ K_univ a_univ
    positivity
  simp [w_weight, hd.ne']

lemma w_weight_pos {m k : ℕ} (hk : k ≤ m) : 0 < w_weight m k := by
  unfold w_weight d_param B_univ K_univ a_univ
  have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  apply div_pos
  · nlinarith
  · positivity

lemma w_weight_antitone (m : ℕ) {j k : ℕ} (hjk : j ≤ k) : w_weight m k ≤ w_weight m j := by
  unfold w_weight d_param B_univ K_univ a_univ
  have h1 : 0 < 1 + (m : ℝ) * (15 / 17 * (1 + 2 * (15 / 17)) - 1) + j := by positivity
  have h2 : 0 < 1 + (m : ℝ) * (15 / 17 * (1 + 2 * (15 / 17)) - 1) + k := by positivity
  rw [div_le_div_iff₀ h2 h1]
  have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

lemma weights_budget {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), w_weight m k ≤ d_param m - m * a_univ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hd_pos : 0 < d_param m := by unfold d_param B_univ K_univ a_univ; positivity
  have hw_eq : ∀ k : ℕ, w_weight m k = 1 - (1 + a_univ) * (k : ℝ) / (d_param m + k) := by
    intro k
    unfold w_weight
    have hdk : d_param m + k ≠ 0 := by positivity
    field_simp
    ring
  have hsum_split : ∑ k ∈ Finset.range (m + 1), w_weight m k =
      (m + 1 : ℝ) - (1 + a_univ) * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (d_param m + k) := by
    rw [Finset.sum_range_succ', w_weight_zero]
    have hIcc : Finset.Icc 1 m = (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hw_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hmul : ∑ x ∈ Finset.range m, (1 + a_univ) * ((x.succ : ℕ) : ℝ) / (d_param m + x.succ) =
        (1 + a_univ) * ∑ x ∈ Finset.range m, ((x.succ : ℕ) : ℝ) / (d_param m + x.succ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hmul]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 m)
    (fun k => Real.sqrt ((k : ℝ) / (d_param m + k)))
    (fun k => Real.sqrt ((k : ℝ) * (d_param m + k)))
  have hprod : ∑ k ∈ Finset.Icc 1 m,
      Real.sqrt ((k : ℝ) / (d_param m + k)) * Real.sqrt ((k : ℝ) * (d_param m + k)) =
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
    have hdk : 0 < d_param m + k := by positivity
    rw [← Real.sqrt_mul (div_nonneg hk0 hdk.le)]
    rw [show (k : ℝ) / (d_param m + k) * ((k : ℝ) * (d_param m + k)) = (k : ℝ) * k by field_simp [hdk.ne']]
    exact Real.sqrt_mul_self hk0
  have hsq1 : ∑ k ∈ Finset.Icc 1 m, (Real.sqrt ((k : ℝ) / (d_param m + k)))^2 =
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (d_param m + k) := by
    apply Finset.sum_congr rfl
    intro k _
    have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
    have hdk : 0 < d_param m + k := by positivity
    exact Real.sq_sqrt (div_nonneg hk0 hdk.le)
  have hsq2 : ∑ k ∈ Finset.Icc 1 m, (Real.sqrt ((k : ℝ) * (d_param m + k)))^2 =
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (d_param m + k) := by
    apply Finset.sum_congr rfl
    intro k _
    have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
    have hdk : 0 < d_param m + k := by positivity
    exact Real.sq_sqrt (mul_nonneg hk0 hdk.le)
  rw [hprod, hsq1, hsq2] at hcs
  have hden : 6 * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (d_param m + k) =
      (m : ℝ) * (m + 1) * (3 * d_param m + 2 * m + 1) := by
    have h1 := sum_Icc_id m
    have h2 := sum_Icc_sq m
    have hS1 : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = (m : ℝ) * (m + 1) / 2 := by linarith
    have hS2 : ∑ k ∈ Finset.Icc 1 m, (k : ℝ)^2 = (m : ℝ) * (m + 1) * (2 * m + 1) / 6 := by linarith
    have hsplit : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (d_param m + k) =
        d_param m * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) + ∑ k ∈ Finset.Icc 1 m, (k : ℝ)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hsplit, hS1, hS2]; ring
  have hnum : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = (m : ℝ) * (m + 1) / 2 := by
    linarith [sum_Icc_id m]
  have hden_pos : 0 < ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (d_param m + k) := by
    apply Finset.sum_pos
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hd0 : 0 < d_param m := hd_pos
      positivity
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩⟩
  have hcs_div : 2 * (1 - a_univ) * m ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (d_param m + k) := by
    rw [← mul_le_mul_iff_left₀ hden_pos]
    refine le_trans ?_ hcs
    rw [hnum]
    have hpoly : 6 * (2 * (1 - a_univ) * m * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (d_param m + k)) ≤
        6 * (((m : ℝ) * (m + 1) / 2)^2) := by
      have hLHS_mul : 6 * (2 * (1 - a_univ) * m * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (d_param m + k)) =
          2 * (1 - a_univ) * m * (6 * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (d_param m + k)) := by ring
      rw [hLHS_mul, hden]
      unfold d_param B_univ K_univ a_univ
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    linarith
  rw [hsum_split]
  unfold d_param B_univ K_univ a_univ at hcs_div ⊢
  nlinarith

/-! ## Section 5: Queue-Weighted Interval Algorithm (`1 / [1 + (47/17)*(n-1)*Real.sqrt Q]`) -/

section QueueInterval

structure IntervalState (n : ℕ) where
  loads : Fin n → ℝ
  queue : List (Fin n)

noncomputable def intervalRankScore {n : ℕ} (m : ℕ) (q b : ℝ) (L : Fin n → ℝ)
    (st : IntervalState n) (col : Fin n → ℝ) (i : Fin n) : ℝ :=
  let vn := if 0 < L i then col i / L i else 0
  if st.loads i < b then q * vn else w_weight m (st.queue.idxOf i) * vn

noncomputable def queueIntervalPick (n : ℕ) (hn : 2 ≤ n) (Q : ℝ) (L : Fin n → ℝ)
    (st : IntervalState n) (col : Fin n → ℝ) : Fin n := by
  classical
  let m := n - 1
  let q := Real.sqrt Q
  let r := 1 / (1 + K_univ * m * q)
  let b := a_univ * q * r
  let T := q ^ 2 * r
  let vnorm : Fin n → ℝ := fun i => if 0 < L i then col i / L i else 0
  let pending := Finset.univ.filter fun i : Fin n => 0 < L i ∧ st.loads i < b
  let active := Finset.univ.filter fun i : Fin n => 0 < L i ∧ i ∈ st.queue ∧ st.loads i < T
  let pHit := pending.filter fun i => b ≤ vnorm i
  let aFind := st.queue.find? fun i => decide (0 < L i ∧ st.loads i < T ∧ T ≤ vnorm i)
  exact if h1 : pHit.Nonempty then
      Classical.choose (Finset.exists_max_image pHit vnorm h1)
    else if h2 : aFind.isSome then
      aFind.get h2
    else if hp : pending.Nonempty then
      let pickP := Classical.choose (Finset.exists_max_image pending (fun i => q * vnorm i) hp)
      if ha : active.Nonempty then
        let pickA := Classical.choose (Finset.exists_max_image active
          (fun i => w_weight m (st.queue.idxOf i) * vnorm i) ha)
        if w_weight m (st.queue.idxOf pickA) * vnorm pickA ≤ q * vnorm pickP then pickP else pickA
      else pickP
    else if ha : active.Nonempty then
      Classical.choose (Finset.exists_max_image active
        (fun i => w_weight m (st.queue.idxOf i) * vnorm i) ha)
    else ⟨0, by omega⟩

noncomputable def queueIntervalMachine (n : ℕ) (hn : 2 ≤ n) (Q : ℝ) :
    OnlineMachine n (Fin n → ℝ) (IntervalState n) where
  init _ := ⟨0, []⟩
  step L st col :=
    let m := n - 1
    let q := Real.sqrt Q
    let r := 1 / (1 + K_univ * m * q)
    let b := a_univ * q * r
    let vnorm : Fin n → ℝ := fun i => if 0 < L i then col i / L i else 0
    let pick : Fin n := queueIntervalPick n hn Q L st col
    let loads' := if 0 < L pick then Function.update st.loads pick (st.loads pick + vnorm pick) else st.loads
    let queue' := if 0 < L pick ∧ b ≤ loads' pick ∧ pick ∉ st.queue then st.queue ++ [pick] else st.queue
    (⟨loads', queue'⟩, pick)

noncomputable def queueIntervalAlg (n : ℕ) (hn : 2 ≤ n) (Q : ℝ) : OnlineAllocator n (Fin n → ℝ) :=
  (queueIntervalMachine n hn Q).toAllocator

lemma list_find?_idxOf_le {α : Type*} [DecidableEq α] (l : List α) (p : α → Bool)
    {x y : α} (hx : l.find? p = some x) (hy_mem : y ∈ l) (hy_p : p y = true) :
    l.idxOf x ≤ l.idxOf y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.find?_cons] at hx
    by_cases hpa : p a = true
    · simp only [hpa, Option.some.injEq] at hx
      subst hx
      simp [List.idxOf_cons_self]
    · simp [hpa] at hx
      have hya : y ≠ a := fun h => by subst h; exact hpa hy_p
      have hxa : x ≠ a := fun h => by subst h; exact hpa (List.find?_some hx)
      have hy_t : y ∈ t := (List.mem_cons.mp hy_mem).resolve_left hya
      rw [List.idxOf_cons_ne _ hxa.symm, List.idxOf_cons_ne _ hya.symm]
      exact Nat.succ_le_succ (ih hx hy_t)

lemma list_prefix_idxOf {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hpref : l₁ <+: l₂) {x : α} (hx : x ∈ l₁) : l₂.idxOf x = l₁.idxOf x := by
  rcases hpref with ⟨t, rfl⟩
  induction l₁ with
  | nil => simp at hx
  | cons a s ih =>
    by_cases hxa : x = a
    · subst hxa; simp [List.idxOf_cons_self]
    · have hxs : x ∈ s := (List.mem_cons.mp hx).resolve_left hxa
      rw [List.cons_append, List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hxa), ih hxs]

lemma interval_algebra {m : ℕ} (hm : 1 ≤ m) {Q : ℝ} (hQ : 1 ≤ Q) :
    let q := Real.sqrt Q
    let a := a_univ
    let K := K_univ
    let r := 1 / (1 + K * m * q)
    let b := a * q * r
    let T := q ^ 2 * r
    (1 ≤ q) ∧ (q ^ 2 = Q) ∧ (0 < r) ∧ (r ≤ 1) ∧ (0 < b) ∧ (b < T) ∧
    (2 * b + T / q = K * q * r) ∧
    ((m : ℝ) * (2 * b + T / q) = 1 - r) ∧
    ((1 - r) * b = r * (a * m * K * T)) ∧
    ((47 / 17 : ℝ) < 3) ∧
    (1 / (1 + 3 * (m : ℝ) * q) < r) := by
  intro q a K r b T
  have hQ0 : 0 ≤ Q := by linarith
  have hq1 : 1 ≤ q := by simpa [q] using Real.one_le_sqrt.mpr hQ
  have hq2 : q ^ 2 = Q := Real.sq_sqrt hQ0
  have hq_pos : 0 < q := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hK_eq : K = 47 / 17 := by unfold K K_univ a_univ; norm_num
  have ha_eq : a = 15 / 17 := by unfold a a_univ; rfl
  have hden_pos : 0 < 1 + K * m * q := by rw [hK_eq]; positivity
  have hr_pos : 0 < r := div_pos one_pos hden_pos
  have hr_le : r ≤ 1 := by
    rw [div_le_one hden_pos]
    have : 0 ≤ K * m * q := by rw [hK_eq]; positivity
    linarith
  have hb_pos : 0 < b := by dsimp only [b]; rw [ha_eq]; positivity
  have hb_lt_T : b < T := by
    dsimp only [b, T]
    rw [ha_eq]
    nlinarith
  have h1 : 2 * b + T / q = K * q * r := by
    dsimp only [b, T]
    rw [hK_eq, ha_eq]
    field_simp [hq_pos.ne']
    ring
  have h2 : (m : ℝ) * (2 * b + T / q) = 1 - r := by
    rw [h1]
    dsimp only [r]
    field_simp [hden_pos.ne']
    ring
  have h3 : (1 - r) * b = r * (a * m * K * T) := by
    dsimp only [b, T]
    rw [← h2, h1]
    ring
  have hK3 : (47 / 17 : ℝ) < 3 := by norm_num
  have hlt_r : 1 / (1 + 3 * (m : ℝ) * q) < r := by
    dsimp only [r]
    rw [one_div_lt_one_div (by positivity) hden_pos, hK_eq]
    nlinarith
  exact ⟨hq1, hq2, hr_pos, hr_le, hb_pos, hb_lt_T, h1, h2, h3, hK3, hlt_r⟩


theorem queueInterval_inv {n m_items : ℕ} (hn : 2 ≤ n) {Q : ℝ} (hQ : 1 ≤ Q)
    (v : Valuation n m_items) (hv : ∀ i e, 0 ≤ v i e)
    (L : Fin n → ℝ) (_hL : ∀ i, 0 ≤ L i) :
    let m := n - 1
    let q := Real.sqrt Q
    let r := 1 / (1 + K_univ * m * q)
    let b := a_univ * q * r
    let _T := q ^ 2 * r
    let M := queueIntervalMachine n hn Q
    let A := runOnline M.toAllocator L v
    ∀ (k : ℕ) (hk : k ≤ m_items),
      let st := M.stateAt L v k hk
      st.queue.Nodup ∧
      (∀ i ∈ st.queue, 0 < L i) ∧
      (∀ i, st.loads i = if 0 < L i then
        ∑ e ∈ Finset.univ.filter (fun e : Fin m_items => e.1 < k ∧ A e = i), v i e / L i
        else 0) ∧
      (∀ i, i ∈ st.queue ↔ 0 < L i ∧ b ≤ st.loads i) ∧
      (∀ i, 0 ≤ st.loads i) := by
  intro m q r b _T M A k hk
  have hm1 : 1 ≤ m := by omega
  rcases interval_algebra hm1 hQ with ⟨hq1, hq2, hr_pos, hr_le, hb_pos, hb_lt_T, _⟩
  induction k with
  | zero =>
    rw [OnlineMachine.stateAt_zero]
    simp [M, queueIntervalMachine]
    intro i _
    exact hb_pos
  | succ t ih =>
    have ht_lt : t < m_items := hk
    rcases ih (Nat.le_of_lt ht_lt) with ⟨hnodup, hpos, hloads, hmem, hnn⟩
    rw [OnlineMachine.stateAt_succ]
    set st := M.stateAt L v t (Nat.le_of_lt ht_lt)
    set tFin : Fin m_items := ⟨t, ht_lt⟩
    have hA_t : A tFin = (M.step L st (fun i => v i tFin)).2 :=
      OnlineMachine.runOnline_eq _ _ _ tFin
    dsimp only [M, queueIntervalMachine] at hA_t ⊢
    set vnorm : Fin n → ℝ := fun i => if 0 < L i then v i tFin / L i else 0
    set pick : Fin n := queueIntervalPick n hn Q L st (fun i => v i tFin)
    have hA_eq : A tFin = pick := hA_t
    set loads' := if 0 < L pick then Function.update st.loads pick (st.loads pick + vnorm pick) else st.loads
    set queue' := if 0 < L pick ∧ b ≤ loads' pick ∧ pick ∉ st.queue then st.queue ++ [pick] else st.queue
    have hvn_nn : ∀ i, 0 ≤ vnorm i := fun i => by
      dsimp only [vnorm]; split_ifs with hi
      · exact div_nonneg (hv i tFin) hi.le
      · exact le_refl 0
    have hnodup' : queue'.Nodup := by
      dsimp only [queue']
      split_ifs with hq
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        intro hxy; subst hxy; exact hq.2.2 hx
      · exact hnodup
    have hpos' : ∀ i ∈ queue', 0 < L i := by
      intro i hi
      dsimp only [queue'] at hi
      split_ifs at hi with hq
      · rcases List.mem_append.mp hi with hi1 | hi2
        · exact hpos i hi1
        · simp only [List.mem_singleton] at hi2; subst hi2; exact hq.1
      · exact hpos i hi
    have hfilt : ∀ i, Finset.univ.filter (fun e : Fin m_items => e.1 < t + 1 ∧ A e = i) =
        (Finset.univ.filter (fun e : Fin m_items => e.1 < t ∧ A e = i)) ∪
        (if A tFin = i then {tFin} else ∅) := by
      intro i; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with heq
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hlt, hAe⟩; by_cases het : e.1 < t
          · exact Or.inl ⟨het, hAe⟩
          · exact Or.inr (Fin.ext (by dsimp only [tFin]; omega))
        · rintro (⟨hlt, hAe⟩ | rfl)
          · exact ⟨by omega, hAe⟩
          · exact ⟨Nat.lt_succ_self t, heq⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hlt, hAe⟩; refine ⟨?_, hAe⟩; by_contra hge
          have he_eq : e = tFin := Fin.ext (by dsimp only [tFin]; omega)
          subst he_eq; exact heq hAe
        · rintro ⟨hlt, hAe⟩; exact ⟨by omega, hAe⟩
    have hdisj : ∀ i, Disjoint
        (Finset.univ.filter (fun e : Fin m_items => e.1 < t ∧ A e = i))
        (if A tFin = i then {tFin} else ∅) := by
      intro i; split_ifs with heq
      · simp [tFin]
      · exact Finset.disjoint_empty_right _
    have hloads' : ∀ i, loads' i = if 0 < L i then
        ∑ e ∈ Finset.univ.filter (fun e : Fin m_items => e.1 < t + 1 ∧ A e = i), v i e / L i else 0 := by
      intro i
      rw [hfilt i, Finset.sum_union (hdisj i)]
      dsimp only [loads']
      by_cases hLi : 0 < L i
      · simp only [hLi, ↓reduceIte]
        have hprev := hloads i
        simp only [hLi, ↓reduceIte] at hprev
        by_cases hpick : 0 < L pick
        · simp only [hpick, ↓reduceIte]
          by_cases hip : i = pick
          · subst hip; simp [Function.update, hA_eq, hprev, vnorm, hLi]
          · have hne : A tFin ≠ i := by rw [hA_eq]; exact Ne.symm hip
            simp only [Function.update_of_ne hip, hprev, hne, ↓reduceIte, Finset.sum_empty, add_zero]
        · simp only [hpick, ↓reduceIte]
          have hne : A tFin ≠ i := fun heq => hpick (by rw [← hA_eq, heq]; exact hLi)
          simp only [hne, ↓reduceIte, Finset.sum_empty, add_zero, hprev]
      · simp only [hLi, ↓reduceIte]
        by_cases hpick : 0 < L pick
        · simp only [hpick, ↓reduceIte]
          have hip : i ≠ pick := fun h => by subst h; exact hLi hpick
          have hprev := hloads i; simp only [hLi, ↓reduceIte] at hprev
          rw [Function.update_of_ne hip, hprev]
        · simp only [hpick, ↓reduceIte]
          have hprev := hloads i; simp only [hLi, ↓reduceIte] at hprev; exact hprev
    have hnn' : ∀ i, 0 ≤ loads' i := by
      intro i; rw [hloads' i]
      split_ifs with hLi
      · exact Finset.sum_nonneg fun e _ => div_nonneg (hv i e) hLi.le
      · exact le_refl 0
    have hmem' : ∀ i, i ∈ queue' ↔ 0 < L i ∧ b ≤ loads' i := by
      intro i
      have hloads_ge : st.loads i ≤ loads' i := by
        dsimp only [loads']
        split_ifs with hpick
        · by_cases hip : i = pick
          · subst hip; simp [Function.update, hvn_nn]
          · simp [Function.update, hip]
        · exact le_refl _
      dsimp only [queue']
      split_ifs with hq
      · rw [List.mem_append, List.mem_singleton, hmem i]
        constructor
        · rintro (⟨hiL, hib⟩ | rfl)
          · exact ⟨hiL, hib.trans hloads_ge⟩
          · exact ⟨hq.1, hq.2.1⟩
        · rintro ⟨hiL, hib⟩
          by_cases hip : i = pick
          · right; exact hip
          · left; refine ⟨hiL, ?_⟩
            have hlt : loads' i = st.loads i := by
              dsimp only [loads']
              split_ifs with hpick
              · simp [Function.update, hip]
              · rfl
            rwa [← hlt]
      · rw [hmem i]
        constructor
        · rintro ⟨hiL, hib⟩; exact ⟨hiL, hib.trans hloads_ge⟩
        · rintro ⟨hiL, hib⟩
          refine ⟨hiL, ?_⟩
          by_cases hip : i = pick
          · subst hip
            have hmem_q : pick ∈ st.queue := by
              by_contra hnin
              exact hq ⟨hiL, hib, hnin⟩
            exact ((hmem pick).mp hmem_q).2
          · have hlt : loads' i = st.loads i := by
              dsimp only [loads']
              split_ifs with hpick
              · simp [Function.update, hip]
              · rfl
            rwa [← hlt]
    exact ⟨hnodup', hpos', hloads', hmem', hnn'⟩


theorem queueInterval_prefix {n m_items : ℕ} (hn : 2 ≤ n) (Q : ℝ) (v : Valuation n m_items)
    (L : Fin n → ℝ) :
    ∀ k₁ k₂ (hk₁ : k₁ ≤ m_items) (hk₂ : k₂ ≤ m_items), k₁ ≤ k₂ →
      ((queueIntervalMachine n hn Q).stateAt L v k₁ hk₁).queue <+:
      ((queueIntervalMachine n hn Q).stateAt L v k₂ hk₂).queue := by
  intro k₁ k₂ hk₁ hk₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k₁ + d ≤ m_items := by omega
    refine (ih hkd).trans ?_
    have hsucc_eq : k₁ + (d + 1) = (k₁ + d) + 1 := (Nat.add_assoc k₁ d 1).symm
    have hstep_pref : ∀ t (ht : t + 1 ≤ m_items) (ht0 : t ≤ m_items),
        ((queueIntervalMachine n hn Q).stateAt L v t ht0).queue <+:
          ((queueIntervalMachine n hn Q).stateAt L v (t + 1) ht).queue := by
      intro t ht ht0
      rw [OnlineMachine.stateAt_succ]
      dsimp only [queueIntervalMachine]
      split_ifs <;> first
        | exact List.prefix_append _ _
        | exact List.prefix_refl _
    have hst_eq : ((queueIntervalMachine n hn Q).stateAt L v (k₁ + (d + 1)) hk₂).queue =
        ((queueIntervalMachine n hn Q).stateAt L v ((k₁ + d) + 1) (by omega)).queue := by
      congr 2
    rw [hst_eq]
    exact hstep_pref (k₁ + d) (by omega) hkd

theorem queueInterval_loads_mono {n m_items : ℕ} (hn : 2 ≤ n) {Q : ℝ} (hQ : 1 ≤ Q)
    (v : Valuation n m_items) (hv : ∀ i e, 0 ≤ v i e) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (i : Fin n) :
    ∀ k₁ k₂ (hk₁ : k₁ ≤ m_items) (hk₂ : k₂ ≤ m_items), k₁ ≤ k₂ →
      ((queueIntervalMachine n hn Q).stateAt L v k₁ hk₁).loads i ≤
      ((queueIntervalMachine n hn Q).stateAt L v k₂ hk₂).loads i := by
  intro k₁ k₂ hk₁ hk₂ hle
  have hi1 := (queueInterval_inv hn hQ v hv L hL k₁ hk₁).2.2.1 i
  have hi2 := (queueInterval_inv hn hQ v hv L hL k₂ hk₂).2.2.1 i
  rw [hi1, hi2]
  split_ifs with hLi
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by omega, he.2⟩
    · intro e _ _; exact div_nonneg (hv i e) hLi.le
  · exact le_refl 0

theorem queueInterval_step_analysis {n m_items : ℕ} (hn : 2 ≤ n) {Q : ℝ} (hQ : 1 ≤ Q)
    (v : Valuation n m_items) (hv : ∀ i e, 0 ≤ v i e) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (i : Fin n) (hLi : 0 < L i)
    (hi_lt : ((queueIntervalMachine n hn Q).stateAt L v m_items (le_refl m_items)).loads i <
      Real.sqrt Q ^ 2 * (1 / (1 + K_univ * (n - 1 : ℕ) * Real.sqrt Q))) :
    let m := n - 1
    let q := Real.sqrt Q
    let r := 1 / (1 + K_univ * m * q)
    let b := a_univ * q * r
    let T := q ^ 2 * r
    let M := queueIntervalMachine n hn Q
    let A := runOnline M.toAllocator L v
    let st := fun (k : ℕ) (hk : k ≤ m_items) => M.stateAt L v k hk
    let vn := fun (j : Fin n) (e : Fin m_items) => v j e / L j
    ∀ e : Fin m_items,
      0 < L (A e) ∧
      (st e.1 (Nat.le_of_lt e.2)).loads (A e) < T ∧
      -- Pending observer bounds:
      ((st e.1 (Nat.le_of_lt e.2)).loads i < b →
        ((st e.1 (Nat.le_of_lt e.2)).loads (A e) < b → vn i e ≤ vn (A e) e) ∧
        (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads (A e) →
          (st (e.1 + 1) e.2).loads (A e) < T → q * vn i e ≤ vn (A e) e) ∧
        (vn i e < b ∨ ((st e.1 (Nat.le_of_lt e.2)).loads (A e) < b ∧ b ≤ vn (A e) e ∧ vn i e ≤ vn (A e) e))) ∧
      -- Active observer bounds:
      (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads i →
        let stf := st m_items (le_refl m_items)
        ((st e.1 (Nat.le_of_lt e.2)).loads (A e) < b →
          (st (e.1 + 1) e.2).loads (A e) < b →
          w_weight m (stf.queue.idxOf i) * vn i e ≤ q * vn (A e) e) ∧
        (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads (A e) →
          (st (e.1 + 1) e.2).loads (A e) < T →
          w_weight m (stf.queue.idxOf i) * vn i e ≤ w_weight m (stf.queue.idxOf (A e)) * vn (A e) e) ∧
        (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads (A e) →
          stf.queue.idxOf i < stf.queue.idxOf (A e) →
          vn i e < T)) := by
  intro m q r b T M A st vn e
  have hm1 : 1 ≤ m := by omega
  rcases interval_algebra hm1 hQ with ⟨hq1, hq2, hr_pos, hr_le, hb_pos, hb_lt_T, _, _, _, _, _⟩
  have hst_i_lt : (st e.1 (Nat.le_of_lt e.2)).loads i < T :=
    lt_of_le_of_lt (queueInterval_loads_mono hn hQ v hv L hL i e.1 m_items _ (le_refl _) (Nat.le_of_lt e.2)) hi_lt
  have hinv_e := queueInterval_inv hn hQ v hv L hL e.1 (Nat.le_of_lt e.2)
  rcases hinv_e with ⟨hnodup_e, hpos_e, hloads_e, hmem_e, hnn_e⟩
  have hinv_f := queueInterval_inv hn hQ v hv L hL m_items (le_refl _)
  rcases hinv_f with ⟨hnodup_f, hpos_f, hloads_f, hmem_f, hnn_f⟩
  have hst_next : st (e.1 + 1) e.2 = (M.step L (st e.1 (Nat.le_of_lt e.2)) (fun j => v j e)).1 :=
    OnlineMachine.stateAt_succ _ _ _ _ _
  have hA_e : A e = (M.step L (st e.1 (Nat.le_of_lt e.2)) (fun j => v j e)).2 :=
    OnlineMachine.runOnline_eq _ _ _ e
  set s := st e.1 (Nat.le_of_lt e.2)
  set vnorm : Fin n → ℝ := fun j => if 0 < L j then v j e / L j else 0
  set pending := Finset.univ.filter fun j : Fin n => 0 < L j ∧ s.loads j < b
  set active := Finset.univ.filter fun j : Fin n => 0 < L j ∧ j ∈ s.queue ∧ s.loads j < T
  set pHit := pending.filter fun j => b ≤ vnorm j
  set aFind := s.queue.find? fun j => decide (0 < L j ∧ s.loads j < T ∧ T ≤ vnorm j)
  have hCand_ne : pending.Nonempty ∨ active.Nonempty := by
    by_cases hib : s.loads i < b
    · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLi, hib⟩⟩
    · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLi, (hmem_e i).mpr ⟨hLi, by linarith⟩, hst_i_lt⟩⟩
  have hstep_pick : (M.step L s (fun j => v j e)).2 =
      if h1 : pHit.Nonempty then
        Classical.choose (Finset.exists_max_image pHit vnorm h1)
      else if h2 : aFind.isSome then
        aFind.get h2
      else if hp : pending.Nonempty then
        let pickP := Classical.choose (Finset.exists_max_image pending (fun j => q * vnorm j) hp)
        if ha : active.Nonempty then
          let pickA := Classical.choose (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)
          if w_weight m (s.queue.idxOf pickA) * vnorm pickA ≤ q * vnorm pickP then pickP else pickA
        else pickP
      else if ha : active.Nonempty then
        Classical.choose (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)
      else ⟨0, by omega⟩ := rfl
  have hAe_in : A e ∈ pending ∨ A e ∈ active := by
    rw [hA_e, hstep_pick]
    by_cases h1 : pHit.Nonempty
    · simp only [h1, ↓reduceDIte]
      exact Or.inl (Finset.filter_subset _ _ (Classical.choose_spec (Finset.exists_max_image pHit vnorm h1)).1)
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : aFind.isSome
      · simp only [h2, ↓reduceDIte]
        have hmem_find := List.mem_of_find?_eq_some (Option.get_mem h2)
        have hp_find := List.find?_some (Option.get_mem h2)
        simp only [decide_eq_true_eq] at hp_find
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_find.1, hmem_find, hp_find.2.1⟩)
      · simp only [h2, Bool.false_eq_true, ↓reduceDIte]
        by_cases hp : pending.Nonempty
        · simp only [hp, ↓reduceDIte]
          by_cases ha : active.Nonempty
          · simp only [ha, ↓reduceDIte]
            split_ifs
            · exact Or.inl (Classical.choose_spec (Finset.exists_max_image pending (fun j => q * vnorm j) hp)).1
            · exact Or.inr (Classical.choose_spec (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)).1
          · simp only [ha, ↓reduceDIte]
            exact Or.inl (Classical.choose_spec (Finset.exists_max_image pending (fun j => q * vnorm j) hp)).1
        · simp only [hp, ↓reduceDIte]
          by_cases ha : active.Nonempty
          · simp only [ha, ↓reduceDIte]
            exact Or.inr (Classical.choose_spec (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)).1
          · exfalso; rcases hCand_ne with h | h <;> contradiction
  have hL_Ae : 0 < L (A e) := by
    rcases hAe_in with h | h <;> exact (Finset.mem_filter.mp h).2.1
  have hload_Ae : s.loads (A e) < T := by
    rcases hAe_in with h | h
    · exact lt_trans (Finset.mem_filter.mp h).2.2 hb_lt_T
    · exact (Finset.mem_filter.mp h).2.2.2
  have hnext_Ae : (st (e.1 + 1) e.2).loads (A e) = s.loads (A e) + vn (A e) e := by
    rw [hst_next]
    dsimp only [M, queueIntervalMachine]
    have hpick_eq : (M.step L s (fun j => v j e)).2 = A e := hA_e.symm
    dsimp only [M, queueIntervalMachine] at hpick_eq
    rw [hpick_eq]
    simp only [hL_Ae, ↓reduceIte, Function.update_self, vn]
  refine ⟨hL_Ae, hload_Ae, ?_, ?_⟩
  · -- Pending observer bounds
    intro hib
    have hi_pend : i ∈ pending := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLi, hib⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hAe_lt_b
      have hAe_pend : A e ∈ pending := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_Ae, hAe_lt_b⟩
      by_cases h1 : pHit.Nonempty
      · have hspec := Classical.choose_spec (Finset.exists_max_image pHit vnorm h1)
        have hAe_eq : A e = Classical.choose (Finset.exists_max_image pHit vnorm h1) := by
          rw [hA_e, hstep_pick]; simp only [h1, ↓reduceDIte]
        rw [← hAe_eq] at hspec
        have hAe_hit := (Finset.mem_filter.mp hspec.1).2
        have hle_vn : vnorm i ≤ vnorm (A e) := by
          by_cases hib_v : b ≤ vnorm i
          · exact hspec.2 i (Finset.mem_filter.mpr ⟨hi_pend, hib_v⟩)
          · push Not at hib_v; linarith
        simpa [vnorm, vn, hLi, hL_Ae] using hle_vn
      · have haFind_none : ¬ aFind.isSome := by
          intro h2
          have hpick_eq : A e = aFind.get h2 := by
            rw [hA_e, hstep_pick]; simp only [h1, ↓reduceDIte, h2]
          have hmem_q := List.mem_of_find?_eq_some (Option.get_mem h2)
          rw [← hpick_eq] at hmem_q
          have hge_b := ((hmem_e (A e)).mp hmem_q).2
          linarith
        have hscore : q * vnorm i ≤ q * vnorm (A e) := by
          rw [hA_e, hstep_pick] at hAe_pend ⊢
          simp only [h1, ↓reduceDIte, haFind_none, Bool.false_eq_true] at hAe_pend ⊢
          have hp : pending.Nonempty := ⟨i, hi_pend⟩
          simp only [hp, ↓reduceDIte] at hAe_pend ⊢
          split_ifs at hAe_pend ⊢ with ha hle
          · exact (Classical.choose_spec (Finset.exists_max_image pending (fun j => q * vnorm j) hp)).2 i hi_pend
          · exfalso
            have hpickA_mem := (Classical.choose_spec (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)).1
            have hmemA := (hmem_e _).mp (Finset.mem_filter.mp hpickA_mem).2.2.1
            have hb_eq : a_univ * Real.sqrt Q * (1 / (1 + K_univ * (n - 1 : ℕ) * Real.sqrt Q)) = b := rfl
            rw [hb_eq] at hmemA
            exact absurd (Finset.mem_filter.mp hAe_pend).2.2 (not_lt_of_ge hmemA.2)
          · exact (Classical.choose_spec (Finset.exists_max_image pending (fun j => q * vnorm j) hp)).2 i hi_pend
        have hq_pos : 0 < q := by linarith
        have hle_vn : vnorm i ≤ vnorm (A e) := le_of_mul_le_mul_left hscore hq_pos
        simpa [vnorm, vn, hLi, hL_Ae] using hle_vn
    · intro hAe_b hnext_lt
      have hpHit_empty : ¬ pHit.Nonempty := by
        intro h1
        have hpick_mem : A e ∈ pHit := by
          rw [hA_e, hstep_pick]; simp only [h1, ↓reduceDIte]
          exact (Classical.choose_spec (Finset.exists_max_image pHit vnorm h1)).1
        have := (Finset.mem_filter.mp (Finset.filter_subset _ _ hpick_mem)).2.2
        linarith
      have haFind_none : ¬ aFind.isSome := by
        intro h2
        have hpick_eq : A e = aFind.get h2 := by
          rw [hA_e, hstep_pick]; simp only [hpHit_empty, ↓reduceDIte, h2]
        have hp_find := List.find?_some (Option.get_mem h2)
        simp only [decide_eq_true_eq] at hp_find
        rw [← hpick_eq] at hp_find
        have : T ≤ vn (A e) e := by simpa [vnorm, vn, hL_Ae] using hp_find.2.2
        have := hnn_e (A e)
        linarith
      have hAe_act : A e ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_Ae, (hmem_e _).mpr ⟨hL_Ae, hAe_b⟩, hload_Ae⟩
      have hscore : q * vnorm i ≤ w_weight m (s.queue.idxOf (A e)) * vnorm (A e) := by
        rw [hA_e, hstep_pick]
        simp only [hpHit_empty, ↓reduceDIte, haFind_none, Bool.false_eq_true]
        have hp : pending.Nonempty := ⟨i, hi_pend⟩
        have ha : active.Nonempty := ⟨A e, hAe_act⟩
        simp only [hp, ↓reduceDIte, ha]
        split_ifs with hle
        · exfalso
          have hpickP := (Classical.choose_spec (Finset.exists_max_image pending (fun j => q * vnorm j) hp)).1
          have hpickP_lt := (Finset.mem_filter.mp hpickP).2.2
          have hAe_eq : A e = Classical.choose (Finset.exists_max_image pending (fun j => q * vnorm j) hp) := by
            rw [hA_e, hstep_pick]
            simp only [hpHit_empty, ↓reduceDIte, haFind_none, Bool.false_eq_true, hp, ha, hle, ↓reduceIte]
          rw [← hAe_eq] at hpickP_lt
          linarith
        · push Not at hle
          have hmaxP := (Classical.choose_spec (Finset.exists_max_image pending (fun j => q * vnorm j) hp)).2 i hi_pend
          exact hmaxP.trans hle.le
      have hw_le : w_weight m (s.queue.idxOf (A e)) ≤ 1 := by
        rw [← w_weight_zero m]
        exact w_weight_antitone m (Nat.zero_le _)
      have hvn_Ae_nn : 0 ≤ vnorm (A e) := by
        dsimp only [vnorm]; simp only [hL_Ae, ↓reduceIte]; exact div_nonneg (hv _ e) hL_Ae.le
      have hw_mul : w_weight m (s.queue.idxOf (A e)) * vnorm (A e) ≤ vnorm (A e) :=
        mul_le_of_le_one_left hvn_Ae_nn hw_le
      simpa [vnorm, vn, hLi, hL_Ae] using hscore.trans hw_mul
    · by_cases hi_b : vnorm i < b
      · left; simpa [vnorm, vn, hLi] using hi_b
      · right
        push Not at hi_b
        have h1 : pHit.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi_pend, hi_b⟩⟩
        have hspec := Classical.choose_spec (Finset.exists_max_image pHit vnorm h1)
        have hAe_eq : A e = Classical.choose (Finset.exists_max_image pHit vnorm h1) := by
          rw [hA_e, hstep_pick]; simp only [h1, ↓reduceDIte]
        rw [← hAe_eq] at hspec
        have hAe_mem := Finset.mem_filter.mp hspec.1
        have hAe_pend := Finset.mem_filter.mp hAe_mem.1
        have hmax := hspec.2 i (Finset.mem_filter.mpr ⟨hi_pend, hi_b⟩)
        refine ⟨hAe_pend.2.2, ?_, ?_⟩
        · simpa [vnorm, vn, hL_Ae] using hAe_mem.2
        · simpa [vnorm, vn, hLi, hL_Ae] using hmax
  · -- Active observer bounds
    intro hib
    set stf := st m_items (le_refl m_items)
    have hi_q : i ∈ s.queue := (hmem_e i).mpr ⟨hLi, hib⟩
    have hi_act : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLi, hi_q, hst_i_lt⟩
    have hpref : s.queue <+: stf.queue := queueInterval_prefix hn Q v L e.1 m_items _ (le_refl _) (Nat.le_of_lt e.2)
    have hidx_i : stf.queue.idxOf i = s.queue.idxOf i := list_prefix_idxOf hpref hi_q
    refine ⟨?_, ?_, ?_⟩
    · intro hAe_lt_b hnext_lt_b
      have hvn_lt_b : vnorm (A e) < b := by
        by_contra hge
        have : b ≤ s.loads (A e) + vn (A e) e := by
          have := hnn_e (A e)
          have hve : vn (A e) e = vnorm (A e) := by simp [vnorm, vn, hL_Ae]
          linarith
        linarith
      have hpHit_empty : ¬ pHit.Nonempty := by
        intro h1
        have hpick_mem : A e ∈ pHit := by
          rw [hA_e, hstep_pick]; simp only [h1, ↓reduceDIte]
          exact (Classical.choose_spec (Finset.exists_max_image pHit vnorm h1)).1
        exact absurd (Finset.mem_filter.mp hpick_mem).2 (not_le_of_gt hvn_lt_b)
      have haFind_none : ¬ aFind.isSome := by
        intro h2
        have hpick_eq : A e = aFind.get h2 := by
          rw [hA_e, hstep_pick]; simp only [hpHit_empty, ↓reduceDIte, h2]
        have hp_find := List.find?_some (Option.get_mem h2)
        simp only [decide_eq_true_eq] at hp_find
        rw [← hpick_eq] at hp_find
        have : T ≤ vn (A e) e := by simpa [vnorm, vn, hL_Ae] using hp_find.2.2
        have := hnn_e (A e)
        linarith [hb_lt_T]
      have hAe_pend : A e ∈ pending := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_Ae, hAe_lt_b⟩
      have hp : pending.Nonempty := ⟨A e, hAe_pend⟩
      have ha : active.Nonempty := ⟨i, hi_act⟩
      have hscore : w_weight m (s.queue.idxOf i) * vnorm i ≤ q * vnorm (A e) := by
        rw [hA_e, hstep_pick] at hAe_pend ⊢
        simp only [hpHit_empty, ↓reduceDIte, haFind_none, Bool.false_eq_true, hp, ha] at hAe_pend ⊢
        split_ifs at hAe_pend ⊢ with hle
        · have hmaxA := (Classical.choose_spec (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)).2 i hi_act
          exact hmaxA.trans hle
        · exfalso
          have hpickA := (Classical.choose_spec (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)).1
          have hmemA := (hmem_e _).mp (Finset.mem_filter.mp hpickA).2.2.1
          have hb_eq : a_univ * Real.sqrt Q * (1 / (1 + K_univ * (n - 1 : ℕ) * Real.sqrt Q)) = b := rfl
          rw [hb_eq] at hmemA
          exact absurd (Finset.mem_filter.mp hAe_pend).2.2 (not_lt_of_ge hmemA.2)
      simpa [vnorm, vn, hLi, hL_Ae, hidx_i] using hscore
    · intro hAe_b hnext_lt_T
      have hAe_q : A e ∈ s.queue := (hmem_e _).mpr ⟨hL_Ae, hAe_b⟩
      have hidx_Ae : stf.queue.idxOf (A e) = s.queue.idxOf (A e) := list_prefix_idxOf hpref hAe_q
      have hpHit_empty : ¬ pHit.Nonempty := by
        intro h1
        have hpick_mem : A e ∈ pHit := by
          rw [hA_e, hstep_pick]; simp only [h1, ↓reduceDIte]
          exact (Classical.choose_spec (Finset.exists_max_image pHit vnorm h1)).1
        have := (Finset.mem_filter.mp (Finset.filter_subset _ _ hpick_mem)).2.2
        linarith
      have haFind_none : ¬ aFind.isSome := by
        intro h2
        have hpick_eq : A e = aFind.get h2 := by
          rw [hA_e, hstep_pick]; simp only [hpHit_empty, ↓reduceDIte, h2]
        have hp_find := List.find?_some (Option.get_mem h2)
        simp only [decide_eq_true_eq] at hp_find
        rw [← hpick_eq] at hp_find
        have : T ≤ vn (A e) e := by simpa [vnorm, vn, hL_Ae] using hp_find.2.2
        have := hnn_e (A e)
        linarith
      have hAe_act : A e ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_Ae, hAe_q, hload_Ae⟩
      have ha : active.Nonempty := ⟨A e, hAe_act⟩
      have hscore : w_weight m (s.queue.idxOf i) * vnorm i ≤
          w_weight m (s.queue.idxOf (A e)) * vnorm (A e) := by
        rw [hA_e, hstep_pick] at hAe_act ⊢
        simp only [hpHit_empty, ↓reduceDIte, haFind_none, Bool.false_eq_true, ha] at hAe_act ⊢
        split_ifs at hAe_act ⊢ with hp hle
        · exfalso
          have hpickP := (Classical.choose_spec (Finset.exists_max_image pending (fun j => q * vnorm j) hp)).1
          have hlt_b := (Finset.mem_filter.mp hpickP).2.2
          have hle_b := (hmem_e _).mp (Finset.mem_filter.mp hAe_act).2.2.1
          have hb_eq : a_univ * Real.sqrt Q * (1 / (1 + K_univ * (n - 1 : ℕ) * Real.sqrt Q)) = b := rfl
          rw [hb_eq] at hle_b
          linarith
        · exact (Classical.choose_spec (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)).2 i hi_act
        · exact (Classical.choose_spec (Finset.exists_max_image active (fun j => w_weight m (s.queue.idxOf j) * vnorm j) ha)).2 i hi_act
      simpa [vnorm, vn, hLi, hL_Ae, hidx_i, hidx_Ae] using hscore
    · intro hAe_b hidx_lt
      have hAe_q : A e ∈ s.queue := (hmem_e _).mpr ⟨hL_Ae, hAe_b⟩
      have hidx_Ae : stf.queue.idxOf (A e) = s.queue.idxOf (A e) := list_prefix_idxOf hpref hAe_q
      rw [hidx_i, hidx_Ae] at hidx_lt
      have hpHit_empty : ¬ pHit.Nonempty := by
        intro h1
        have hpick_mem : A e ∈ pHit := by
          rw [hA_e, hstep_pick]; simp only [h1, ↓reduceDIte]
          exact (Classical.choose_spec (Finset.exists_max_image pHit vnorm h1)).1
        have := (Finset.mem_filter.mp (Finset.filter_subset _ _ hpick_mem)).2.2
        linarith
      by_contra hge
      push Not at hge
      have hi_pred : decide (0 < L i ∧ s.loads i < T ∧ T ≤ vnorm i) = true := by
        rw [decide_eq_true_eq]
        exact ⟨hLi, hst_i_lt, by simpa [vnorm, vn, hLi] using hge⟩
      have h2 : aFind.isSome := by
        dsimp only [aFind]
        rw [List.find?_isSome]
        exact ⟨i, hi_q, hi_pred⟩
      have hpick_eq : A e = aFind.get h2 := by
        rw [hA_e, hstep_pick]; simp only [hpHit_empty, ↓reduceDIte, h2]
      have hle_idx := list_find?_idxOf_le s.queue _ (Option.get_mem h2) hi_q hi_pred
      rw [← hpick_eq] at hle_idx
      omega

lemma bracket_le_amK {n : ℕ} (hn : 2 ≤ n) (rk : Fin n → ℕ)
    (hrk_inj : Function.Injective rk) (hrk_le : ∀ j, rk j ≤ n - 1) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, w_weight (n - 1) (rk j) + ((n - 1 - rk i : ℕ) : ℝ) * a_univ) /
      w_weight (n - 1) (rk i) + ((n - 1 - rk i : ℕ) : ℝ) ≤
      a_univ * ((n - 1 : ℕ) : ℝ) * K_univ := by
  set m := n - 1
  have hm : 1 ≤ m := by omega
  have hwi_pos : 0 < w_weight m (rk i) := w_weight_pos (hrk_le i)
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, w_weight m (rk j) ≤
      (∑ k ∈ Finset.range (m + 1), w_weight m k) - w_weight m (rk i) := by
    have hadd : ∑ j ∈ Finset.univ.erase i, w_weight m (rk j) + w_weight m (rk i) =
        ∑ j : Fin n, w_weight m (rk j) := Finset.sum_erase_add Finset.univ (fun j => w_weight m (rk j)) (Finset.mem_univ i)
    have himg : ∑ j : Fin n, w_weight m (rk j) = ∑ k ∈ Finset.univ.image rk, w_weight m k :=
      (Finset.sum_image (fun a _ b _ h => hrk_inj h)).symm
    have hsub : ∑ k ∈ Finset.univ.image rk, w_weight m k ≤ ∑ k ∈ Finset.range (m + 1), w_weight m k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le j))
      · intro k hk _
        exact (w_weight_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
    linarith
  have hbud := weights_budget hm
  have hle_num : ∑ j ∈ Finset.univ.erase i, w_weight m (rk j) + ((m - rk i : ℕ) : ℝ) * a_univ ≤
      (d_param m - rk i * a_univ) - w_weight m (rk i) := by
    have hsub_cast : ((m - rk i : ℕ) : ℝ) = (m : ℝ) - rk i := Nat.cast_sub (hrk_le i)
    rw [hsub_cast]
    linarith
  have hdiv1 : (∑ j ∈ Finset.univ.erase i, w_weight m (rk j) + ((m - rk i : ℕ) : ℝ) * a_univ) /
      w_weight m (rk i) ≤ ((d_param m - rk i * a_univ) - w_weight m (rk i)) / w_weight m (rk i) :=
    div_le_div_of_nonneg_right hle_num hwi_pos.le
  have hid : ((d_param m - rk i * a_univ) - w_weight m (rk i)) / w_weight m (rk i) + ((m - rk i : ℕ) : ℝ) =
      a_univ * (m : ℝ) * K_univ := by
    have hsub_cast : ((m - rk i : ℕ) : ℝ) = (m : ℝ) - rk i := Nat.cast_sub (hrk_le i)
    rw [hsub_cast]
    unfold w_weight d_param B_univ
    have haK : 0 ≤ a_univ * K_univ - 1 := by unfold K_univ; unfold a_univ; norm_num
    have hd : 0 < 1 + (m : ℝ) * (a_univ * K_univ - 1) + rk i := by positivity
    have hw_ne : w_weight m (rk i) ≠ 0 := hwi_pos.ne'
    have hnum_ne : 1 + (m : ℝ) * (a_univ * K_univ - 1) - (rk i : ℝ) * a_univ ≠ 0 := by
      have hri_le : (rk i : ℝ) ≤ m := by exact_mod_cast hrk_le i
      have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
      unfold K_univ; unfold a_univ
      linarith
    have hw_eq : (1 + (m : ℝ) * (a_univ * K_univ - 1) - (rk i : ℝ) * a_univ) /
        w_weight m (rk i) = 1 + (m : ℝ) * (a_univ * K_univ - 1) + rk i := by
      unfold w_weight d_param B_univ
      field_simp [hd.ne']
      rw [mul_comm a_univ (rk i : ℝ), div_self hnum_ne]
    calc ((1 + (m : ℝ) * (a_univ * K_univ - 1) - (rk i : ℝ) * a_univ) - w_weight m (rk i)) /
          w_weight m (rk i) + ((m : ℝ) - rk i)
        = (1 + (m : ℝ) * (a_univ * K_univ - 1) - (rk i : ℝ) * a_univ) / w_weight m (rk i) - 1 +
          ((m : ℝ) - rk i) := by
            rw [sub_div, div_self hw_ne]
      _ = (1 + (m : ℝ) * (a_univ * K_univ - 1) + rk i) - 1 + ((m : ℝ) - rk i) := by rw [hw_eq]
      _ = a_univ * (m : ℝ) * K_univ := by ring
  linarith

theorem queueIntervalAlg_guarantee {n m_items : ℕ} (hn : 2 ≤ n) {Q : ℝ} (hQ : 1 ≤ Q)
    (v : Valuation n m_items) (hv : ∀ i e, 0 ≤ v i e)
    (L U : Fin n → ℝ)
    (hLU : ∀ i, 0 ≤ L i ∧ L i ≤ goodsMMS v i ∧ goodsMMS v i ≤ U i ∧ U i ≤ Q * L i) :
    let A := runOnline (queueIntervalAlg n hn Q) L v
    isGoodsAlphaMMS v (1 / (1 + (47 / 17 : ℝ) * (n - 1 : ℕ) * Real.sqrt Q)) A ∧
    (1 / (1 + 3 * (n - 1 : ℕ) * Real.sqrt Q) : ℝ) <
      1 / (1 + (47 / 17 : ℝ) * (n - 1 : ℕ) * Real.sqrt Q) := by
  set m := n - 1
  set q := Real.sqrt Q
  have hm1 : 1 ≤ m := by omega
  rcases interval_algebra hm1 hQ with ⟨hq1, hq2, hr_pos, hr_le, hb_pos, hb_lt_T, _, hm_id, hrb_id, _, hr_lt⟩
  have hK47 : K_univ = 47 / 17 := by unfold K_univ a_univ; norm_num
  set r := 1 / (1 + K_univ * m * q)
  set b := a_univ * q * r
  set T := q ^ 2 * r
  set M := queueIntervalMachine n hn Q
  set A := runOnline M.toAllocator L v
  have hA_eq : A = runOnline (queueIntervalAlg n hn Q) L v := rfl
  refine ⟨?_, by dsimp only [r, m, q] at hr_lt; simpa [hK47] using hr_lt⟩
  intro i
  rw [← hK47]
  change r * goodsMMS v i ≤ bundleValue v i A i
  have hL : ∀ j, 0 ≤ L j := fun j => (hLU j).1
  rcases hLU i with ⟨hLi_nn, hLi_mms, hmms_Ui, hUi_Q⟩
  rcases eq_or_lt_of_le hLi_nn with hLi0 | hLi_pos
  · have hmms0 : goodsMMS v i = 0 := by
      have := goodsMMS_nonneg v hv i
      linarith [show Q * L i = 0 by rw [← hLi0, mul_zero]]
    rw [hmms0, mul_zero]
    exact bundleValue_nonneg v hv i A i
  · set st := fun (k : ℕ) (hk : k ≤ m_items) => M.stateAt L v k hk
    set stf := st m_items (le_refl m_items)
    set vn := fun (j : Fin n) (e : Fin m_items) => v j e / L j
    have hinv_f := queueInterval_inv hn hQ v hv L hL m_items (le_refl m_items)
    rcases hinv_f with ⟨hnodup_f, hpos_f, hloads_f, hmem_f, hnn_f⟩
    have hstf_i_eq : stf.loads i = bundleValue v i A i / L i := by
      have := hloads_f i
      simp only [hLi_pos, ↓reduceIte] at this
      rw [this]
      unfold bundleValue bundle
      simp only [Finset.sum_filter, Finset.sum_div]
      apply Finset.sum_congr rfl; intro e _; simp only [e.2, true_and, ite_div, zero_div]; rfl
    by_cases hi_T : T ≤ stf.loads i
    · have hmms_le : goodsMMS v i ≤ q ^ 2 * L i := by
        calc goodsMMS v i ≤ U i := hmms_Ui
          _ ≤ Q * L i := hUi_Q
          _ = q ^ 2 * L i := by rw [hq2]
      calc r * goodsMMS v i ≤ r * (q ^ 2 * L i) := mul_le_mul_of_nonneg_left hmms_le hr_pos.le
        _ = T * L i := by dsimp only [T]; ring
        _ ≤ stf.loads i * L i := mul_le_mul_of_nonneg_right hi_T hLi_pos.le
        _ = bundleValue v i A i := by rw [hstf_i_eq, div_mul_cancel₀ _ hLi_pos.ne']
    · push Not at hi_T
      have hstep := queueInterval_step_analysis hn hQ v hv L hL i hLi_pos hi_T
      change ∀ e : Fin m_items,
        0 < L (A e) ∧ (st e.1 (Nat.le_of_lt e.2)).loads (A e) < T ∧
        ((st e.1 (Nat.le_of_lt e.2)).loads i < b →
          ((st e.1 (Nat.le_of_lt e.2)).loads (A e) < b → vn i e ≤ vn (A e) e) ∧
          (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads (A e) → (st (e.1 + 1) e.2).loads (A e) < T → q * vn i e ≤ vn (A e) e) ∧
          (vn i e < b ∨ ((st e.1 (Nat.le_of_lt e.2)).loads (A e) < b ∧ b ≤ vn (A e) e ∧ vn i e ≤ vn (A e) e))) ∧
        (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads i →
          ((st e.1 (Nat.le_of_lt e.2)).loads (A e) < b → (st (e.1 + 1) e.2).loads (A e) < b →
            w_weight m (stf.queue.idxOf i) * vn i e ≤ q * vn (A e) e) ∧
          (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads (A e) → (st (e.1 + 1) e.2).loads (A e) < T →
            w_weight m (stf.queue.idxOf i) * vn i e ≤ w_weight m (stf.queue.idxOf (A e)) * vn (A e) e) ∧
          (b ≤ (st e.1 (Nat.le_of_lt e.2)).loads (A e) →
            stf.queue.idxOf i < stf.queue.idxOf (A e) → vn i e < T)) at hstep
      have hvn_nn : ∀ j e, 0 < L j → 0 ≤ vn j e := fun j e hLj => div_nonneg (hv j e) hLj.le
      have hvn_i_nn : ∀ e, 0 ≤ vn i e := fun e => hvn_nn i e hLi_pos
      have hmms_norm : 1 ≤ goodsMMS v i / L i := (one_le_div hLi_pos).mpr hLi_mms
      have hdel : ∀ (S : Finset (Fin m_items)), S.card ≤ m →
          goodsMMS v i / L i ≤ ∑ e ∈ Finset.univ \ S, vn i e := by
        intro S hS
        have hd := deletion_lemma_one_per_opponent (by omega) v hv i S hS
        rw [div_le_iff₀ hLi_pos, Finset.sum_mul]
        refine hd.trans_eq ?_
        apply Finset.sum_congr rfl; intro e _
        dsimp only [vn]; exact (div_mul_cancel₀ _ hLi_pos.ne').symm
      have hloads_mono : ∀ (j : Fin n) k₁ k₂ (hk₁ : k₁ ≤ m_items) (hk₂ : k₂ ≤ m_items), k₁ ≤ k₂ →
          (st k₁ hk₁).loads j ≤ (st k₂ hk₂).loads j :=
        fun j => queueInterval_loads_mono hn hQ v hv L hL j
      have hloads_item_sum : ∀ (j : Fin n) (hLj : 0 < L j) (k : ℕ) (hk : k ≤ m_items)
          (E : Finset (Fin m_items)) (hE : ∀ e ∈ E, e.1 < k ∧ A e = j),
          ∑ e ∈ E, vn j e ≤ (st k hk).loads j := by
        intro j hLj k hk E hE
        have hjk := (queueInterval_inv hn hQ v hv L hL k hk).2.2.1 j
        simp only [hLj, ↓reduceIte] at hjk
        rw [hjk]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hE e he
        · intro e _ _; exact hvn_nn j e hLj
      let crossB : Fin n → Finset (Fin m_items) := fun j =>
        Finset.univ.filter fun e : Fin m_items =>
          A e = j ∧ (st e.1 (Nat.le_of_lt e.2)).loads j < b ∧ b ≤ (st (e.1 + 1) e.2).loads j
      have hcrossB_card : ∀ j, (crossB j).card ≤ 1 := by
        intro j
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        simp only [crossB, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have := hloads_mono j (e₁.1 + 1) e₂.1 e₁.2 (Nat.le_of_lt e₂.2) (by omega)
          linarith
        · have := hloads_mono j (e₂.1 + 1) e₁.1 e₂.2 (Nat.le_of_lt e₁.2) (by omega)
          linarith
      let crossT : Fin n → Finset (Fin m_items) := fun j =>
        Finset.univ.filter fun e : Fin m_items =>
          A e = j ∧ (st e.1 (Nat.le_of_lt e.2)).loads j < T ∧ T ≤ (st (e.1 + 1) e.2).loads j
      have hcrossT_card : ∀ j, (crossT j).card ≤ 1 := by
        intro j
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        simp only [crossT, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have := hloads_mono j (e₁.1 + 1) e₂.1 e₁.2 (Nat.le_of_lt e₂.2) (by omega)
          linarith
        · have := hloads_mono j (e₂.1 + 1) e₁.1 e₂.2 (Nat.le_of_lt e₁.2) (by omega)
          linarith
      have hsum_partition : ∀ (S : Finset (Fin m_items)),
          ∑ e ∈ Finset.univ \ S, vn i e ≤
          stf.loads i + ∑ j ∈ Finset.univ.erase i,
            ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e := by
        intro S
        have hpart : Finset.univ \ S =
            ((Finset.univ \ S).filter (fun e => A e = i)) ∪
            (Finset.univ.erase i).biUnion (fun j => (Finset.univ \ S).filter (fun e => A e = j)) := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_biUnion, Finset.mem_erase, ne_eq, true_and]
          constructor
          · intro he
            by_cases hAi : A e = i
            · exact Or.inl ⟨he, hAi⟩
            · exact Or.inr ⟨A e, ⟨hAi, trivial⟩, he, rfl⟩
          · rintro (⟨he, _⟩ | ⟨j, _, he, _⟩) <;> exact he
        have hdisj_i : Disjoint ((Finset.univ \ S).filter (fun e => A e = i))
            ((Finset.univ.erase i).biUnion (fun j => (Finset.univ \ S).filter (fun e => A e = j))) := by
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase] at he₁ he₂
          rcases he₂ with ⟨j, hj, he₂⟩
          exact hj.1 (he₂.2.symm.trans he₁.2)
        have hdisj_j : Set.PairwiseDisjoint ↑(Finset.univ.erase i)
            (fun j => (Finset.univ \ S).filter (fun e => A e = j)) := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          simp only [Finset.mem_filter] at he₁ he₂
          exact hne (he₁.2.symm.trans he₂.2)
        have hlhs : ∑ e ∈ Finset.univ \ S, vn i e =
            (∑ e ∈ (Finset.univ \ S).filter (fun e => A e = i), vn i e) +
            ∑ j ∈ Finset.univ.erase i, ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e := by
          conv_lhs => rw [hpart]
          rw [Finset.sum_union hdisj_i, Finset.sum_biUnion hdisj_j]
        rw [hlhs]
        exact add_le_add (hloads_item_sum i hLi_pos m_items (le_refl _) _ fun e he => by
          simp only [Finset.mem_filter] at he; exact ⟨e.2, he.2⟩) (le_refl _)
      by_cases hi_b : stf.loads i < b
      · -- Case A: permanently pending agent
        let S : Finset (Fin m_items) := (Finset.univ.erase i).biUnion crossB
        have hS_card : S.card ≤ m := by
          calc S.card ≤ ∑ j ∈ Finset.univ.erase i, (crossB j).card := Finset.card_biUnion_le
            _ ≤ ∑ _ ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hcrossB_card j
            _ = (Finset.univ.erase i).card := by simp
            _ = m := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        have hpeer : ∀ j ∈ Finset.univ.erase i,
            ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e ≤ 2 * b + T / q := by
          intro j hj
          set E := (Finset.univ \ S).filter (fun e => A e = j)
          by_cases hE_empty : E = ∅
          · rw [hE_empty, Finset.sum_empty]
            positivity
          have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_empty
          obtain ⟨e₀, he₀⟩ := hE_ne
          have hAj : A e₀ = j := (Finset.mem_filter.mp he₀).2
          have hLj_pos : 0 < L j := by rw [← hAj]; exact (hstep e₀).1
          let pre := E.filter fun e => (st (e.1 + 1) e.2).loads j < b
          let act := E.filter fun e => b ≤ (st e.1 (Nat.le_of_lt e.2)).loads j
          have hE_sub : E ⊆ pre ∪ act := by
            intro e he
            have he_mem := Finset.mem_filter.mp he
            have heS : e ∉ crossB j := fun hcb =>
              (Finset.mem_sdiff.mp he_mem.1).2 (Finset.mem_biUnion.mpr ⟨j, hj, hcb⟩)
            simp only [crossB, Finset.mem_filter, Finset.mem_univ, true_and, he_mem.2, true_and,
              not_and, not_le] at heS
            rw [Finset.mem_union]
            by_cases hlt : (st e.1 (Nat.le_of_lt e.2)).loads j < b
            · exact Or.inl (Finset.mem_filter.mpr ⟨he, heS hlt⟩)
            · push Not at hlt; exact Or.inr (Finset.mem_filter.mpr ⟨he, hlt⟩)
          have hpre_le : ∑ e ∈ pre, vn i e ≤ b := by
            by_cases hpre_e : pre = ∅
            · rw [hpre_e, Finset.sum_empty]; exact hb_pos.le
            have hpre_ne : pre.Nonempty := Finset.nonempty_iff_ne_empty.mpr hpre_e
            set emax := pre.max' hpre_ne
            have hemax_mem := Finset.mem_filter.mp (pre.max'_mem hpre_ne)
            have hemax_A : A emax = j := (Finset.mem_filter.mp hemax_mem.1).2
            calc ∑ e ∈ pre, vn i e
                ≤ ∑ e ∈ pre, vn j e := by
                  apply Finset.sum_le_sum; intro e he
                  have hm := Finset.mem_filter.mp he
                  have hAe : A e = j := (Finset.mem_filter.mp hm.1).2
                  have hi_e : (st e.1 (Nat.le_of_lt e.2)).loads i < b :=
                    lt_of_le_of_lt (hloads_mono i e.1 m_items _ (le_refl _) (Nat.le_of_lt e.2)) hi_b
                  have he_le : (st e.1 (Nat.le_of_lt e.2)).loads j ≤ (st (e.1 + 1) e.2).loads j :=
                    hloads_mono j e.1 (e.1 + 1) _ e.2 (Nat.le_succ _)
                  have hle_vn := ((hstep e).2.2.1 hi_e).1 (by rw [hAe]; exact lt_of_le_of_lt he_le hm.2)
                  rwa [hAe] at hle_vn
              _ ≤ (st (emax.1 + 1) emax.2).loads j :=
                  hloads_item_sum j hLj_pos (emax.1 + 1) emax.2 pre fun e he =>
                    ⟨Nat.lt_succ_of_le (Finset.le_max' pre e he),
                      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
              _ ≤ b := hemax_mem.2.le
          have hact_le : ∑ e ∈ act, vn i e ≤ b + T / q := by
            by_cases hact_e : act = ∅
            · rw [hact_e, Finset.sum_empty]; positivity
            have hact_ne : act.Nonempty := Finset.nonempty_iff_ne_empty.mpr hact_e
            set emax := act.max' hact_ne
            have hemax_mem := act.max'_mem hact_ne
            have hemax_A : A emax = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hemax_mem).1).2
            have hemax_b : b ≤ (st emax.1 (Nat.le_of_lt emax.2)).loads j :=
              (Finset.mem_filter.mp hemax_mem).2
            have hemax_T : (st emax.1 (Nat.le_of_lt emax.2)).loads j < T := by
              rw [← hemax_A]; exact (hstep emax).2.1
            have hemax_i_lt : (st emax.1 (Nat.le_of_lt emax.2)).loads i < b :=
              lt_of_le_of_lt (hloads_mono i emax.1 m_items _ (le_refl _) (Nat.le_of_lt emax.2)) hi_b
            have hemax_val : vn i emax ≤ b := by
              rcases ((hstep emax).2.2.1 hemax_i_lt).2.2 with hlt | ⟨hAe_lt, _, _⟩
              · exact hlt.le
              · exfalso; rw [hemax_A] at hAe_lt; linarith
            have hq_pos : 0 < q := by linarith
            have hrest_le : ∑ e ∈ act.erase emax, vn i e ≤ T / q := by
              have hmul : q * ∑ e ∈ act.erase emax, vn i e ≤ T := by
                rw [Finset.mul_sum]
                calc ∑ e ∈ act.erase emax, q * vn i e
                    ≤ ∑ e ∈ act.erase emax, vn j e := by
                      apply Finset.sum_le_sum; intro e he
                      have he_ne : e ≠ emax := (Finset.mem_erase.mp he).1
                      have he_act := Finset.mem_filter.mp (Finset.mem_erase.mp he).2
                      have he_A : A e = j := (Finset.mem_filter.mp he_act.1).2
                      have he_lt_max : e.1 < emax.1 :=
                        lt_of_le_of_ne (Finset.le_max' act e (Finset.mem_erase.mp he).2)
                          (Fin.val_ne_of_ne he_ne)
                      have hnext_lt : (st (e.1 + 1) e.2).loads j < T :=
                        lt_of_le_of_lt (hloads_mono j (e.1 + 1) emax.1 _ (Nat.le_of_lt emax.2) he_lt_max) hemax_T
                      have hi_e : (st e.1 (Nat.le_of_lt e.2)).loads i < b :=
                        lt_of_le_of_lt (hloads_mono i e.1 m_items _ (le_refl _) (Nat.le_of_lt e.2)) hi_b
                      have h := ((hstep e).2.2.1 hi_e).2.1 (by rw [he_A]; exact he_act.2) (by rw [he_A]; exact hnext_lt)
                      rwa [he_A] at h
                  _ ≤ (st emax.1 (Nat.le_of_lt emax.2)).loads j :=
                      hloads_item_sum j hLj_pos emax.1 (Nat.le_of_lt emax.2) (act.erase emax) fun e he =>
                        ⟨lt_of_le_of_ne (Finset.le_max' act e (Finset.mem_erase.mp he).2)
                          (Fin.val_ne_of_ne (Finset.mem_erase.mp he).1),
                          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1).2⟩
                  _ ≤ T := hemax_T.le
              exact (le_div_iff₀' hq_pos).mpr hmul
            rw [← Finset.add_sum_erase act (fun e => vn i e) hemax_mem]
            linarith
          calc ∑ e ∈ E, vn i e
              ≤ ∑ e ∈ pre ∪ act, vn i e :=
                Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun e _ _ => hvn_i_nn e
            _ ≤ ∑ e ∈ pre, vn i e + ∑ e ∈ act, vn i e := by
                rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
                exact add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                  (fun e _ _ => hvn_i_nn e))
            _ ≤ 2 * b + T / q := by linarith
        have htot : goodsMMS v i / L i ≤ stf.loads i + (m : ℝ) * (2 * b + T / q) := by
          calc goodsMMS v i / L i ≤ ∑ e ∈ Finset.univ \ S, vn i e := hdel S hS_card
            _ ≤ stf.loads i + ∑ j ∈ Finset.univ.erase i,
                  ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e := hsum_partition S
            _ ≤ stf.loads i + ∑ _ ∈ Finset.univ.erase i, (2 * b + T / q) :=
                add_le_add (le_refl _) (Finset.sum_le_sum fun j hj => hpeer j hj)
            _ = stf.loads i + (m : ℝ) * (2 * b + T / q) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
        have hr_le_stf : r ≤ stf.loads i := by
          dsimp only [b, T, r, q] at *
          rw [hm_id] at htot
          linarith [hmms_norm]
        have hge_r : r * (goodsMMS v i / L i) ≤ stf.loads i := by
          have hmul : r * (goodsMMS v i / L i) ≤ r * (stf.loads i + (1 - r)) :=
            mul_le_mul_of_nonneg_left (by dsimp only [b, T, r, q] at htot; rw [hm_id] at htot; exact htot) hr_pos.le
          have h1mr : r * (1 - r) ≤ (1 - r) * stf.loads i := by
            rw [mul_comm r (1 - r)]
            exact mul_le_mul_of_nonneg_left hr_le_stf (by linarith)
          linarith
        rw [hstf_i_eq, ← mul_div_assoc] at hge_r
        exact (div_le_div_iff_of_pos_right hLi_pos).mp hge_r
      · -- Case B: active observer
        push Not at hi_b
        have hi_q : i ∈ stf.queue := (hmem_f i).mpr ⟨hLi_pos, hi_b⟩
        let restQ : List (Fin n) := (Finset.univ.filter (fun j : Fin n => j ∉ stf.queue)).sort (· ≤ ·)
        let fullQ : List (Fin n) := stf.queue ++ restQ
        have hrest_nodup : restQ.Nodup := Finset.sort_nodup _ _
        have hfull_nodup : fullQ.Nodup := by
          rw [List.nodup_append]
          refine ⟨hnodup_f, hrest_nodup, fun j hj1 j' hj2 h => ?_⟩
          rw [Finset.mem_sort, Finset.mem_filter] at hj2
          subst h
          exact hj2.2 hj1
        have hfull_mem : ∀ j : Fin n, j ∈ fullQ := by
          intro j
          rw [List.mem_append]
          by_cases hj : j ∈ stf.queue
          · exact Or.inl hj
          · exact Or.inr (by rw [Finset.mem_sort, Finset.mem_filter]; exact ⟨Finset.mem_univ j, hj⟩)
        have hfull_len : fullQ.length = n := by
          have hfin : fullQ.toFinset = Finset.univ := by
            ext j; simp [hfull_mem j]
          rw [← List.toFinset_card_of_nodup hfull_nodup, hfin, Finset.card_fin]
        let rk : Fin n → ℕ := fun j => fullQ.idxOf j
        have hrk_inj : Function.Injective rk := by
          intro j₁ j₂ h
          have h1 : rk j₁ < fullQ.length := List.idxOf_lt_length_of_mem (hfull_mem j₁)
          have h2 : rk j₂ < fullQ.length := List.idxOf_lt_length_of_mem (hfull_mem j₂)
          have hg1 := List.getElem_idxOf h1
          have hg2 := List.getElem_idxOf h2
          rw [← hg1, ← hg2]
          congr 1
        have hrk_le : ∀ j, rk j ≤ m := fun j => by
          have h1 := List.idxOf_lt_length_of_mem (hfull_mem j)
          rw [hfull_len] at h1
          dsimp only [rk, m]
          omega
        have hrk_q : ∀ j ∈ stf.queue, rk j = stf.queue.idxOf j :=
          fun j hj => list_prefix_idxOf (List.prefix_append _ _) hj
        have hrk_nq : ∀ j ∉ stf.queue, stf.queue.length ≤ rk j := by
          intro j hj
          by_contra hlt
          push Not at hlt
          have hlt_full : rk j < fullQ.length := by
            rw [hfull_len]; exact lt_of_lt_of_le hlt (by have := hnodup_f.length_le_card; simpa using this)
          have hg := List.getElem_idxOf hlt_full
          have hget_pre : fullQ[rk j]'hlt_full = stf.queue[rk j]'hlt := List.getElem_append_left hlt
          rw [hget_pre] at hg
          exact hj (hg ▸ List.getElem_mem hlt)
        have hri_eq : rk i = stf.queue.idxOf i := hrk_q i hi_q
        have hwi_pos : 0 < w_weight m (rk i) := w_weight_pos (hrk_le i)
        have hwi_le1 : w_weight m (rk i) ≤ 1 := by
          rw [← w_weight_zero m]; exact w_weight_antitone m (Nat.zero_le _)
        let S : Finset (Fin m_items) := (Finset.univ.erase i).biUnion fun j =>
          if rk j < rk i then crossT j else crossB j
        have hS_card : S.card ≤ m := by
          calc S.card ≤ ∑ j ∈ Finset.univ.erase i, (if rk j < rk i then crossT j else crossB j).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _ ∈ Finset.univ.erase i, 1 := by
                apply Finset.sum_le_sum; intro j _
                split_ifs <;> [exact hcrossT_card j; exact hcrossB_card j]
            _ = m := by simp [Finset.card_erase_of_mem (Finset.mem_univ i), m]
        have hearlier : ∀ j ∈ Finset.univ.erase i, rk j < rk i →
            ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e ≤
              (w_weight m (rk j) / w_weight m (rk i)) * T := by
          intro j hj hlt_rk
          set E := (Finset.univ \ S).filter (fun e => A e = j)
          by_cases hE_e : E = ∅
          · rw [hE_e, Finset.sum_empty]
            exact mul_nonneg (div_nonneg (w_weight_pos (hrk_le j)).le hwi_pos.le) (by positivity)
          have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_e
          obtain ⟨e₀, he₀⟩ := id hE_ne
          have hLj_pos : 0 < L j := by rw [← (Finset.mem_filter.mp he₀).2]; exact (hstep e₀).1
          set emax := E.max' hE_ne
          have hemax_A : A emax = j := (Finset.mem_filter.mp (E.max'_mem hE_ne)).2
          have hemax_T : (st emax.1 (Nat.le_of_lt emax.2)).loads j < T := by
            rw [← hemax_A]; exact (hstep emax).2.1
          have hw_ge : w_weight m (rk i) ≤ w_weight m (rk j) := w_weight_antitone m hlt_rk.le
          have hj_q : j ∈ stf.queue := by
            by_contra hnj
            have := hrk_nq j hnj
            have := List.idxOf_lt_length_of_mem hi_q
            omega
          have hrk_j_q : rk j = stf.queue.idxOf j := hrk_q j hj_q
          have hmul : w_weight m (rk i) * ∑ e ∈ E, vn i e ≤ w_weight m (rk j) * T := by
            rw [Finset.mul_sum]
            calc ∑ e ∈ E, w_weight m (rk i) * vn i e
                ≤ ∑ e ∈ E, w_weight m (rk j) * vn j e := by
                  apply Finset.sum_le_sum; intro e he
                  have he_mem := Finset.mem_filter.mp he
                  have he_A : A e = j := he_mem.2
                  have he_next_lt : (st (e.1 + 1) e.2).loads j < T := by
                    by_cases heq : e = emax
                    · rw [heq] at he_mem
                      have heS : emax ∉ crossT j := fun hct =>
                        (Finset.mem_sdiff.mp he_mem.1).2 (Finset.mem_biUnion.mpr ⟨j, hj, by simp [hlt_rk, hct]⟩)
                      simp only [crossT, Finset.mem_filter, Finset.mem_univ, true_and, hemax_A, true_and,
                        hemax_T, not_le] at heS
                      rw [heq]; exact heS
                    · have he_lt : e.1 < emax.1 :=
                        lt_of_le_of_ne (Finset.le_max' E e he) (Fin.val_ne_of_ne heq)
                      exact lt_of_le_of_lt (hloads_mono j (e.1 + 1) emax.1 _ (Nat.le_of_lt emax.2) he_lt) hemax_T
                  by_cases hib_e : (st e.1 (Nat.le_of_lt e.2)).loads i < b
                  · have hj_lt_b : (st e.1 (Nat.le_of_lt e.2)).loads j < b ∨ b ≤ (st e.1 (Nat.le_of_lt e.2)).loads j :=
                      lt_or_ge _ _
                    rcases hj_lt_b with hjb | hjb
                    · have hle := ((hstep e).2.2.1 hib_e).1 (by rw [he_A]; exact hjb)
                      rw [he_A] at hle
                      have hvn_j_nn := hvn_nn j e hLj_pos
                      calc w_weight m (rk i) * vn i e ≤ w_weight m (rk i) * vn j e :=
                            mul_le_mul_of_nonneg_left hle hwi_pos.le
                        _ ≤ w_weight m (rk j) * vn j e :=
                            mul_le_mul_of_nonneg_right hw_ge hvn_j_nn
                    · have hle := ((hstep e).2.2.1 hib_e).2.1 (by rw [he_A]; exact hjb) (by rw [he_A]; exact he_next_lt)
                      rw [he_A] at hle
                      have hvn_j_nn := hvn_nn j e hLj_pos
                      have hle1 : vn i e ≤ vn j e := by nlinarith
                      calc w_weight m (rk i) * vn i e ≤ w_weight m (rk i) * vn j e :=
                            mul_le_mul_of_nonneg_left hle1 hwi_pos.le
                        _ ≤ w_weight m (rk j) * vn j e :=
                            mul_le_mul_of_nonneg_right hw_ge hvn_j_nn
                  · push Not at hib_e
                    have hjb : b ≤ (st e.1 (Nat.le_of_lt e.2)).loads j := by
                      by_contra hlt_jb
                      have hpref_e := queueInterval_prefix hn Q v L e.1 m_items (Nat.le_of_lt e.2) (le_refl _) (Nat.le_of_lt e.2)
                      have hi_eq := ((queueInterval_inv hn hQ v hv L hL e.1 (Nat.le_of_lt e.2)).2.2.2.1 i).mpr ⟨hLi_pos, hib_e⟩
                      have hj_ne : j ∉ (st e.1 (Nat.le_of_lt e.2)).queue := fun hq =>
                        hlt_jb (((queueInterval_inv hn hQ v hv L hL e.1 (Nat.le_of_lt e.2)).2.2.2.1 j).mp hq).2
                      have hi_idx : stf.queue.idxOf i = (st e.1 (Nat.le_of_lt e.2)).queue.idxOf i :=
                        list_prefix_idxOf hpref_e hi_eq
                      have hj_len : (st e.1 (Nat.le_of_lt e.2)).queue.length ≤ stf.queue.idxOf j := by
                        by_contra hlt_len
                        push Not at hlt_len
                        have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj_q)
                        have hpre_eq : ∀ {l₁ l₂ : List (Fin n)} (hp : l₁ <+: l₂) {k} (hk : k < l₁.length),
                            l₂[k]'(lt_of_lt_of_le hk hp.length_le) = l₁[k]'hk := by
                          intro l₁ l₂ ⟨t, ht⟩ k hk; subst ht; exact List.getElem_append_left hk
                        have heq_g := hpre_eq hpref_e hlt_len
                        rw [hg] at heq_g
                        exact hj_ne (heq_g.symm ▸ List.getElem_mem hlt_len)
                      have := List.idxOf_lt_length_of_mem hi_eq
                      have hlt_q := hlt_rk
                      rw [hri_eq, hrk_j_q] at hlt_q
                      dsimp only [st, M] at *
                      exact False.elim (by omega)
                    have hact2 := ((hstep e).2.2.2 hib_e).2.1 (by rw [he_A]; exact hjb) (by rw [he_A]; exact he_next_lt)
                    simpa [he_A, hri_eq, hrk_j_q] using hact2
              _ = w_weight m (rk j) * ∑ e ∈ E, vn j e := (Finset.mul_sum _ _ _).symm
              _ ≤ w_weight m (rk j) * (st (emax.1 + 1) emax.2).loads j := by
                  apply mul_le_mul_of_nonneg_left _ (w_weight_pos (hrk_le j)).le
                  exact hloads_item_sum j hLj_pos (emax.1 + 1) emax.2 E fun e he =>
                    ⟨Nat.lt_succ_of_le (Finset.le_max' E e he), (Finset.mem_filter.mp he).2⟩
              _ ≤ w_weight m (rk j) * T := by
                  have hle_T : (st (emax.1 + 1) emax.2).loads j ≤ T := by
                    by_cases heq_em : emax ∈ crossT j
                    · exfalso
                      refine (Finset.mem_sdiff.mp (Finset.mem_filter.mp (E.max'_mem hE_ne)).1).2
                        (Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩)
                      simp only [hlt_rk, ↓reduceIte]
                      exact heq_em
                    · simp only [crossT, Finset.mem_filter, Finset.mem_univ, true_and, hemax_A, true_and,
                        hemax_T, not_le] at heq_em
                      exact heq_em.le
                  exact mul_le_mul_of_nonneg_left hle_T (w_weight_pos (hrk_le j)).le
          calc ∑ e ∈ E, vn i e ≤ (w_weight m (rk j) * T) / w_weight m (rk i) := (le_div_iff₀' hwi_pos).mpr hmul
            _ = (w_weight m (rk j) / w_weight m (rk i)) * T := by ring
        have hlater : ∀ j ∈ Finset.univ.erase i, rk i < rk j →
            ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e ≤
              ((w_weight m (rk j) + a_univ) / w_weight m (rk i) + 1) * T := by
          intro j hj hlt_rk
          set E := (Finset.univ \ S).filter (fun e => A e = j)
          by_cases hE_e : E = ∅
          · rw [hE_e, Finset.sum_empty]
            have h1 : 0 ≤ w_weight m (rk j) + a_univ := by
              linarith [(w_weight_pos (hrk_le j)).le, show (0 : ℝ) < a_univ by unfold a_univ; norm_num]
            positivity
          have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_e
          obtain ⟨e₀, he₀⟩ := id hE_ne
          have hLj_pos : 0 < L j := by rw [← (Finset.mem_filter.mp he₀).2]; exact (hstep e₀).1
          let pre := E.filter fun e => (st (e.1 + 1) e.2).loads j < b
          let act := E.filter fun e => b ≤ (st e.1 (Nat.le_of_lt e.2)).loads j
          have hE_sub : E ⊆ pre ∪ act := by
            intro e he
            have he_mem := Finset.mem_filter.mp he
            have heS : e ∉ crossB j := fun hcb =>
              (Finset.mem_sdiff.mp he_mem.1).2 (Finset.mem_biUnion.mpr ⟨j, hj, by simp [not_lt.mpr hlt_rk.le, hcb]⟩)
            simp only [crossB, Finset.mem_filter, Finset.mem_univ, true_and, he_mem.2, true_and,
              not_and, not_le] at heS
            rw [Finset.mem_union]
            by_cases hlt : (st e.1 (Nat.le_of_lt e.2)).loads j < b
            · exact Or.inl (Finset.mem_filter.mpr ⟨he, heS hlt⟩)
            · push Not at hlt; exact Or.inr (Finset.mem_filter.mpr ⟨he, hlt⟩)
          have hpre_le : ∑ e ∈ pre, vn i e ≤ (a_univ / w_weight m (rk i)) * T := by
            by_cases hpre_e : pre = ∅
            · rw [hpre_e, Finset.sum_empty]
              exact mul_nonneg (div_nonneg (by unfold a_univ; norm_num) hwi_pos.le) (by positivity)
            have hpre_ne : pre.Nonempty := Finset.nonempty_iff_ne_empty.mpr hpre_e
            set emax := pre.max' hpre_ne
            have hemax_mem := Finset.mem_filter.mp (pre.max'_mem hpre_ne)
            have hmul : w_weight m (rk i) * ∑ e ∈ pre, vn i e ≤ q * b := by
              rw [Finset.mul_sum]
              calc ∑ e ∈ pre, w_weight m (rk i) * vn i e
                  ≤ ∑ e ∈ pre, q * vn j e := by
                    apply Finset.sum_le_sum; intro e he
                    have hm := Finset.mem_filter.mp he
                    have he_A : A e = j := (Finset.mem_filter.mp hm.1).2
                    have he_lt_b : (st e.1 (Nat.le_of_lt e.2)).loads j < b :=
                      lt_of_le_of_lt (hloads_mono j e.1 (e.1 + 1) _ e.2 (Nat.le_succ _)) hm.2
                    by_cases hib_e : (st e.1 (Nat.le_of_lt e.2)).loads i < b
                    · have hle := ((hstep e).2.2.1 hib_e).1 (by rw [he_A]; exact he_lt_b)
                      rw [he_A] at hle
                      have hvn_j_nn := hvn_nn j e hLj_pos
                      calc w_weight m (rk i) * vn i e ≤ 1 * vn i e :=
                            mul_le_mul_of_nonneg_right hwi_le1 (hvn_i_nn e)
                        _ = vn i e := one_mul _
                        _ ≤ vn j e := hle
                        _ ≤ q * vn j e := le_mul_of_one_le_left hvn_j_nn hq1
                    · push Not at hib_e
                      have hle := ((hstep e).2.2.2 hib_e).1 (by rw [he_A]; exact he_lt_b) (by rw [he_A]; exact hm.2)
                      simpa [he_A, hri_eq] using hle
                _ = q * ∑ e ∈ pre, vn j e := (Finset.mul_sum _ _ _).symm
                _ ≤ q * (st (emax.1 + 1) emax.2).loads j := by
                    apply mul_le_mul_of_nonneg_left _ (by linarith)
                    exact hloads_item_sum j hLj_pos (emax.1 + 1) emax.2 pre fun e he =>
                      ⟨Nat.lt_succ_of_le (Finset.le_max' pre e he),
                        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
                _ ≤ q * b := mul_le_mul_of_nonneg_left hemax_mem.2.le (by linarith)
            have hqb_eq : q * b = a_univ * T := by dsimp only [b, T]; ring
            calc ∑ e ∈ pre, vn i e ≤ (q * b) / w_weight m (rk i) := (le_div_iff₀' hwi_pos).mpr hmul
              _ = (a_univ / w_weight m (rk i)) * T := by rw [hqb_eq]; ring
          have hact_le : ∑ e ∈ act, vn i e ≤ (w_weight m (rk j) / w_weight m (rk i) + 1) * T := by
            by_cases hact_e : act = ∅
            · rw [hact_e, Finset.sum_empty]
              exact mul_nonneg (by linarith [(div_nonneg (w_weight_pos (hrk_le j)).le hwi_pos.le)]) (by positivity)
            have hact_ne : act.Nonempty := Finset.nonempty_iff_ne_empty.mpr hact_e
            set emax := act.max' hact_ne
            have hemax_mem := act.max'_mem hact_ne
            have hemax_A : A emax = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hemax_mem).1).2
            have hemax_b : b ≤ (st emax.1 (Nat.le_of_lt emax.2)).loads j := (Finset.mem_filter.mp hemax_mem).2
            have hemax_T : (st emax.1 (Nat.le_of_lt emax.2)).loads j < T := by
              rw [← hemax_A]; exact (hstep emax).2.1
            have hj_q : j ∈ stf.queue := by
              have hb_f := le_trans hemax_b (hloads_mono j emax.1 m_items _ (le_refl _) (Nat.le_of_lt emax.2))
              exact (hmem_f j).mpr ⟨hLj_pos, hb_f⟩
            have hrk_j_q : rk j = stf.queue.idxOf j := hrk_q j hj_q
            have hi_lt_q : stf.queue.idxOf i < stf.queue.idxOf j := by rw [← hri_eq, ← hrk_j_q]; exact hlt_rk
            have hi_act_e : ∀ e ∈ act, b ≤ (st e.1 (Nat.le_of_lt e.2)).loads i := by
              intro e he
              have heb : b ≤ (st e.1 (Nat.le_of_lt e.2)).loads j := (Finset.mem_filter.mp he).2
              have hj_qe : j ∈ (st e.1 (Nat.le_of_lt e.2)).queue :=
                ((queueInterval_inv hn hQ v hv L hL e.1 (Nat.le_of_lt e.2)).2.2.2.1 j).mpr ⟨hLj_pos, heb⟩
              have hpref_e := queueInterval_prefix hn Q v L e.1 m_items (Nat.le_of_lt e.2) (le_refl _) (Nat.le_of_lt e.2)
              have hj_idx_e : stf.queue.idxOf j = (st e.1 (Nat.le_of_lt e.2)).queue.idxOf j :=
                list_prefix_idxOf hpref_e hj_qe
              have hi_qe : i ∈ (st e.1 (Nat.le_of_lt e.2)).queue := by
                by_contra hni
                have hpref_len : (st e.1 (Nat.le_of_lt e.2)).queue.length ≤ stf.queue.idxOf i := by
                  rcases hpref_e with ⟨tail, htail⟩
                  by_contra hlt_len
                  push Not at hlt_len
                  have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi_q)
                  have hpre_get : stf.queue[stf.queue.idxOf i]'(List.idxOf_lt_length_of_mem hi_q) =
                      (st e.1 (Nat.le_of_lt e.2)).queue[stf.queue.idxOf i]'hlt_len := by
                    have hpre_eq : ∀ {l₁ l₂ : List (Fin n)} (ht : l₁ ++ tail = l₂) {k} (hk : k < l₁.length),
                        l₂[k]'(lt_of_lt_of_le hk (List.IsPrefix.length_le ⟨tail, ht⟩)) = l₁[k]'hk := by
                      intro l₁ l₂ ht k hk; subst ht; exact List.getElem_append_left hk
                    exact hpre_eq htail hlt_len
                  rw [hg] at hpre_get
                  exact hni (hpre_get.symm ▸ List.getElem_mem hlt_len)
                have := List.idxOf_lt_length_of_mem hj_qe
                omega
              exact (((queueInterval_inv hn hQ v hv L hL e.1 (Nat.le_of_lt e.2)).2.2.2.1 i).mp hi_qe).2
            have hemax_val : vn i emax ≤ T := by
              have hle := ((hstep emax).2.2.2 (hi_act_e emax hemax_mem)).2.2
                (by rw [hemax_A]; exact hemax_b) (by rw [hemax_A]; exact hi_lt_q)
              exact hle.le
            have hrest_le : ∑ e ∈ act.erase emax, vn i e ≤ (w_weight m (rk j) / w_weight m (rk i)) * T := by
              have hmul : w_weight m (rk i) * ∑ e ∈ act.erase emax, vn i e ≤ w_weight m (rk j) * T := by
                rw [Finset.mul_sum]
                calc ∑ e ∈ act.erase emax, w_weight m (rk i) * vn i e
                    ≤ ∑ e ∈ act.erase emax, w_weight m (rk j) * vn j e := by
                      apply Finset.sum_le_sum; intro e he
                      have he_ne : e ≠ emax := (Finset.mem_erase.mp he).1
                      have he_act := Finset.mem_filter.mp (Finset.mem_erase.mp he).2
                      have he_A : A e = j := (Finset.mem_filter.mp he_act.1).2
                      have he_lt_max : e.1 < emax.1 :=
                        lt_of_le_of_ne (Finset.le_max' act e (Finset.mem_erase.mp he).2)
                          (Fin.val_ne_of_ne he_ne)
                      have hnext_lt : (st (e.1 + 1) e.2).loads j < T :=
                        lt_of_le_of_lt (hloads_mono j (e.1 + 1) emax.1 _ (Nat.le_of_lt emax.2) he_lt_max) hemax_T
                      have h := ((hstep e).2.2.2 (hi_act_e e (Finset.mem_erase.mp he).2)).2.1
                        (by rw [he_A]; exact he_act.2) (by rw [he_A]; exact hnext_lt)
                      simpa [he_A, hri_eq, hrk_j_q] using h
                  _ = w_weight m (rk j) * ∑ e ∈ act.erase emax, vn j e := (Finset.mul_sum _ _ _).symm
                  _ ≤ w_weight m (rk j) * (st emax.1 (Nat.le_of_lt emax.2)).loads j := by
                      apply mul_le_mul_of_nonneg_left _ (w_weight_pos (hrk_le j)).le
                      exact hloads_item_sum j hLj_pos emax.1 (Nat.le_of_lt emax.2) (act.erase emax) fun e he =>
                        ⟨lt_of_le_of_ne (Finset.le_max' act e (Finset.mem_erase.mp he).2)
                          (Fin.val_ne_of_ne (Finset.mem_erase.mp he).1),
                          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1).2⟩
                  _ ≤ w_weight m (rk j) * T :=
                      mul_le_mul_of_nonneg_left hemax_T.le (w_weight_pos (hrk_le j)).le
              calc ∑ e ∈ act.erase emax, vn i e ≤ (w_weight m (rk j) * T) / w_weight m (rk i) :=
                    (le_div_iff₀' hwi_pos).mpr hmul
                _ = (w_weight m (rk j) / w_weight m (rk i)) * T := by ring
            rw [← Finset.add_sum_erase act (fun e => vn i e) hemax_mem]
            linarith
          calc ∑ e ∈ E, vn i e
              ≤ ∑ e ∈ pre ∪ act, vn i e :=
                Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun e _ _ => hvn_i_nn e
            _ ≤ ∑ e ∈ pre, vn i e + ∑ e ∈ act, vn i e := by
                rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
                exact add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                  (fun e _ _ => hvn_i_nn e))
            _ ≤ ((w_weight m (rk j) + a_univ) / w_weight m (rk i) + 1) * T := by
                have hring : (a_univ / w_weight m (rk i)) * T +
                    (w_weight m (rk j) / w_weight m (rk i) + 1) * T =
                    ((w_weight m (rk j) + a_univ) / w_weight m (rk i) + 1) * T := by ring
                linarith
        have hlater_card : (Finset.univ.filter (fun j : Fin n => rk i < rk j)).card = m - rk i := by
          have himg : (Finset.univ.filter (fun j : Fin n => rk i < rk j)).image rk =
              Finset.Ioc (rk i) m := by
            ext k
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨hj, hrk_le j⟩
            · rintro ⟨hk1, hk2⟩
              have hlt_n : k < fullQ.length := by rw [hfull_len]; omega
              refine ⟨fullQ[k]'hlt_n, ?_, ?_⟩
              · change rk i < fullQ.idxOf (fullQ[k]'hlt_n)
                have hidx : fullQ.idxOf (fullQ[k]'hlt_n) = k :=
                  (hfull_nodup.getElem_inj_iff).mp
                    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem hlt_n)))
                rw [hidx]; exact hk1
              · change fullQ.idxOf (fullQ[k]'hlt_n) = k
                exact (hfull_nodup.getElem_inj_iff).mp
                  (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem hlt_n)))
          rw [← Finset.card_image_of_injective _ hrk_inj, himg, Nat.card_Ioc]
        have hsum_peers : ∑ j ∈ Finset.univ.erase i,
            ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e ≤
            (a_univ * (m : ℝ) * K_univ) * T := by
          have h1 : ∑ j ∈ Finset.univ.erase i,
              ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e ≤
              ∑ j ∈ Finset.univ.erase i,
                ((w_weight m (rk j) / w_weight m (rk i) +
                  if rk i < rk j then a_univ / w_weight m (rk i) + 1 else 0) * T) := by
            apply Finset.sum_le_sum; intro j hj
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            rcases lt_or_gt_of_ne (fun h => hne (hrk_inj h)) with hlt | hlt
            · have hnlt : ¬ (rk i < rk j) := by omega
              simp only [hnlt, ↓reduceIte, add_zero]
              exact hearlier j hj hlt
            · simp only [hlt, ↓reduceIte]
              refine le_trans (hlater j hj hlt) (le_of_eq ?_)
              ring
          have h2 : ∑ j ∈ Finset.univ.erase i,
              ((w_weight m (rk j) / w_weight m (rk i) +
                if rk i < rk j then a_univ / w_weight m (rk i) + 1 else 0) * T) =
              ((∑ j ∈ Finset.univ.erase i, w_weight m (rk j) + ((m - rk i : ℕ) : ℝ) * a_univ) /
                w_weight m (rk i) + ((m - rk i : ℕ) : ℝ)) * T := by
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.sum_div]
            have hfilt_eq : (Finset.univ.erase i).filter (fun j : Fin n => rk i < rk j) =
                Finset.univ.filter (fun j : Fin n => rk i < rk j) := by
              apply Finset.Subset.antisymm
              · exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
              · intro j hj
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨Finset.mem_erase.mpr ⟨fun hji => lt_irrefl (rk i) (hji ▸ hj.2), Finset.mem_univ j⟩, hj.2⟩
            have hcond : ∑ j ∈ Finset.univ.erase i,
                (if rk i < rk j then a_univ / w_weight m (rk i) + 1 else 0) =
                ((m - rk i : ℕ) : ℝ) * (a_univ / w_weight m (rk i) + 1) := by
              rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, hlater_card, nsmul_eq_mul]
            rw [hcond]
            ring
          have hbr := mul_le_mul_of_nonneg_right (bracket_le_amK hn rk hrk_inj hrk_le i) (by positivity : 0 ≤ T)
          linarith
        have htot : goodsMMS v i / L i ≤ stf.loads i + (a_univ * (m : ℝ) * K_univ) * T := by
          calc goodsMMS v i / L i ≤ ∑ e ∈ Finset.univ \ S, vn i e := hdel S hS_card
            _ ≤ stf.loads i + ∑ j ∈ Finset.univ.erase i,
                  ∑ e ∈ (Finset.univ \ S).filter (fun e => A e = j), vn i e := hsum_partition S
            _ ≤ stf.loads i + (a_univ * (m : ℝ) * K_univ) * T := by linarith [hsum_peers]
        have hge_r : r * (goodsMMS v i / L i) ≤ stf.loads i := by
          have hmul : r * (goodsMMS v i / L i) ≤ r * stf.loads i + r * ((a_univ * (m : ℝ) * K_univ) * T) := by
            have := mul_le_mul_of_nonneg_left htot hr_pos.le
            rwa [mul_add] at this
          have h1mr : r * ((a_univ * (m : ℝ) * K_univ) * T) = (1 - r) * b := by
            dsimp only [b, T, r, q] at *
            linarith [hrb_id]
          have h1mr_le : (1 - r) * b ≤ (1 - r) * stf.loads i :=
            mul_le_mul_of_nonneg_left hi_b (by linarith)
          linarith
        rw [hstf_i_eq, ← mul_div_assoc] at hge_r
        exact (div_le_div_iff_of_pos_right hLi_pos).mp hge_r

end QueueInterval

/-! ## Section 6: Sharp Chore Removal Threshold (`b_σ(j) = (n + (j - 1 - d)σ) / j`) -/

section ChoreRemoval

noncomputable def b_sigma (n j : ℕ) (σ : ℝ) : ℝ :=
  (n + ((j - 1 - min (n - j) (j - 1) : ℕ) : ℝ) * σ) / j

theorem b_sigma_one {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    b_sigma n j 1 = max ((n : ℝ) / j) (2 - 1 / (j : ℝ)) := by
  unfold b_sigma
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  by_cases hcase : n - j ≤ j - 1
  · have hmin : min (n - j) (j - 1) = n - j := min_eq_left hcase
    have hsub : j - 1 - min (n - j) (j - 1) = 2 * j - n - 1 := by omega
    rw [hsub, mul_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have hle : (n : ℝ) / j ≤ 2 - 1 / (j : ℝ) := by
      rw [div_le_iff₀ hj_pos]
      have h1 : (n : ℝ) + 1 ≤ 2 * j := by exact_mod_cast (by omega : n + 1 ≤ 2 * j)
      field_simp [hj_pos.ne']; linarith
    rw [max_eq_right hle]
    field_simp [hj_pos.ne']
    ring
  · have hmin : min (n - j) (j - 1) = j - 1 := min_eq_right (by omega)
    have hsub : j - 1 - min (n - j) (j - 1) = 0 := by omega
    rw [hsub]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hge : 2 - 1 / (j : ℝ) ≤ (n : ℝ) / j := by
      have h1 : (2 : ℝ) * j ≤ n + 1 := by exact_mod_cast (by omega : 2 * j ≤ n + 1)
      rw [le_div_iff₀ hj_pos]
      field_simp [hj_pos.ne']
      linarith
    exact (max_eq_left hge).symm

theorem b_sigma_nonneg {n j : ℕ} (hj1 : 1 ≤ j) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ b_sigma n j σ := by
  unfold b_sigma
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  positivity

theorem b_sigma_ge_one {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ b_sigma n j σ := by
  unfold b_sigma
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  rw [one_le_div hj_pos]
  have hjnR : (j : ℝ) ≤ n := by exact_mod_cast hjn
  nlinarith [Nat.cast_nonneg (α := ℝ) (j - 1 - min (n - j) (j - 1))]

structure ChoreState (n j : ℕ) where
  loads : Fin j → ℝ
  active : Finset (Fin j)
  outsiders : ℕ

noncomputable def cheapestActive {j : ℕ} (s : Finset (Fin j)) (hs : s.Nonempty)
    (col : Fin j → ℝ) : Fin j := by
  classical
  let argmins := s.filter fun h => ∀ g ∈ s, col h ≤ col g
  have hne : argmins.Nonempty := by
    obtain ⟨m, hm1, hm2⟩ := Finset.exists_min_image s col hs
    exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩
  exact argmins.min' hne

theorem cheapestActive_mem {j : ℕ} (s : Finset (Fin j)) (hs : s.Nonempty) (col : Fin j → ℝ) :
    cheapestActive s hs col ∈ s := by
  classical
  exact Finset.filter_subset _ _ (Finset.min'_mem _ _)

theorem cheapestActive_le {j : ℕ} (s : Finset (Fin j)) (hs : s.Nonempty) (col : Fin j → ℝ) :
    ∀ g ∈ s, col (cheapestActive s hs col) ≤ col g := by
  classical
  have hne : (s.filter fun h => ∀ g ∈ s, col h ≤ col g).Nonempty := by
    obtain ⟨m, hm1, hm2⟩ := Finset.exists_min_image s col hs
    exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem (s.filter fun h => ∀ g ∈ s, col h ≤ col g) hne)).2

theorem cheapestActive_min' {j : ℕ} (s : Finset (Fin j)) (hs : s.Nonempty) (col : Fin j → ℝ)
    {h₀ : Fin j} (hh₀ : h₀ ∈ s) (hmin : ∀ g ∈ s, col h₀ ≤ col g)
    (hidx : ∀ g ∈ s, (∀ g' ∈ s, col g ≤ col g') → h₀ ≤ g) :
    cheapestActive s hs col = h₀ := by
  classical
  apply le_antisymm
  · exact Finset.min'_le _ h₀ (Finset.mem_filter.mpr ⟨hh₀, hmin⟩)
  · have hmem := Finset.min'_mem (s.filter fun h => ∀ g ∈ s, col h ≤ col g)
      (by obtain ⟨m, hm1, hm2⟩ := Finset.exists_min_image s col hs; exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩)
    rw [Finset.mem_filter] at hmem
    exact hidx _ hmem.1 hmem.2

/-- Single step of Chen–Zhu Algorithm 3 at uniform cap `b` with `j ≤ n` selected agents.
When an unused outsider remains, selects the cheapest active agent (`cheapestActive`) and
either assigns to her (if `load + col ≤ b`) or diverts to an outsider and retires her.
Once all outsiders are used, permanently removes every active agent who would exceed `b`,
and assigns to the cheapest survivor (returning `none` if no survivor remains). -/
noncomputable def choreRemovalStep (n j : ℕ) (hj : j ≤ n) (b : ℝ)
    (st : Option (ChoreState n j)) (col : Fin j → ℝ) :
    Option (ChoreState n j) × Option (Fin n) := by
  classical
  exact match st with
  | none => (none, none)
  | some s =>
    if hact : s.active.Nonempty then
      if houts : 0 < s.outsiders then
        let i := cheapestActive s.active hact col
        if s.loads i + col i ≤ b then
          (some ⟨Function.update s.loads i (s.loads i + col i), s.active, s.outsiders⟩,
           some (i.castLE hj))
        else
          if (s.active.erase i).Nonempty then
            if hlt : n - s.outsiders < n then
              (some ⟨s.loads, s.active.erase i, s.outsiders - 1⟩, some ⟨n - s.outsiders, hlt⟩)
            else (none, none)
          else (none, none)
      else
        let active' := s.active.filter fun h => s.loads h + col h ≤ b
        if hact' : active'.Nonempty then
          let i' := cheapestActive active' hact' col
          (some ⟨Function.update s.loads i' (s.loads i' + col i'), active', 0⟩,
           some (i'.castLE hj))
        else
          (none, none)
    else
      (none, none)

noncomputable def choreStateAt (n j m : ℕ) (hj : j ≤ n) (b : ℝ)
    (c_norm : Fin j → Fin m → ℝ) : (k : ℕ) → k ≤ m → Option (ChoreState n j)
  | 0, _ => some ⟨0, Finset.univ, n - j⟩
  | t + 1, ht =>
    (choreRemovalStep n j hj b (choreStateAt n j m hj b c_norm t (Nat.le_of_lt ht))
      (fun i => c_norm i ⟨t, ht⟩)).1

noncomputable def choreChoiceAt (n j m : ℕ) (hj : j ≤ n) (b : ℝ)
    (c_norm : Fin j → Fin m → ℝ) (t : Fin m) : Option (Fin n) :=
  (choreRemovalStep n j hj b (choreStateAt n j m hj b c_norm t.1 (Nat.le_of_lt t.2))
    (fun i => c_norm i t)).2

noncomputable def runChoreRemoval (n j m : ℕ) (hj : j ≤ n) (b : ℝ)
    (c_norm : Fin j → Fin m → ℝ) (hn : 0 < n) : Option (Allocation n m) :=
  if (choreStateAt n j m hj b c_norm m (le_refl m)).isSome then
    some fun t => (choreChoiceAt n j m hj b c_norm t).getD ⟨0, hn⟩
  else
    none


theorem choreStateAt_inv {n j m : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (b σ : ℝ)
    (hb0 : 0 ≤ b) (c_norm : Fin j → Fin m → ℝ)
    (_hc_nn : ∀ i e, 0 ≤ c_norm i e) (hc_sig : ∀ i e, c_norm i e ≤ σ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      match choreStateAt n j m hjn b c_norm k hk with
      | none => True
      | some st =>
        st.active.Nonempty ∧
        st.outsiders ≤ n - j ∧
        (∀ h : Fin j, st.loads h =
          ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.1 < k ∧
            choreChoiceAt n j m hjn b c_norm e = some (h.castLE hjn)), c_norm h e) ∧
        (∀ h : Fin j, st.loads h ≤ b) ∧
        (∀ o : Fin n, j ≤ o.1 →
          (o.1 < n - st.outsiders ↔
            ∃ e : Fin m, e.1 < k ∧ choreChoiceAt n j m hjn b c_norm e = some o) ∧
          (Finset.univ.filter (fun e : Fin m => e.1 < k ∧
            choreChoiceAt n j m hjn b c_norm e = some o)).card ≤ 1) ∧
        (0 < m → ∃ divSet : Finset (Fin j), ∃ divItem : Fin j → Fin m,
          divSet.card = (n - j) - st.outsiders ∧
          Disjoint divSet st.active ∧
          (∀ h ∈ divSet, (divItem h).1 < k ∧
            (∃ o : Fin n, j ≤ o.1 ∧ choreChoiceAt n j m hjn b c_norm (divItem h) = some o) ∧
            b < st.loads h + c_norm h (divItem h) ∧
            (∀ i ∈ st.active, c_norm h (divItem h) ≤ c_norm i (divItem h))) ∧
          (∀ h₁ ∈ divSet, ∀ h₂ ∈ divSet, divItem h₁ = divItem h₂ → h₁ = h₂) ∧
          (∀ h : Fin j, ∀ e : Fin m, e.1 < k →
            choreChoiceAt n j m hjn b c_norm e = some (h.castLE hjn) →
            ∀ i ∈ st.active, c_norm h e ≤ c_norm i e) ∧
          (∀ h : Fin j, h ∉ st.active → h ∉ divSet → b - σ < st.loads h) ∧
          (0 < st.outsiders → ∀ h : Fin j, h ∉ st.active → h ∈ divSet)) := by
  classical
  intro k hk
  induction k with
  | zero =>
    dsimp only [choreStateAt]
    refine ⟨⟨⟨0, hj1⟩, Finset.mem_univ _⟩, le_refl _, ?_, ?_, ?_, ?_⟩
    · intro h; simp
    · intro h; simpa using hb0
    · intro o ho; simp; omega
    · intro hm
      refine ⟨∅, fun _ => ⟨0, hm⟩, by simp, Finset.disjoint_empty_left _,
        fun h hh => False.elim (Finset.notMem_empty _ hh),
        fun h1 hh1 => False.elim (Finset.notMem_empty _ hh1), fun h e he => by omega,
        fun h hna => False.elim (hna (Finset.mem_univ _)),
        fun _ h hna => False.elim (hna (Finset.mem_univ _))⟩
  | succ t ih =>
    have ht_lt : t < m := hk
    have hm_pos : 0 < m := Nat.zero_lt_of_lt ht_lt
    have ih_t := ih (Nat.le_of_lt ht_lt)
    dsimp only [choreStateAt]
    cases hst_t : choreStateAt n j m hjn b c_norm t (Nat.le_of_lt ht_lt) with
    | none => simp only [choreRemovalStep]
    | some st =>
      rw [hst_t] at ih_t
      rcases ih_t with ⟨hact, houts_le, hloads, hle_b, ho_spec, hdiv_ih⟩
      rcases hdiv_ih hm_pos with ⟨divSet, divItem,
        hdiv_card, hdiv_disj, hdiv_prop, hdiv_inj, hassign_le, hrem_gt, houts_div⟩
      set tFin : Fin m := ⟨t, ht_lt⟩
      have hchoice_eq : choreChoiceAt n j m hjn b c_norm tFin =
          (choreRemovalStep n j hjn b (some st) (fun i => c_norm i tFin)).2 := by
        unfold choreChoiceAt; rw [hst_t]
      dsimp only [choreRemovalStep]
      simp only [hact, ↓reduceDIte]
      have hfilt_eq : ∀ (x : Fin n),
          Finset.univ.filter (fun e : Fin m => e.1 < t + 1 ∧
            choreChoiceAt n j m hjn b c_norm e = some x) =
          (Finset.univ.filter (fun e : Fin m => e.1 < t ∧
            choreChoiceAt n j m hjn b c_norm e = some x)) ∪
          (if choreChoiceAt n j m hjn b c_norm tFin = some x then {tFin} else ∅) := by
        intro x; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        split_ifs with heq
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hAe⟩; by_cases het : e.1 < t
            · exact Or.inl ⟨het, hAe⟩
            · exact Or.inr (Fin.ext (by dsimp only [tFin]; omega))
          · rintro (⟨hlt, hAe⟩ | rfl)
            · exact ⟨by omega, hAe⟩
            · exact ⟨Nat.lt_succ_self t, heq⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hlt, hAe⟩; refine ⟨?_, hAe⟩; by_contra hge
            have he_eq : e = tFin := Fin.ext (by dsimp only [tFin]; omega)
            subst he_eq; exact heq hAe
          · rintro ⟨hlt, hAe⟩; exact ⟨by omega, hAe⟩
      have hdisj_t : ∀ (x : Fin n), Disjoint
          (Finset.univ.filter (fun e : Fin m => e.1 < t ∧
            choreChoiceAt n j m hjn b c_norm e = some x))
          (if choreChoiceAt n j m hjn b c_norm tFin = some x then {tFin} else ∅) := by
        intro x; split_ifs with heq
        · simp [tFin]
        · exact Finset.disjoint_empty_right _
      by_cases houts : 0 < st.outsiders
      · simp only [houts, ↓reduceDIte]
        set i := cheapestActive st.active hact (fun h => c_norm h tFin)
        have hi_mem : i ∈ st.active := cheapestActive_mem st.active hact _
        have hi_min : ∀ g ∈ st.active, c_norm i tFin ≤ c_norm g tFin := cheapestActive_le st.active hact _
        by_cases hfit : st.loads i + c_norm i tFin ≤ b
        · simp only [hfit, ↓reduceIte]
          have hch : choreChoiceAt n j m hjn b c_norm tFin = some (i.castLE hjn) := by
            have hfit_raw : st.loads (cheapestActive st.active hact (fun h => c_norm h tFin)) +
                c_norm (cheapestActive st.active hact (fun h => c_norm h tFin)) tFin ≤ b := hfit
            rw [hchoice_eq]; unfold choreRemovalStep
            simp only [hact, ↓reduceDIte, houts, hfit_raw, ↓reduceIte]
            rfl
          refine ⟨hact, houts_le, ?_, ?_, ?_, fun _ => ⟨divSet, divItem, hdiv_card, hdiv_disj, ?_, hdiv_inj, ?_, ?_, houts_div⟩⟩
          · intro h
            rw [hfilt_eq, Finset.sum_union (hdisj_t _), ← hloads h]
            by_cases hhi : h = i
            · subst hhi; simp [Function.update, hch]
            · have hne : some (i.castLE hjn) ≠ some (h.castLE hjn) := fun heq => hhi (by simpa using heq.symm)
              simp [Function.update, hhi, hch, hne]
          · intro h
            by_cases hhi : h = i
            · subst hhi; simpa [Function.update] using hfit
            · simpa [Function.update, hhi] using hle_b h
          · intro o ho
            have hne : some (i.castLE hjn) ≠ some o := fun heq => by
              have h1 : (i.castLE hjn).1 = o.1 := congrArg Fin.val (Option.some.inj heq)
              dsimp at h1; omega
            rcases ho_spec o ho with ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rw [h1]; constructor
              · rintro ⟨e, he1, he2⟩; exact ⟨e, by omega, he2⟩
              · rintro ⟨e, he1, he2⟩
                by_cases het : e.1 < t
                · exact ⟨e, het, he2⟩
                · have : e = tFin := Fin.ext (by dsimp only [tFin]; omega); subst this; rw [hch] at he2; exact absurd he2 hne
            · rw [hfilt_eq]
              split_ifs with hif
              · rw [hch] at hif; exact absurd hif hne
              · rw [Finset.union_empty]; exact h2
          · intro h hh
            rcases hdiv_prop h hh with ⟨htd, hod, hbd, hmin_d⟩
            have hne : h ≠ i := fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi_mem
            refine ⟨by omega, hod, ?_, hmin_d⟩
            simpa [Function.update, hne] using hbd
          · intro h e he hAe i' hi'
            by_cases het : e.1 < t
            · exact hassign_le h e het hAe i' hi'
            · have he_eq : e = tFin := Fin.ext (by dsimp only [tFin]; omega)
              subst he_eq; rw [hch] at hAe
              have hhi : h = i := by simpa using hAe.symm
              subst hhi; exact hi_min i' hi'
          · intro h hna hnd
            have hne : h ≠ i := fun heq => by subst heq; exact hna hi_mem
            simpa [Function.update, hne] using hrem_gt h hna hnd
        · simp only [hfit, ↓reduceIte]
          by_cases hrem : (st.active.erase i).Nonempty
          · simp only [hrem, ↓reduceIte]
            have hlt : n - st.outsiders < n := by omega
            have ho_ge_raw : j ≤ n - st.outsiders :=
              Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact le_trans (Nat.add_le_add_right houts_le j) (Nat.sub_add_cancel hjn).le)
            have h_outs_le_n : st.outsiders ≤ n := le_trans houts_le (Nat.sub_le n j)
            have h_outs_lt_raw : n - st.outsiders < n - (st.outsiders - 1) :=
              Nat.sub_lt_sub_left (lt_of_lt_of_le (Nat.sub_lt houts Nat.zero_lt_one) h_outs_le_n)
                (Nat.sub_lt houts Nat.zero_lt_one)
            have h_ns_le : n - st.outsiders ≤ n - (st.outsiders - 1) :=
              Nat.sub_le_sub_left (Nat.sub_le st.outsiders 1) n
            simp only [hlt, ↓reduceDIte]
            set o_div : Fin n := ⟨n - st.outsiders, hlt⟩
            have ho_ge : j ≤ o_div.1 := ho_ge_raw
            have hch : choreChoiceAt n j m hjn b c_norm tFin = some o_div := by
              have hfit_raw : ¬ st.loads (cheapestActive st.active hact (fun h => c_norm h tFin)) +
                  c_norm (cheapestActive st.active hact (fun h => c_norm h tFin)) tFin ≤ b := hfit
              have hrem_raw : (st.active.erase (cheapestActive st.active hact (fun h => c_norm h tFin))).Nonempty := hrem
              rw [hchoice_eq]; unfold choreRemovalStep
              simp only [hact, ↓reduceDIte, houts, hfit_raw, ↓reduceIte, hrem_raw, hlt, ↓reduceDIte]
              rfl
            have ho_not_prev : ∀ e : Fin m, e.1 < t → choreChoiceAt n j m hjn b c_norm e ≠ some o_div := by
              intro e he hAe
              have := (ho_spec o_div ho_ge).1.mpr ⟨e, he, hAe⟩
              dsimp [o_div] at this; omega
            refine ⟨hrem, show st.outsiders - 1 ≤ n - j by omega, ?_, hle_b, ?_, fun _ => ⟨insert i divSet, Function.update divItem i tFin,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
            · intro h
              have hne : some o_div ≠ some (h.castLE hjn) := fun heq => by
                have h1 : o_div.1 = (h.castLE hjn).1 := congrArg Fin.val (Option.some.inj heq)
                exact absurd (h1 ▸ ho_ge) (not_le_of_gt h.2)
              rw [hfilt_eq, Finset.sum_union (hdisj_t _)]
              split_ifs with hif
              · rw [hch] at hif; exact absurd hif hne
              · simp only [Finset.sum_empty, add_zero, ← hloads h]
            · intro o ho
              have hprev := ho_spec o ho
              by_cases hoo : o = o_div
              · subst hoo
                refine ⟨⟨fun _ => ⟨tFin, Nat.lt_succ_self _, hch⟩, fun _ => h_outs_lt_raw⟩, ?_⟩
                · rw [hfilt_eq]
                  simp only [hch, ↓reduceIte]
                  have hempty : Finset.univ.filter (fun e : Fin m => e.1 < t ∧
                      choreChoiceAt n j m hjn b c_norm e = some o_div) = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro e he; rw [Finset.mem_filter] at he; exact ho_not_prev e he.2.1 he.2.2
                  rw [hempty, Finset.empty_union, Finset.card_singleton]
              · have hne : some o_div ≠ some o := fun heq => hoo (Option.some.inj heq).symm
                refine ⟨?_, ?_⟩
                · constructor
                  · intro holt
                    have : o.1 < n - st.outsiders := by
                      have : o.1 ≠ n - st.outsiders := fun heq => hoo (Fin.ext heq)
                      omega
                    rcases hprev.1.mp this with ⟨e, he1, he2⟩
                    exact ⟨e, by omega, he2⟩
                  · rintro ⟨e, he1, he2⟩
                    by_cases het : e.1 < t
                    · exact lt_of_lt_of_le (hprev.1.mpr ⟨e, het, he2⟩) h_ns_le
                    · have : e = tFin := Fin.ext (by dsimp only [tFin]; omega); subst this; rw [hch] at he2; exact absurd he2 hne
                · rw [hfilt_eq]
                  split_ifs with hif
                  · rw [hch] at hif; exact absurd hif hne
                  · rw [Finset.union_empty]; exact hprev.2
            · have hi_notin : i ∉ divSet := Finset.disjoint_right.mp hdiv_disj hi_mem
              rw [Finset.card_insert_of_notMem hi_notin, hdiv_card]; omega
            · rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase _ _, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdiv_disj⟩
            · intro h hh
              rw [Finset.mem_insert] at hh
              rcases hh with rfl | hh_old
              · simp only [Function.update_self]
                refine ⟨Nat.lt_succ_self _, ⟨o_div, ho_ge, hch⟩, ?_, ?_⟩
                · exact lt_of_not_ge hfit
                · intro i' hi'; exact hi_min i' (Finset.erase_subset _ _ hi')
              · have hne : h ≠ i := fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh_old hi_mem
                rcases hdiv_prop h hh_old with ⟨htd, hod, hbd, hmin_d⟩
                simp only [Function.update_of_ne hne]
                refine ⟨by omega, hod, ?_, fun i' hi' => hmin_d i' (Finset.erase_subset _ _ hi')⟩
                exact hbd
            · intro h₁ hh₁ h₂ hh₂ heq
              rw [Finset.mem_insert] at hh₁ hh₂
              rcases hh₁ with h1eq | hh₁ <;> rcases hh₂ with h2eq | hh₂
              · rw [h1eq, h2eq]
              · subst h1eq; exfalso; simp only [Function.update_self] at heq
                have hne : h₂ ≠ i := fun h => by subst h; exact Finset.disjoint_left.mp hdiv_disj hh₂ hi_mem
                rw [Function.update_of_ne hne] at heq; have := (hdiv_prop h₂ hh₂).1; rw [← heq] at this; exact (lt_irrefl t) this
              · subst h2eq; exfalso; simp only [Function.update_self] at heq
                have hne : h₁ ≠ i := fun h => by subst h; exact Finset.disjoint_left.mp hdiv_disj hh₁ hi_mem
                rw [Function.update_of_ne hne] at heq; have := (hdiv_prop h₁ hh₁).1; rw [heq] at this; exact (lt_irrefl t) this
              · have hn1 : h₁ ≠ i := fun h => by subst h; exact Finset.disjoint_left.mp hdiv_disj hh₁ hi_mem
                have hn2 : h₂ ≠ i := fun h => by subst h; exact Finset.disjoint_left.mp hdiv_disj hh₂ hi_mem
                simp only [Function.update_of_ne hn1, Function.update_of_ne hn2] at heq
                exact hdiv_inj h₁ hh₁ h₂ hh₂ heq
            · intro h e he hAe i' hi'
              by_cases het : e.1 < t
              · exact hassign_le h e het hAe i' (Finset.erase_subset _ _ hi')
              · have he_eq : e = tFin := Fin.ext (by dsimp only [tFin]; omega)
                subst he_eq; rw [hch] at hAe
                exfalso
                have h1 : o_div.1 = (h.castLE hjn).1 := congrArg Fin.val (Option.some.inj hAe)
                exact absurd (h1 ▸ ho_ge) (not_le_of_gt h.2)
            · intro h hna hnd
              have hna' : h ∉ st.active := by
                intro ha
                by_cases hi_eq : h = i
                · subst hi_eq; exact hnd (Finset.mem_insert_self _ _)
                · exact hna (Finset.mem_erase.mpr ⟨hi_eq, ha⟩)
              exact hrem_gt h hna' (fun hd => hnd (Finset.mem_insert_of_mem hd))
            · intro _ h hna
              by_cases hi_eq : h = i
              · subst hi_eq; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (houts_div houts h (fun ha => hna (Finset.mem_erase.mpr ⟨hi_eq, ha⟩)))
          · simp only [hrem, ↓reduceIte]
      · simp only [houts, ↓reduceDIte]
        have houts0 : st.outsiders = 0 := by omega
        set active' := st.active.filter fun h => st.loads h + c_norm h tFin ≤ b
        by_cases hact' : active'.Nonempty
        · simp only [hact', ↓reduceDIte]
          set i' := cheapestActive active' hact' (fun h => c_norm h tFin)
          have hi'_mem : i' ∈ active' := cheapestActive_mem active' hact' _
          have hi'_act : i' ∈ st.active := Finset.filter_subset _ _ hi'_mem
          have hi'_fit : st.loads i' + c_norm i' tFin ≤ b := (Finset.mem_filter.mp hi'_mem).2
          have hi'_min : ∀ g ∈ active', c_norm i' tFin ≤ c_norm g tFin := cheapestActive_le active' hact' _
          have hch : choreChoiceAt n j m hjn b c_norm tFin = some (i'.castLE hjn) := by
            have hact'_raw : (st.active.filter fun h => st.loads h + c_norm h tFin ≤ b).Nonempty := hact'
            rw [hchoice_eq]; unfold choreRemovalStep
            simp only [hact, ↓reduceDIte, houts, hact'_raw]
            rfl
          refine ⟨trivial, Nat.zero_le _, ?_, ?_, ?_, fun _ => ⟨divSet, divItem, by simpa [houts0] using hdiv_card, ?_, ?_, hdiv_inj, ?_, ?_, fun h _ => by omega⟩⟩
          · intro h
            rw [hfilt_eq, Finset.sum_union (hdisj_t _), ← hloads h]
            by_cases hhi : h = i'
            · subst hhi; simp [Function.update, hch]
            · have hne : some (i'.castLE hjn) ≠ some (h.castLE hjn) := fun heq => hhi (by simpa using heq.symm)
              simp [Function.update, hhi, hch, hne]
          · intro h
            by_cases hhi : h = i'
            · subst hhi; simpa [Function.update] using hi'_fit
            · simpa [Function.update, hhi] using hle_b h
          · intro o ho
            have hne : some (i'.castLE hjn) ≠ some o := fun heq => by
              have h1 : (i'.castLE hjn).1 = o.1 := congrArg Fin.val (Option.some.inj heq)
              dsimp at h1; omega
            rcases ho_spec o ho with ⟨h1, h2⟩
            simp only [houts0] at h1
            refine ⟨?_, ?_⟩
            · rw [h1]; constructor
              · rintro ⟨e, he1, he2⟩; exact ⟨e, by omega, he2⟩
              · rintro ⟨e, he1, he2⟩
                by_cases het : e.1 < t
                · exact ⟨e, het, he2⟩
                · have : e = tFin := Fin.ext (by dsimp only [tFin]; omega); subst this; rw [hch] at he2; exact absurd he2 hne
            · rw [hfilt_eq]
              split_ifs with hif
              · rw [hch] at hif; exact absurd hif hne
              · rw [Finset.union_empty]; exact h2
          · exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdiv_disj
          · intro h hh
            rcases hdiv_prop h hh with ⟨htd, hod, hbd, hmin_d⟩
            have hne : h ≠ i' := fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi'_act
            refine ⟨by omega, hod, ?_, fun g hg => hmin_d g (Finset.filter_subset _ _ hg)⟩
            simpa [Function.update, hne] using hbd
          · intro h e he hAe g hg
            by_cases het : e.1 < t
            · exact hassign_le h e het hAe g (Finset.filter_subset _ _ hg)
            · have he_eq : e = tFin := Fin.ext (by dsimp only [tFin]; omega)
              subst he_eq; rw [hch] at hAe
              have hhi : h = i' := by simpa using hAe.symm
              subst hhi; exact hi'_min g hg
          · intro h hna hnd
            have hne : h ≠ i' := fun heq => by subst heq; exact hna hi'_mem
            rw [Function.update_of_ne hne]
            by_cases hwa : h ∈ st.active
            · have hgt : b < st.loads h + c_norm h tFin := by
                by_contra hle; apply hna; exact Finset.mem_filter.mpr ⟨hwa, le_of_not_gt hle⟩
              have := hc_sig h tFin; linarith
            · exact hrem_gt h hwa hnd
        · simp only [hact', ↓reduceDIte]

theorem choreChoiceAt_isSome {n j m : ℕ} (hj : j ≤ n) (b : ℝ) (c_norm : Fin j → Fin m → ℝ)
    {t : Fin m} (h : (choreStateAt n j m hj b c_norm (t.1 + 1) t.2).isSome) :
    (choreChoiceAt n j m hj b c_norm t).isSome := by
  dsimp only [choreStateAt] at h
  unfold choreChoiceAt
  cases hst : choreStateAt n j m hj b c_norm t.1 (Nat.le_of_lt t.2) with
  | none =>
    rw [hst] at h
    simp [choreRemovalStep] at h
  | some s =>
    rw [hst] at h
    dsimp only [choreRemovalStep] at h ⊢
    split_ifs at h ⊢ <;> simp_all

theorem choreStateAt_isSome_mono {n j m : ℕ} (hj : j ≤ n) (b : ℝ) (c_norm : Fin j → Fin m → ℝ)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m) (hle : k₁ ≤ k₂)
    (h : (choreStateAt n j m hj b c_norm k₂ hk₂).isSome) :
    (choreStateAt n j m hj b c_norm k₁ hk₁).isSome := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih (by omega)
    dsimp only [choreStateAt] at h
    change (choreRemovalStep n j hj b (choreStateAt n j m hj b c_norm (k₁ + d) (by omega)) _).1.isSome = true at h
    cases hprev : choreStateAt n j m hj b c_norm (k₁ + d) (by omega) with
    | none => rw [hprev] at h; simp [choreRemovalStep] at h
    | some _ => simp

theorem choreRemoval_succeeds {n j m : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {σ b : ℝ} (hσ0 : 0 < σ) (_hσ1 : σ ≤ 1) (hb : b_sigma n j σ ≤ b)
    (c : Valuation n m) (hc_nn : ∀ i e, 0 ≤ c i e)
    (hc_pos : ∀ i : Fin j, 0 < choresMMS c (i.castLE hjn))
    (hc_sig : ∀ (i : Fin j) (e : Fin m), c (i.castLE hjn) e ≤ σ * choresMMS c (i.castLE hjn)) :
    ∃ A : Allocation n m,
      runChoreRemoval n j m hjn b (fun i e => c (i.castLE hjn) e / choresMMS c (i.castLE hjn)) (by omega) = some A ∧
      (∀ i : Fin j, bundleValue c (i.castLE hjn) A (i.castLE hjn) ≤ b * choresMMS c (i.castLE hjn)) ∧
      (∀ o : Fin n, j ≤ o.1 → (bundle A o).card ≤ 1) := by
  classical
  let c_norm : Fin j → Fin m → ℝ := fun i e => c (i.castLE hjn) e / choresMMS c (i.castLE hjn)
  have hc_n_nn : ∀ i e, 0 ≤ c_norm i e := fun i e => div_nonneg (hc_nn _ e) (hc_pos i).le
  have hc_n_sig : ∀ i e, c_norm i e ≤ σ := fun i e => (div_le_iff₀ (hc_pos i)).mpr (hc_sig i e)
  have hb0 : 0 ≤ b := le_trans (b_sigma_nonneg hj1 hσ0.le) hb
  have hsum_le : ∀ i : Fin j, ∑ e : Fin m, c_norm i e ≤ (n : ℝ) := fun i => by
    dsimp only [c_norm]
    rw [← Finset.sum_div, div_le_iff₀ (hc_pos i)]
    exact total_le_n_mul_choresMMS c (i.castLE hjn)
  have hne_none : ∀ (k : ℕ) (hk : k ≤ m), (choreStateAt n j m hjn b c_norm k hk).isSome := by
    intro k hk
    induction k with
    | zero => simp [choreStateAt]
    | succ t ih =>
      have ht_lt : t < m := hk
      have hm_pos : 0 < m := Nat.zero_lt_of_lt ht_lt
      rcases Option.isSome_iff_exists.mp (ih (Nat.le_of_lt ht_lt)) with ⟨st, hst⟩
      have hinv := choreStateAt_inv hj1 hjn b σ hb0 c_norm hc_n_nn hc_n_sig t (Nat.le_of_lt ht_lt)
      rw [hst] at hinv
      rcases hinv with ⟨hact, houts_le, hloads, hle_b, ho_spec, hdiv_ih⟩
      rcases hdiv_ih hm_pos with ⟨divSet, divItem,
        hdiv_card, hdiv_disj, hdiv_prop, hdiv_inj, hassign_le, hrem_gt, houts_div⟩
      set tFin : Fin m := ⟨t, ht_lt⟩
      by_contra hfail
      have hnone : choreStateAt n j m hjn b c_norm (t + 1) hk = none := by
        cases h : choreStateAt n j m hjn b c_norm (t + 1) hk <;> simp_all
      dsimp only [choreStateAt] at hnone
      rw [hst] at hnone
      dsimp only [choreRemovalStep] at hnone
      simp only [hact, ↓reduceDIte] at hnone
      let B : Fin j → Finset (Fin m) := fun h =>
        Finset.univ.filter (fun e : Fin m => e.1 < t ∧
          choreChoiceAt n j m hjn b c_norm e = some (h.castLE hjn))
      have hB_disj : ∀ h₁ h₂ : Fin j, h₁ ≠ h₂ → Disjoint (B h₁) (B h₂) := by
        intro h₁ h₂ hne
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        rw [he1.2] at he2
        exact hne (by simpa using he2.2)
      have hB_lt_t : ∀ h (e : Fin m), e ∈ B h → e.1 < t := fun h e he =>
        (Finset.mem_filter.mp he).2.1
      have hdiv_not_B : ∀ h ∈ divSet, ∀ h', divItem h ∉ B h' := by
        intro h hh h' heB
        rcases hdiv_prop h hh with ⟨_, ⟨o, ho_ge, ho_eq⟩, _, _⟩
        have hch := (Finset.mem_filter.mp heB).2.2
        rw [ho_eq] at hch
        have h1 : o.1 = (h'.castLE hjn).1 := congrArg Fin.val (Option.some.inj hch)
        dsimp at h1; omega
      by_cases houts : 0 < st.outsiders
      · simp only [houts, ↓reduceDIte] at hnone
        set i := cheapestActive st.active hact (fun h => c_norm h tFin)
        have hi_mem : i ∈ st.active := cheapestActive_mem st.active hact _
        by_cases hfit : st.loads i + c_norm i tFin ≤ b
        · exfalso
          have hfit_raw : st.loads i + c_norm i ⟨t, hk⟩ ≤ b := hfit
          simp [hfit_raw] at hnone
        · have hfit_raw : ¬ st.loads i + c_norm i ⟨t, hk⟩ ≤ b := hfit
          simp only [hfit_raw, ↓reduceIte] at hnone
          have hgt_b : b < st.loads i + c_norm i tFin := lt_of_not_ge hfit
          by_cases hrem : (st.active.erase i).Nonempty
          · exfalso
            simp only [hrem, ↓reduceIte] at hnone
            have hlt : 0 < n ∧ 0 < st.outsiders := by omega
            simp [hlt] at hnone
          · rw [Finset.not_nonempty_iff_eq_empty] at hrem
            have hact_eq : st.active = {i} := by
              ext x; simp only [Finset.mem_singleton]
              exact ⟨fun hx => by by_contra hne; exact Finset.notMem_empty x (hrem ▸ Finset.mem_erase.mpr ⟨hne, hx⟩),
                fun h => by subst h; exact hi_mem⟩
            have hdiv_all : ∀ h : Fin j, h ≠ i → h ∈ divSet := by
              intro h hne
              exact houts_div houts h (by rw [hact_eq, Finset.mem_singleton]; exact hne)
            have hdiv_card_eq : divSet.card = j - 1 := by
              have hEq : divSet = Finset.univ.erase i := by
                ext h; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨fun hh => fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi_mem,
                  fun hne => hdiv_all h hne⟩
              rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
            have hd_eq : min (n - j) (j - 1) = j - 1 := min_eq_right (by omega)
            have hb_ge_nj : (n : ℝ) ≤ j * b := by
              have hb' := hb
              unfold b_sigma at hb'
              rw [hd_eq, Nat.sub_self] at hb'
              simp only [Nat.cast_zero, zero_mul, add_zero] at hb'
              have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
              rwa [div_le_iff₀ hj_pos, mul_comm] at hb'
            -- Sum c_norm i over B h ∪ {divItem h} for h ∈ divSet, and B i ∪ {tFin}
            let S_div : Finset (Fin m) := divSet.biUnion fun h => insert (divItem h) (B h)
            let S_i : Finset (Fin m) := insert tFin (B i)
            have hdisj_i : Disjoint S_i S_div := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              rcases Finset.mem_biUnion.mp he2 with ⟨h, hh, he_h⟩
              have hne : h ≠ i := fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi_mem
              rw [Finset.mem_insert] at he1 he_h
              rcases he1 with rfl | he1 <;> rcases he_h with he_h | he_h
              · have := (hdiv_prop h hh).1; rw [← he_h] at this; exact (lt_irrefl t) this
              · exact (lt_irrefl t) (hB_lt_t h tFin he_h)
              · exact hdiv_not_B h hh i (by rw [← he_h]; exact he1)
              · exact Finset.disjoint_left.mp (hB_disj i h hne.symm) he1 he_h
            have hsum_i : b < ∑ e ∈ S_i, c_norm i e := by
              have hnot : tFin ∉ B i := fun ht => (lt_irrefl t) (hB_lt_t i tFin ht)
              rw [Finset.sum_insert hnot, ← hloads i]
              linarith
            have hsum_div_each : ∀ h ∈ divSet, b < ∑ e ∈ insert (divItem h) (B h), c_norm i e := by
              intro h hh
              have hnot : divItem h ∉ B h := hdiv_not_B h hh h
              rw [Finset.sum_insert hnot]
              rcases hdiv_prop h hh with ⟨_, _, hbd, hmin_d⟩
              have hB_le : st.loads h ≤ ∑ e ∈ B h, c_norm i e := by
                rw [hloads h]
                apply Finset.sum_le_sum
                intro e he
                have he_mem := Finset.mem_filter.mp he
                exact hassign_le h e he_mem.2.1 he_mem.2.2 i hi_mem
              linarith [hmin_d i hi_mem]
            have hdisj_div : Set.PairwiseDisjoint (divSet : Set (Fin j)) (fun h => insert (divItem h) (B h)) := by
              intro h₁ hh₁ h₂ hh₂ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro e he1 he2
              rw [Finset.mem_insert] at he1 he2
              rcases he1 with rfl | he1 <;> rcases he2 with he2 | he2
              · exact hne (hdiv_inj h₁ hh₁ h₂ hh₂ he2)
              · exact hdiv_not_B h₁ hh₁ h₂ he2
              · exact hdiv_not_B h₂ hh₂ h₁ (by rw [← he2]; exact he1)
              · exact Finset.disjoint_left.mp (hB_disj h₁ h₂ hne) he1 he2
            have hsum_div : (divSet.card : ℝ) * b < ∑ e ∈ S_div, c_norm i e := by
              rw [Finset.sum_biUnion hdisj_div]
              by_cases hde : divSet.Nonempty
              · calc (divSet.card : ℝ) * b = ∑ _ ∈ divSet, b := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ < ∑ h ∈ divSet, ∑ e ∈ insert (divItem h) (B h), c_norm i e :=
                    Finset.sum_lt_sum_of_nonempty hde hsum_div_each
              · rw [Finset.not_nonempty_iff_eq_empty] at hde
                subst hde; simp at hdiv_card_eq
                -- If divSet = ∅ then j = 1 and S_i alone > b ≥ n = 1!
                exfalso
                have hj1' : j = 1 := by omega
                have hn_le : (n : ℝ) ≤ b := by
                  have := hb_ge_nj; rw [hj1'] at this; simpa using this
                have htot := hsum_le i
                have hsi_le : ∑ e ∈ S_i, c_norm i e ≤ ∑ e : Fin m, c_norm i e :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hc_n_nn i e)
                linarith
            have htot_gt : (n : ℝ) < ∑ e : Fin m, c_norm i e := by
              calc (n : ℝ) ≤ j * b := hb_ge_nj
                _ = (1 + (divSet.card : ℝ)) * b := by
                    rw [hdiv_card_eq, Nat.cast_sub hj1]; ring
                _ = b + (divSet.card : ℝ) * b := by ring
                _ < (∑ e ∈ S_i, c_norm i e) + ∑ e ∈ S_div, c_norm i e := add_lt_add hsum_i hsum_div
                _ = ∑ e ∈ S_i ∪ S_div, c_norm i e := (Finset.sum_union hdisj_i).symm
                _ ≤ ∑ e : Fin m, c_norm i e :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hc_n_nn i e)
            linarith [hsum_le i]
      · simp only [houts, ↓reduceDIte] at hnone
        have houts0 : st.outsiders = 0 := by omega
        set active' := st.active.filter fun h => st.loads h + c_norm h tFin ≤ b
        have hact'_empty : active' = ∅ := by
          by_contra hne
          have hne' := Finset.nonempty_iff_ne_empty.mpr hne
          simp [active', hne'] at hnone
        have hfail_all : ∀ h ∈ st.active, b < st.loads h + c_norm h tFin := by
          intro h hh
          by_contra hle
          have : h ∈ active' := Finset.mem_filter.mpr ⟨hh, le_of_not_gt hle⟩
          rw [hact'_empty] at this
          exact Finset.notMem_empty _ this
        obtain ⟨i, hi_mem⟩ := hact
        have hdiv_card_eq : divSet.card = n - j := by rw [hdiv_card, houts0, Nat.sub_zero]
        have hd_eq : min (n - j) (j - 1) = n - j := by
          have : divSet ⊆ Finset.univ.erase i := fun h hh =>
            Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi_mem,
              Finset.mem_univ _⟩
          have hle_j1 : divSet.card ≤ j - 1 := by
            have := Finset.card_le_card this
            rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this
          exact min_eq_left (by omega)
        have hb_ineq : (n : ℝ) + ((j - 1 - (n - j) : ℕ) : ℝ) * σ ≤ j * b := by
          have hb' := hb
          unfold b_sigma at hb'
          rw [hd_eq] at hb'
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
          rw [div_le_iff₀ hj_pos] at hb'
          linarith
        let remSet : Finset (Fin j) := (Finset.univ.erase i) \ divSet
        have hrem_card : remSet.card = j - 1 - (n - j) := by
          have hsub : divSet ⊆ Finset.univ.erase i := fun h hh =>
            Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi_mem,
              Finset.mem_univ _⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hdiv_card_eq]
        have hrem_gt_each : ∀ h ∈ remSet, b - σ < st.loads h := by
          intro h hh
          rw [Finset.mem_sdiff, Finset.mem_erase] at hh
          by_cases ha : h ∈ st.active
          · have := hfail_all h ha; have := hc_n_sig h tFin; linarith
          · exact hrem_gt h ha hh.2
        have hrem_le_i : ∀ h ∈ remSet, st.loads h ≤ ∑ e ∈ B h, c_norm i e := by
          intro h hh
          rw [hloads h]
          apply Finset.sum_le_sum
          intro e he
          have he_mem := Finset.mem_filter.mp he
          exact hassign_le h e he_mem.2.1 he_mem.2.2 i hi_mem
        let S_i : Finset (Fin m) := insert tFin (B i)
        let S_div : Finset (Fin m) := divSet.biUnion fun h => insert (divItem h) (B h)
        let S_rem : Finset (Fin m) := remSet.biUnion B
        have hsum_i : b < ∑ e ∈ S_i, c_norm i e := by
          have hnot : tFin ∉ B i := fun ht => (lt_irrefl t) (hB_lt_t i tFin ht)
          rw [Finset.sum_insert hnot, ← hloads i]
          linarith [hfail_all i hi_mem]
        have hdisj_div : Set.PairwiseDisjoint (divSet : Set (Fin j)) (fun h => insert (divItem h) (B h)) := by
          intro h₁ hh₁ h₂ hh₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          rw [Finset.mem_insert] at he1 he2
          rcases he1 with rfl | he1 <;> rcases he2 with he2 | he2
          · exact hne (hdiv_inj h₁ hh₁ h₂ hh₂ he2)
          · exact hdiv_not_B h₁ hh₁ h₂ he2
          · exact hdiv_not_B h₂ hh₂ h₁ (by rw [← he2]; exact he1)
          · exact Finset.disjoint_left.mp (hB_disj h₁ h₂ hne) he1 he2
        have hdisj_rem : Set.PairwiseDisjoint (remSet : Set (Fin j)) B := by
          intro h₁ _ h₂ _ hne; exact hB_disj h₁ h₂ hne
        have hdisj_i_div : Disjoint S_i S_div := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_biUnion.mp he2 with ⟨h, hh, he_h⟩
          have hne : h ≠ i := fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi_mem
          rw [Finset.mem_insert] at he1 he_h
          rcases he1 with rfl | he1 <;> rcases he_h with he_h | he_h
          · have := (hdiv_prop h hh).1; rw [← he_h] at this; exact (lt_irrefl t) this
          · exact (lt_irrefl t) (hB_lt_t h tFin he_h)
          · exact hdiv_not_B h hh i (by rw [← he_h]; exact he1)
          · exact Finset.disjoint_left.mp (hB_disj i h hne.symm) he1 he_h
        have hdisj_i_rem : Disjoint S_i S_rem := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_biUnion.mp he2 with ⟨h, hh, he_h⟩
          have hne : h ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hh).1).1
          rw [Finset.mem_insert] at he1
          rcases he1 with rfl | he1
          · exact (lt_irrefl t) (hB_lt_t h tFin he_h)
          · exact Finset.disjoint_left.mp (hB_disj i h hne.symm) he1 he_h
        have hdisj_div_rem : Disjoint S_div S_rem := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_biUnion.mp he1 with ⟨h₁, hh₁, he_1⟩
          rcases Finset.mem_biUnion.mp he2 with ⟨h₂, hh₂, he_2⟩
          have hne : h₁ ≠ h₂ := fun heq => by subst heq; exact (Finset.mem_sdiff.mp hh₂).2 hh₁
          rw [Finset.mem_insert] at he_1
          rcases he_1 with rfl | he_1
          · exact hdiv_not_B h₁ hh₁ h₂ he_2
          · exact Finset.disjoint_left.mp (hB_disj h₁ h₂ hne) he_1 he_2
        have hsum_div_ge : (divSet.card : ℝ) * b ≤ ∑ e ∈ S_div, c_norm i e := by
          rw [Finset.sum_biUnion hdisj_div]
          calc (divSet.card : ℝ) * b = ∑ _ ∈ divSet, b := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ h ∈ divSet, ∑ e ∈ insert (divItem h) (B h), c_norm i e := by
              apply Finset.sum_le_sum; intro h hh
              have hnot : divItem h ∉ B h := hdiv_not_B h hh h
              rw [Finset.sum_insert hnot]
              rcases hdiv_prop h hh with ⟨_, _, hbd, hmin_d⟩
              have hB_le : st.loads h ≤ ∑ e ∈ B h, c_norm i e := by
                rw [hloads h]; apply Finset.sum_le_sum; intro e he
                have he_mem := Finset.mem_filter.mp he
                exact hassign_le h e he_mem.2.1 he_mem.2.2 i hi_mem
              linarith [hmin_d i hi_mem]
        have hsum_rem_ge : (remSet.card : ℝ) * (b - σ) ≤ ∑ e ∈ S_rem, c_norm i e := by
          rw [Finset.sum_biUnion hdisj_rem]
          calc (remSet.card : ℝ) * (b - σ) = ∑ _ ∈ remSet, (b - σ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ h ∈ remSet, ∑ e ∈ B h, c_norm i e := by
              apply Finset.sum_le_sum; intro h hh
              exact (le_trans (hrem_gt_each h hh).le (hrem_le_i h hh))
        have hsum_ge_n : (n : ℝ) < ∑ e ∈ S_i ∪ S_div ∪ S_rem, c_norm i e := by
          have hdisj12 : Disjoint S_i S_div := hdisj_i_div
          have hdisj123 : Disjoint (S_i ∪ S_div) S_rem := Finset.disjoint_union_left.mpr ⟨hdisj_i_rem, hdisj_div_rem⟩
          rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
          have hcard_sum : 1 + (divSet.card : ℝ) + (remSet.card : ℝ) = j := by
            rw [hdiv_card_eq, hrem_card]
            have hle1 : n - j ≤ j - 1 := by
              have : divSet ⊆ Finset.univ.erase i := fun h hh =>
                Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact Finset.disjoint_left.mp hdiv_disj hh hi_mem, Finset.mem_univ _⟩
              have := Finset.card_le_card this
              rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hdiv_card_eq] at this
            rw [Nat.cast_sub hle1, Nat.cast_sub hj1]; ring
          have hcalc : (n : ℝ) ≤ b + (divSet.card : ℝ) * b + (remSet.card : ℝ) * (b - σ) := by
            have hstep1 : b + (divSet.card : ℝ) * b + (remSet.card : ℝ) * (b - σ) =
                (1 + (divSet.card : ℝ) + (remSet.card : ℝ)) * b - (remSet.card : ℝ) * σ := by ring
            rw [hstep1, hcard_sum, hrem_card]
            linarith [hb_ineq]
          linarith
        have htot_le : ∑ e ∈ S_i ∪ S_div ∪ S_rem, c_norm i e ≤ ∑ e : Fin m, c_norm i e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hc_n_nn i e)
        linarith [hsum_le i]
  rcases Option.isSome_iff_exists.mp (hne_none m (le_refl m)) with ⟨st, hst⟩
  have hinv := choreStateAt_inv hj1 hjn b σ hb0 c_norm hc_n_nn hc_n_sig m (le_refl m)
  rw [hst] at hinv
  rcases hinv with ⟨hact, houts_le, hloads, hle_b, ho_spec, _⟩
  let A : Allocation n m := fun t => (choreChoiceAt n j m hjn b c_norm t).getD ⟨0, by omega⟩
  have hch_some : ∀ t : Fin m, ∃ x, choreChoiceAt n j m hjn b c_norm t = some x := fun t =>
    Option.isSome_iff_exists.mp (choreChoiceAt_isSome hjn b c_norm
      (choreStateAt_isSome_mono hjn b c_norm (Nat.succ_le_of_lt t.2) (le_refl m) t.2
        (Option.isSome_iff_exists.mpr ⟨st, hst⟩)))
  have hA_eq_iff : ∀ t : Fin m, ∀ x : Fin n, A t = x ↔ choreChoiceAt n j m hjn b c_norm t = some x := by
    intro t x
    rcases hch_some t with ⟨y, hy⟩
    simp [A, hy]
  refine ⟨A, ?_, ?_, ?_⟩
  · unfold runChoreRemoval
    rw [show (choreStateAt n j m hjn b c_norm m (le_refl m)).isSome = true by rw [hst]; rfl]
    simp only [↓reduceIte]
    rfl
  · intro i
    have hi_le : st.loads i ≤ b := hle_b i
    rw [hloads i] at hi_le
    have hbv : bundleValue c (i.castLE hjn) A (i.castLE hjn) =
        choresMMS c (i.castLE hjn) *
        ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.1 < m ∧
          choreChoiceAt n j m hjn b c_norm e = some (i.castLE hjn)), c_norm i e := by
      unfold bundleValue bundle c_norm
      rw [Finset.mul_sum]
      refine Finset.sum_congr ?_ ?_
      · ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun he => ⟨e.2, (hA_eq_iff e (i.castLE hjn)).mp he⟩,
          fun he => (hA_eq_iff e (i.castLE hjn)).mpr he.2⟩
      · intro e _; field_simp [(hc_pos i).ne']
    rw [hbv]
    calc choresMMS c (i.castLE hjn) * ∑ e ∈ _, c_norm i e
        ≤ choresMMS c (i.castLE hjn) * b := mul_le_mul_of_nonneg_left hi_le (hc_pos i).le
      _ = b * choresMMS c (i.castLE hjn) := mul_comm _ _
  · intro o ho
    rcases ho_spec o ho with ⟨_, hcard⟩
    refine le_trans (Finset.card_le_card ?_) hcard
    intro e he
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨e.2, (hA_eq_iff e o).mp he⟩

lemma choreStateAt_none_mono {n j m : ℕ} (hjn : j ≤ n) (b : ℝ) (c_norm : Fin j → Fin m → ℝ)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ m) (ht₂ : t₂ ≤ m) (hle : t₁ ≤ t₂)
    (hnone : choreStateAt n j m hjn b c_norm t₁ ht₁ = none) :
    choreStateAt n j m hjn b c_norm t₂ ht₂ = none := by
  by_contra hsome
  have hs1 := choreStateAt_isSome_mono hjn b c_norm ht₁ ht₂ hle (Option.isSome_iff_ne_none.mpr hsome)
  rw [hnone] at hs1
  simp at hs1

lemma choreStateAt_eq_of_eq {n j m : ℕ} (hj : j ≤ n) (b : ℝ) (c_norm : Fin j → Fin m → ℝ)
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m) :
    choreStateAt n j m hj b c_norm k₁ hk₁ = choreStateAt n j m hj b c_norm k₂ hk₂ := by
  subst h; rfl

lemma choreStateAt_succ {n j m : ℕ} (hj : j ≤ n) (b : ℝ) (c_norm : Fin j → Fin m → ℝ)
    (k : ℕ) (hk : k + 1 ≤ m) :
    choreStateAt n j m hj b c_norm (k + 1) hk =
      (choreRemovalStep n j hj b (choreStateAt n j m hj b c_norm k (Nat.le_of_lt hk))
        (fun i => c_norm i ⟨k, hk⟩)).1 := rfl

theorem choreRemoval_fails_below_threshold (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (b σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hb_lt : b < b_sigma n j σ) :
    ∃ (m : ℕ) (c : Valuation n m),
      (∀ i e, 0 ≤ c i e) ∧
      (∀ i : Fin n, choresMMS c i = 1) ∧
      (∀ (i : Fin j) (e : Fin m), c (i.castLE hjn) e ≤ σ) ∧
      runChoreRemoval n j m hjn b (fun i e => c (i.castLE hjn) e / choresMMS c (i.castLE hjn)) (by omega) = none := by
  have hn1 : 1 ≤ n := le_trans hj1 hjn
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  by_cases hb_nj : b < (n : ℝ) / j
  · -- Case 1: b < n / j. Uniform chores of size 1 / D.
    have hgap : 0 < (n : ℝ) - (j : ℝ) * b := by
      have := (lt_div_iff₀ hj_pos).mp hb_nj
      linarith
    obtain ⟨D, hD1, hDσ, hD_gap⟩ : ∃ D : ℕ, 1 ≤ D ∧ (1 : ℝ) / D ≤ σ ∧
        ((n - j : ℕ) : ℝ) / D < (n : ℝ) - (j : ℝ) * b := by
      obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max (1 / σ) (((n - j : ℕ) : ℝ) / ((n : ℝ) - (j : ℝ) * b)))
      let D : ℕ := max 1 D₀
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 D₀)
      have hD0_le : (D₀ : ℝ) ≤ D := by exact_mod_cast le_max_right 1 D₀
      refine ⟨D, le_max_left _ _, ?_, ?_⟩
      · have hD_gt : 1 / σ < D := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hD₀) hD0_le
        rw [div_le_iff₀ hD_pos]
        rw [div_lt_iff₀ hσ0] at hD_gt
        linarith
      · have hD_gt : ((n - j : ℕ) : ℝ) / ((n : ℝ) - (j : ℝ) * b) < D :=
          lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hD₀) hD0_le
        rw [div_lt_iff₀ hD_pos]
        rw [div_lt_iff₀ hgap] at hD_gt
        linarith
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
    refine ⟨n * D, fun _ _ => (1 : ℝ) / D, ?_, ?_, ?_, ?_⟩
    · intro _ _; positivity
    · intro i
      let P : Allocation n (n * D) := fun e => ⟨e.1 / D, Nat.div_lt_of_lt_mul (by linarith [e.2])⟩
      refine (equipartition_mms _ i P 1 ?_).2
      intro k
      unfold bundleValue bundle
      have hcard : (Finset.univ.filter fun e : Fin (n * D) => P e = k).card = D := by
        have himg : Finset.univ.filter (fun e : Fin (n * D) => P e = k) =
            Finset.univ.image (fun t : Fin D => (⟨k.1 * D + t.1, by
              have := k.2; have := t.2
              calc k.1 * D + t.1 < k.1 * D + D := Nat.add_lt_add_left this _
                _ = (k.1 + 1) * D := by ring
                _ ≤ n * D := Nat.mul_le_mul_right D (by omega)⟩ : Fin (n * D))) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P, Fin.ext_iff]
          constructor
          · intro hk
            refine ⟨⟨e.1 % D, Nat.mod_lt _ (by omega)⟩, ?_⟩
            dsimp only
            rw [← hk, mul_comm (e.1 / D) D]
            exact Nat.div_add_mod e.1 D
          · rintro ⟨t, ht⟩
            rw [← ht, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < D), Nat.div_eq_of_lt t.2, zero_add]
        rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
          Finset.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hD_pos.ne']
    · intro _ _; exact hDσ
    · by_contra hne
      rcases Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne) with ⟨A, hA⟩
      unfold runChoreRemoval at hA
      let c₁ : Valuation n (n * D) := fun _ _ => (1 : ℝ) / D
      let c_norm₁ : Fin j → Fin (n * D) → ℝ := fun i e => c₁ (i.castLE hjn) e / choresMMS c₁ (i.castLE hjn)
      have hsome : (choreStateAt n j (n * D) hjn b c_norm₁ (n * D) (le_refl _)).isSome = true := by
        by_contra hf
        have hf' : (choreStateAt n j (n * D) hjn b c_norm₁ (n * D) (le_refl _)).isSome = false :=
          Bool.eq_false_iff.mpr hf
        change (if (choreStateAt n j (n * D) hjn b c_norm₁ (n * D) (le_refl _)).isSome = true then
          some fun t => (choreChoiceAt n j (n * D) hjn b c_norm₁ t).getD ⟨0, hn1⟩ else none) = some A at hA
        rw [hf'] at hA
        simp at hA
      rcases Option.isSome_iff_exists.mp hsome with ⟨st, hst⟩
      have hmms1 : ∀ i : Fin n, choresMMS c₁ i = 1 := by
        intro i
        let P : Allocation n (n * D) := fun e => ⟨e.1 / D, Nat.div_lt_of_lt_mul (by linarith [e.2])⟩
        refine (equipartition_mms c₁ i P 1 ?_).2
        intro k
        unfold bundleValue bundle c₁
        have hcard : (Finset.univ.filter fun e : Fin (n * D) => P e = k).card = D := by
          have himg : Finset.univ.filter (fun e : Fin (n * D) => P e = k) =
              Finset.univ.image (fun t : Fin D => (⟨k.1 * D + t.1, by
                have := k.2; have := t.2
                calc k.1 * D + t.1 < k.1 * D + D := Nat.add_lt_add_left this _
                  _ = (k.1 + 1) * D := by ring
                  _ ≤ n * D := Nat.mul_le_mul_right D (by omega)⟩ : Fin (n * D))) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P, Fin.ext_iff]
            constructor
            · intro hk
              refine ⟨⟨e.1 % D, Nat.mod_lt _ (by omega)⟩, ?_⟩
              dsimp only
              rw [← hk, mul_comm (e.1 / D) D]
              exact Nat.div_add_mod e.1 D
            · rintro ⟨t, ht⟩
              rw [← ht, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < D), Nat.div_eq_of_lt t.2, zero_add]
          rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
            Finset.card_fin]
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        field_simp [hD_pos.ne']
      have hc_n₁_eq : ∀ i e, c_norm₁ i e = (1 : ℝ) / D := fun i e => by
        dsimp only [c_norm₁, c₁]; rw [hmms1, div_one]
      have hb0 : 0 ≤ b := by
        by_contra hb_neg
        push Not at hb_neg
        have hneg_inv : ∀ (k : ℕ) (hk : k ≤ n * D),
            match choreStateAt n j (n * D) hjn b c_norm₁ k hk with
            | none => True
            | some s => (∀ h, 0 ≤ s.loads h) ∧ s.outsiders + k = n - j := by
          intro k hk
          induction k with
          | zero =>
            dsimp only [choreStateAt]
            exact ⟨fun _ => le_refl _, Nat.add_zero _⟩
          | succ t iht =>
            have iht' := iht (Nat.le_of_lt hk)
            dsimp only [choreStateAt]
            cases hst_t : choreStateAt n j (n * D) hjn b c_norm₁ t (Nat.le_of_lt hk) with
            | none => simp only [choreRemovalStep]
            | some s =>
              rw [hst_t] at iht'
              rcases iht' with ⟨hs_nn, hs_out⟩
              dsimp only [choreRemovalStep]
              by_cases hact : s.active.Nonempty
              · simp only [hact, ↓reduceDIte]
                by_cases houts : 0 < s.outsiders
                · simp only [houts, ↓reduceDIte]
                  set i₀ := cheapestActive s.active hact (fun h => c_norm₁ h ⟨t, hk⟩)
                  have hnofit : ¬ s.loads i₀ + c_norm₁ i₀ ⟨t, hk⟩ ≤ b := by
                    rw [hc_n₁_eq i₀ ⟨t, hk⟩]; linarith [hs_nn i₀, div_pos one_pos hD_pos]
                  simp only [hnofit, ↓reduceIte]
                  split_ifs <;> try trivial
                  exact ⟨hs_nn, show (s.outsiders - 1) + (t + 1) = n - j by omega⟩
                · simp only [houts, ↓reduceDIte]
                  have hempty : ¬ (s.active.filter fun h => s.loads h + c_norm₁ h ⟨t, hk⟩ ≤ b).Nonempty := by
                    rintro ⟨h, hh⟩
                    have hfit := (Finset.mem_filter.mp hh).2
                    rw [hc_n₁_eq h ⟨t, hk⟩] at hfit
                    linarith [hs_nn h, div_pos one_pos hD_pos]
                  simp only [hempty, ↓reduceDIte]
              · simp only [hact, ↓reduceDIte]
        have hbad := hneg_inv (n * D) (le_refl _)
        rw [hst] at hbad
        have hnD_ge : n ≤ n * D := Nat.le_mul_of_pos_right n hD1
        omega
      have hinv := choreStateAt_inv hj1 hjn b σ hb0 c_norm₁
        (fun i e => by rw [hc_n₁_eq i e]; positivity) (fun i e => by rw [hc_n₁_eq i e]; exact hDσ) (n * D) (le_refl _)
      rw [hst] at hinv
      rcases hinv with ⟨_, _, hloads, hle_b, ho_spec, _⟩
      have hA_eq_iff : ∀ t : Fin (n * D), ∀ x : Fin n, A t = x ↔ choreChoiceAt n j (n * D) hjn b c_norm₁ t = some x := by
        intro t x
        have hch := choreChoiceAt_isSome hjn b c_norm₁
          (choreStateAt_isSome_mono hjn b c_norm₁ (Nat.succ_le_of_lt t.2) (le_refl _) t.2
            (Option.isSome_iff_exists.mpr ⟨st, hst⟩))
        rcases Option.isSome_iff_exists.mp hch with ⟨y, hy⟩
        have hsome' : (choreStateAt n j (n * D) hjn b c_norm₁ (n * D) (le_refl _)).isSome = true := hsome
        dsimp only [runChoreRemoval] at hA
        change (if (choreStateAt n j (n * D) hjn b c_norm₁ (n * D) (le_refl _)).isSome = true then
          some fun t => (choreChoiceAt n j (n * D) hjn b c_norm₁ t).getD ⟨0, hn1⟩ else none) = some A at hA
        simp only [hsome', ↓reduceIte] at hA
        have hA' : (fun t => (choreChoiceAt n j (n * D) hjn b c_norm₁ t).getD ⟨0, hn1⟩) = A := Option.some.inj hA
        rw [← hA']
        simp [hy]
      have hsel_le : ∀ i : Fin j, ((bundle A (i.castLE hjn)).card : ℝ) * (1 / D) ≤ b := by
        intro i
        have hi := hle_b i
        rw [hloads i] at hi
        refine le_trans (le_of_eq ?_) hi
        have hflt : bundle A (i.castLE hjn) = Finset.univ.filter (fun e : Fin (n * D) =>
            e.1 < n * D ∧ choreChoiceAt n j (n * D) hjn b c_norm₁ e = some (i.castLE hjn)) := by
          ext e; simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, e.2, hA_eq_iff]
        rw [hflt, Finset.sum_congr rfl (fun e _ => hc_n₁_eq i e)]
        rw [Finset.sum_const, nsmul_eq_mul]
      have hout_le : ∀ o : Fin n, j ≤ o.1 → ((bundle A o).card : ℝ) * (1 / D) ≤ 1 / D := by
        intro o ho
        have hcard1 : (bundle A o).card ≤ 1 := by
          refine le_trans (Finset.card_le_card ?_) (ho_spec o ho).2
          intro e he
          simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨e.2, (hA_eq_iff e o).mp he⟩
        have h1 : ((bundle A o).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        simpa using mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_one hD_pos.le)
      have htot : ((n * D : ℕ) : ℝ) * (1 / D) = ∑ k : Fin n, ((bundle A k).card : ℝ) * (1 / D) := by
        have := sum_bundles (fun _ : Fin (n * D) => (1 : ℝ) / D) A
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        exact this.symm
      have hsum_upper : ∑ k : Fin n, ((bundle A k).card : ℝ) * (1 / D) ≤ j * b + ((n - j : ℕ) : ℝ) / D := by
        have hsplit : (Finset.univ : Finset (Fin n)) =
            (Finset.univ.image (fun i : Fin j => i.castLE hjn)) ∪
            (Finset.univ.filter (fun k : Fin n => j ≤ k.1)) := by
          ext k; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro _; by_cases hk : k.1 < j; exact Or.inl ⟨⟨k.1, hk⟩, rfl⟩; exact Or.inr (Nat.le_of_not_lt hk)
          · intro _; trivial
        have hdisj : Disjoint (Finset.univ.image (fun i : Fin j => i.castLE hjn))
            (Finset.univ.filter (fun k : Fin n => j ≤ k.1)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rcases Finset.mem_image.mp hk1 with ⟨i, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk2
          exact absurd hk2 (not_le_of_gt i.2)
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ k ∈ Finset.univ.image (fun i : Fin j => i.castLE hjn), ((bundle A k).card : ℝ) * (1 / D) ≤ j * b := by
          rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
          calc ∑ i : Fin j, ((bundle A (i.castLE hjn)).card : ℝ) * (1 / D)
              ≤ ∑ _ : Fin j, b := Finset.sum_le_sum fun i _ => hsel_le i
            _ = j * b := by simp
        have hcard_out : (Finset.univ.filter (fun k : Fin n => j ≤ k.1)).card = n - j := by
          have himg : Finset.univ.filter (fun k : Fin n => j ≤ k.1) =
              Finset.univ.image (fun t : Fin (n - j) => (⟨j + t.1, by
                calc j + t.1 < j + (n - j) := Nat.add_lt_add_left t.2 j
                  _ = n := Nat.add_sub_cancel' hjn⟩ : Fin n)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
            constructor
            · intro hk; exact ⟨⟨k.1 - j, Nat.sub_lt_sub_right hk k.2⟩, Nat.add_sub_cancel' hk⟩
            · rintro ⟨t, ht⟩; simp only [← ht]; exact Nat.le_add_right j t.1
          rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
            Finset.card_fin]
        have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k.1), ((bundle A k).card : ℝ) * ((1 : ℝ) / D) ≤
            ((n - j : ℕ) : ℝ) / D := by
          calc ∑ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k.1), ((bundle A k).card : ℝ) * ((1 : ℝ) / D)
              ≤ ∑ _ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k.1), ((1 : ℝ) / D) :=
                Finset.sum_le_sum fun k hk => hout_le k (Finset.mem_filter.mp hk).2
            _ = ((n - j : ℕ) : ℝ) / D := by rw [Finset.sum_const, hcard_out, nsmul_eq_mul]; ring
        linarith
      have htot_eq : ((n * D : ℕ) : ℝ) * (1 / D) = n := by push_cast; field_simp [hD_pos.ne']
      linarith
  · -- Case 2: n / j ≤ b < b_sigma n j σ
    push Not at hb_nj
    set d := min (n - j) (j - 1)
    have hj_gt : n + 1 < 2 * j := by
      by_contra hle
      push Not at hle
      have hd_eq : d = j - 1 := min_eq_right (by omega)
      have hb_eq : b_sigma n j σ = (n : ℝ) / j := by
        unfold b_sigma
        change (n + ((j - 1 - d : ℕ) : ℝ) * σ) / j = (n : ℝ) / j
        rw [hd_eq, Nat.sub_self]; simp
      linarith
    have hd_eq : d = n - j := min_eq_left (by omega)
    have hd_lt_j : d < j := by omega
    have hdj_pos : 0 < j - d := by omega
    have hgap : 0 < (n : ℝ) - ((j : ℝ) * (b - σ) + ((d + 1 : ℕ) : ℝ) * σ) := by
      have hb' := hb_lt
      unfold b_sigma at hb'
      change b < (n + ((j - 1 - d : ℕ) : ℝ) * σ) / j at hb'
      have := (lt_div_iff₀ hj_pos).mp hb'
      have hsub1 : ((j - 1 - d : ℕ) : ℝ) = (j : ℝ) - 1 - d := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hj1]; push_cast; ring
      rw [hsub1] at this
      push_cast
      linarith
    have hb_ge_sig : σ ≤ b := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) / j := (one_le_div hj_pos).mpr (by exact_mod_cast hjn)
      linarith
    set gap := (n : ℝ) - ((j : ℝ) * (b - σ) + ((d + 1 : ℕ) : ℝ) * σ)
    set eps := min (σ / 2) (gap / (2 * j))
    have heps_pos : 0 < eps := lt_min (by positivity) (by positivity)
    set ℓ := b - σ + eps
    have hℓ_gt : b - σ < ℓ := by dsimp only [ℓ]; linarith
    have hℓ_lt : ℓ < b := by
      have := min_le_left (σ / 2) (gap / (2 * j))
      dsimp only [ℓ, eps]; linarith
    have hℓ_pos : 0 < ℓ := by linarith
    have hℓ_gap : (j : ℝ) * ℓ + ((d + 1 : ℕ) : ℝ) * σ ≤ (n : ℝ) - gap / 2 := by
      have heps_le : eps ≤ gap / (2 * j) := min_le_right _ _
      have hje : (j : ℝ) * eps ≤ gap / 2 := by
        calc (j : ℝ) * eps ≤ j * (gap / (2 * j)) := mul_le_mul_of_nonneg_left heps_le hj_pos.le
          _ = gap / 2 := by field_simp [hj_pos.ne']
      dsimp only [ℓ]
      linarith
    obtain ⟨M, hM1, hM_sig, hM_pack⟩ : ∃ M : ℕ, 1 ≤ M ∧ ℓ / M ≤ σ ∧ (n : ℝ) * (ℓ / M) < gap / 2 := by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (ℓ / σ) (2 * n * ℓ / gap))
      let M : ℕ := max 1 M₀
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M₀)
      have hM0_le : (M₀ : ℝ) ≤ M := by exact_mod_cast le_max_right 1 M₀
      refine ⟨M, le_max_left _ _, ?_, ?_⟩
      · have h1 : ℓ / σ < M := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hM₀) hM0_le
        rw [div_lt_iff₀ hσ0] at h1
        exact (div_le_iff₀ hM_pos).mpr (by linarith [h1])
      · have h2 : 2 * n * ℓ / gap < M := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM₀) hM0_le
        rw [div_lt_iff₀ hgap] at h2
        rw [mul_div_assoc', div_lt_iff₀ hM_pos]
        linarith
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    set μ := ℓ / M
    have hμ_pos : 0 < μ := div_pos hℓ_pos hM_pos
    have hμ_le_sig : μ ≤ σ := hM_sig
    obtain ⟨F, hF1, hFσ⟩ : ∃ F : ℕ, 1 ≤ F ∧ (1 : ℝ) / F ≤ σ := by
      obtain ⟨F₀, hF₀⟩ := exists_nat_gt (1 / σ)
      let F : ℕ := max 1 F₀
      have hF_pos : (0 : ℝ) < F := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 F₀)
      have hF0_le : (F₀ : ℝ) ≤ F := by exact_mod_cast le_max_right 1 F₀
      refine ⟨F, le_max_left _ _, ?_⟩
      have h1 : 1 / σ < F := lt_of_lt_of_le hF₀ hF0_le
      rw [div_lt_iff₀ hσ0] at h1
      exact (div_le_iff₀ hF_pos).mpr (by linarith [h1])
    have hF_pos : (0 : ℝ) < F := by exact_mod_cast hF1
    let m_pre := j * (M + 1)
    let m_tot := m_pre + n * F
    -- Prefix valuation on [0, m_pre) for selected rows i : Fin j:
    -- Round r (0 ≤ r < j), step t (0 ≤ t < M): microchore μ iff r ≤ i;
    -- step t = M: if r < d then σ iff r ≤ i, else (d ≤ r) σ iff r = i.
    let preCost : Fin j → Fin m_pre → ℝ := fun i e =>
      let r := e.1 / (M + 1)
      let t := e.1 % (M + 1)
      if t < M then (if r ≤ i.1 then μ else 0)
      else if r < d then (if r ≤ i.1 then σ else 0)
      else (if r = i.1 then σ else 0)
    have hpre_nn : ∀ i e, 0 ≤ preCost i e := by
      intro i e; dsimp only [preCost]
      split_ifs <;> linarith [hμ_pos, hσ0]
    have hpre_sig : ∀ i e, preCost i e ≤ σ := by
      intro i e; dsimp only [preCost]
      split_ifs <;> linarith [hμ_le_sig, hσ0]
    -- For each selected row i : Fin j, build an explicit n-bin packing P_row i of preCost i
    -- where every bin k has prefix load ≤ 1, then define filler pieces (1 - load_{i,k}) / F.
    let sCount : Fin j → ℕ := fun i => min (i.1 + 1) d + (if d ≤ i.1 then 1 else 0)
    have hsCount_le : ∀ i : Fin j, sCount i ≤ d + 1 := fun i => by
      dsimp only [sCount]; split_ifs <;> omega
    have hsCount_le_n : ∀ i : Fin j, sCount i ≤ n := fun i => by
      have := hsCount_le i; omega
    let cap : Fin j → Fin n → ℝ := fun i k => if k.1 < sCount i then 1 - σ else 1
    let Kcap : Fin j → Fin n → ℕ := fun i k => Nat.floor (cap i k / μ)
    have hKcap_ge : ∀ i : Fin j, j * M ≤ ∑ k : Fin n, Kcap i k := by
      intro i
      have hcap_sum : (n : ℝ) - ((d + 1 : ℕ) : ℝ) * σ ≤ ∑ k : Fin n, cap i k := by
        have hsum_c : ∑ k : Fin n, cap i k = (n : ℝ) - (sCount i : ℝ) * σ := by
          have hcard : (Finset.univ.filter fun k : Fin n => k.1 < sCount i).card = sCount i := by
            have himg : Finset.univ.filter (fun k : Fin n => k.1 < sCount i) =
                Finset.univ.image (fun t : Fin (sCount i) => (⟨t.1, lt_of_lt_of_le t.2 (hsCount_le_n i)⟩ : Fin n)) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
              exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨t, ht⟩ => by rw [← ht]; exact t.2⟩
            rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
              Finset.card_fin]
          have hsub : ∀ k : Fin n, cap i k = 1 - if k.1 < sCount i then σ else 0 := by
            intro k; dsimp only [cap]; split_ifs <;> ring
          simp only [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.sum_filter, hcard]
        have hs_le : (sCount i : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hsCount_le i
        nlinarith [hσ0]
      have hfloor : ∑ k : Fin n, (cap i k / μ - 1) < ∑ k : Fin n, (Kcap i k : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
        intro k _
        exact Nat.sub_one_lt_floor _
      have hdiv_sum : ∑ k : Fin n, (cap i k / μ - 1) = (∑ k : Fin n, cap i k) / μ - n := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h_real : ((j * M : ℕ) : ℝ) < ∑ k : Fin n, (Kcap i k : ℝ) := by
        have h2 : ((j * M : ℕ) : ℝ) * μ = (j : ℝ) * ℓ := by
          push_cast; dsimp only [μ]; field_simp [hM_pos.ne']
        have h3 : ((j * M : ℕ) : ℝ) < ((n : ℝ) - ((d + 1 : ℕ) : ℝ) * σ) / μ - n := by
          rw [lt_sub_iff_add_lt, lt_div_iff₀ hμ_pos, add_mul, h2]
          calc (j : ℝ) * ℓ + (n : ℝ) * μ
              < ((n : ℝ) - ((d + 1 : ℕ) : ℝ) * σ - gap / 2) + gap / 2 :=
                add_lt_add_of_le_of_lt (by linarith [hℓ_gap]) hM_pack
            _ = (n : ℝ) - ((d + 1 : ℕ) : ℝ) * σ := by ring
        have h4 : ((n : ℝ) - ((d + 1 : ℕ) : ℝ) * σ) / μ - n ≤ ∑ k : Fin n, (cap i k / μ - 1) := by
          rw [hdiv_sum]
          gcongr
        linarith
      have h_nat_lt : j * M < ∑ k : Fin n, Kcap i k := by exact_mod_cast h_real
      exact h_nat_lt.le
    -- Recursive prefix sum of Kcap i to assign microchore index idx to a unique bin k with ≤ Kcap i k items
    let prefK : Fin j → ℕ → ℕ := fun i m_k => ∑ k : Fin n, if k.1 < m_k then Kcap i k else 0
    have hprefK_zero : ∀ i, prefK i 0 = 0 := fun i => by simp [prefK]
    have hprefK_succ : ∀ i (k : Fin n), prefK i (k.1 + 1) = prefK i k.1 + Kcap i k := by
      intro i k
      dsimp only [prefK]
      have hsplit : (fun x : Fin n => if x.1 < k.1 + 1 then Kcap i x else 0) =
          fun x : Fin n => (if x.1 < k.1 then Kcap i x else 0) + (if x = k then Kcap i k else 0) := by
        funext x
        by_cases hx : x.1 < k.1
        · have h1 : x.1 < k.1 + 1 := by omega
          have h2 : x ≠ k := fun h => by subst h; omega
          simp [hx, h1, h2]
        · by_cases hxk : x = k
          · subst hxk; simp
          · have h1 : ¬ (x.1 < k.1 + 1) := fun h => hxk (Fin.ext (by omega))
            simp [hx, h1, hxk]
      rw [hsplit, Finset.sum_add_distrib]
      simp
    have hprefK_n : ∀ i, prefK i n = ∑ k : Fin n, Kcap i k := fun i => by
      dsimp only [prefK]
      apply Finset.sum_congr rfl; intro k _; simp [k.2]
    have hprefK_mono : ∀ i {a b}, a ≤ b → prefK i a ≤ prefK i b := fun i _ _ hab => by
      dsimp only [prefK]
      apply Finset.sum_le_sum; intro k _
      split_ifs <;> omega
    let binOfMicro (i : Fin j) (idx : ℕ) : Fin n :=
      let S := Finset.univ.filter fun k : Fin n => idx < prefK i (k.1 + 1)
      if h : S.Nonempty then S.min' h else ⟨0, hn1⟩
    have hbinOfMicro_spec : ∀ (i : Fin j) (idx : ℕ), idx < prefK i n →
        let k := binOfMicro i idx
        prefK i k.1 ≤ idx ∧ idx < prefK i (k.1 + 1) := by
      intro i idx hlt
      let S := Finset.univ.filter fun k : Fin n => idx < prefK i (k.1 + 1)
      have hSne : S.Nonempty := by
        refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [Nat.sub_add_cancel hn1]
      have hk_eq : binOfMicro i idx = S.min' hSne := dite_eq_left_of_eq_true (eq_true hSne)
      rw [hk_eq]
      set k := S.min' hSne
      have hk_lt : idx < prefK i (k.1 + 1) := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      refine ⟨?_, hk_lt⟩
      by_cases hk0 : k.1 = 0
      · rw [hk0, hprefK_zero]; exact Nat.zero_le _
      · by_contra hlt_p
        push Not at hlt_p
        let kprev : Fin n := ⟨k.1 - 1, by omega⟩
        have hkprev_mem : kprev ∈ S := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have : kprev.1 + 1 = k.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
          rwa [this]
        have hle := S.min'_le kprev hkprev_mem
        have hle' : k.1 ≤ k.1 - 1 := hle
        exact absurd hle' (not_le_of_gt (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one))
    let P_pre : Fin j → Fin m_pre → Fin n := fun i e =>
      let r := e.1 / (M + 1)
      let t := e.1 % (M + 1)
      if t < M ∧ r ≤ i.1 then binOfMicro i (r * M + t)
      else if t = M ∧ r < d ∧ r ≤ i.1 then ⟨r, lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact e.2)) hjn⟩
      else if t = M ∧ d ≤ r ∧ r = i.1 then ⟨min (i.1 + 1) d,
        lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hd_lt_j hjn)⟩
      else ⟨0, hn1⟩
    let preLoad : Fin j → Fin n → ℝ := fun i k =>
      ∑ e ∈ Finset.univ.filter (fun e : Fin m_pre => P_pre i e = k), preCost i e
    have hpreLoad_nn : ∀ i k, 0 ≤ preLoad i k := fun i k =>
      Finset.sum_nonneg fun e _ => hpre_nn i e
    have hpreLoad_le : ∀ i k, preLoad i k ≤ 1 := by
      intro i k
      set E := Finset.univ.filter (fun e : Fin m_pre => P_pre i e = k)
      let E_sig := E.filter fun e => e.1 % (M + 1) = M
      let E_mic := E.filter fun e => e.1 % (M + 1) < M
      have hE_split : E = E_sig ∪ E_mic := by
        ext e
        simp only [E_sig, E_mic, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          have hm : e.1 % (M + 1) < M + 1 := Nat.mod_lt _ (by omega)
          by_cases hM : e.1 % (M + 1) = M
          · exact Or.inl ⟨he, hM⟩
          · exact Or.inr ⟨he, by omega⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      have hE_disj : Disjoint E_sig E_mic := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [E_sig, E_mic, Finset.mem_filter] at he1 he2
        omega
      have hsig_le : ∑ e ∈ E_sig, preCost i e ≤ if k.1 < sCount i then σ else 0 := by
        have hsig_prop : ∀ e ∈ E_sig, preCost i e ≠ 0 →
            ((e.1 / (M + 1) < d ∧ e.1 / (M + 1) ≤ i.1 ∧ k.1 = e.1 / (M + 1)) ∨
             (d ≤ e.1 / (M + 1) ∧ e.1 / (M + 1) = i.1 ∧ k.1 = d)) := by
          intro e he hnz
          simp only [E_sig, E, Finset.mem_filter, Finset.mem_univ, true_and] at he
          have hm := he.2
          have hP := he.1
          dsimp only [preCost] at hnz
          dsimp only [P_pre] at hP
          simp only [hm, lt_self_iff_false, false_and, ↓reduceIte, true_and] at hnz hP
          split_ifs at hnz with h1 h2 h3
          · simp only [h1, h2, and_self, ↓reduceIte] at hP
            exact Or.inl ⟨h1, h2, by rw [← hP]⟩
          · exact absurd rfl hnz
          · split_ifs at hP with ha hb
            · exact absurd ha.1 h1
            · have hk_eq : min (i.1 + 1) d = d := min_eq_right (by omega)
              have hk1 : k.1 = d := by rw [← hP]; exact hk_eq
              exact Or.inr ⟨Nat.le_of_not_lt h1, h3, hk1⟩
            · exact absurd ⟨Nat.le_of_not_lt h1, h3⟩ hb
          · exact absurd rfl hnz
        by_cases hk_s : k.1 < sCount i
        · simp only [hk_s, ↓reduceIte]
          have hsub : (E_sig.filter fun e => preCost i e ≠ 0).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro e₁ he₁ e₂ he₂
            simp only [Finset.mem_filter] at he₁ he₂
            rcases hsig_prop e₁ he₁.1 he₁.2 with ⟨hd1, _, hk1⟩ | ⟨_, hi1, hk1⟩ <;>
            rcases hsig_prop e₂ he₂.1 he₂.2 with ⟨hd2, _, hk2⟩ | ⟨_, hi2, hk2⟩
            · have hm1 := (Finset.mem_filter.mp he₁.1).2
              have hm2 := (Finset.mem_filter.mp he₂.1).2
              have hr : e₁.1 / (M + 1) = e₂.1 / (M + 1) := by omega
              exact Fin.ext (by
                rw [← Nat.div_add_mod e₁.1 (M + 1), ← Nat.div_add_mod e₂.1 (M + 1), hr, hm1, hm2])
            · omega
            · omega
            · have hm1 := (Finset.mem_filter.mp he₁.1).2
              have hm2 := (Finset.mem_filter.mp he₂.1).2
              have hr : e₁.1 / (M + 1) = e₂.1 / (M + 1) := by omega
              exact Fin.ext (by
                rw [← Nat.div_add_mod e₁.1 (M + 1), ← Nat.div_add_mod e₂.1 (M + 1), hr, hm1, hm2])
          have hnz_eq : ∑ e ∈ E_sig, preCost i e = ∑ e ∈ E_sig.filter (fun e => preCost i e ≠ 0), preCost i e := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro e _ he
            simp only [Finset.mem_filter, not_and, not_not] at he
            by_contra hnz
            exact absurd (he (by assumption)) hnz
          rw [hnz_eq]
          calc ∑ e ∈ E_sig.filter (fun e => preCost i e ≠ 0), preCost i e
              ≤ ∑ _ ∈ E_sig.filter (fun e => preCost i e ≠ 0), σ :=
                Finset.sum_le_sum fun e _ => hpre_sig i e
            _ = ((E_sig.filter (fun e => preCost i e ≠ 0)).card : ℝ) * σ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hσ0.le
            _ = σ := one_mul σ
        · simp only [hk_s, ↓reduceIte]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro e he
          by_contra hnz
          rcases hsig_prop e he hnz with ⟨hd, hi, hk⟩ | ⟨_, hi, hk⟩
          · dsimp only [sCount] at hk_s; omega
          · dsimp only [sCount] at hk_s
            have hle : d ≤ i.1 := by omega
            simp only [hle, ↓reduceIte] at hk_s
            omega
      have hmic_le : ∑ e ∈ E_mic, preCost i e ≤ cap i k := by
        let E_mic_nz := E_mic.filter fun e => preCost i e ≠ 0
        have hnz_eq : ∑ e ∈ E_mic, preCost i e = ∑ e ∈ E_mic_nz, preCost i e := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro e he1 he2
          simp only [Finset.mem_filter, not_and, not_not] at he2
          exact he2 he1
        have hcard_mic : E_mic_nz.card ≤ Kcap i k := by
          let f : Fin m_pre → ℕ := fun e => (e.1 / (M + 1)) * M + (e.1 % (M + 1))
          have hf_inj : ∀ e₁ ∈ E_mic_nz, ∀ e₂ ∈ E_mic_nz, f e₁ = f e₂ → e₁ = e₂ := by
            intro e₁ he₁ e₂ he₂ hf
            have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
            have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
            dsimp only [f] at hf
            have hq : e₁.1 / (M + 1) = e₂.1 / (M + 1) := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have : (e₁.1 / (M + 1)) * M + e₁.1 % (M + 1) < (e₂.1 / (M + 1)) * M := by
                  calc (e₁.1 / (M + 1)) * M + e₁.1 % (M + 1)
                      < (e₁.1 / (M + 1)) * M + M := Nat.add_lt_add_left hm1 _
                    _ = (e₁.1 / (M + 1) + 1) * M := by ring
                    _ ≤ (e₂.1 / (M + 1)) * M := Nat.mul_le_mul_right M hlt
                omega
              · have : (e₂.1 / (M + 1)) * M + e₂.1 % (M + 1) < (e₁.1 / (M + 1)) * M := by
                  calc (e₂.1 / (M + 1)) * M + e₂.1 % (M + 1)
                      < (e₂.1 / (M + 1)) * M + M := Nat.add_lt_add_left hm2 _
                    _ = (e₂.1 / (M + 1) + 1) * M := by ring
                    _ ≤ (e₁.1 / (M + 1)) * M := Nat.mul_le_mul_right M hlt
                omega
            have hr : e₁.1 % (M + 1) = e₂.1 % (M + 1) := by
              rw [hq] at hf
              exact Nat.add_left_cancel hf
            exact Fin.ext (by
              rw [← Nat.div_add_mod e₁.1 (M + 1), ← Nat.div_add_mod e₂.1 (M + 1), hq, hr])
          have himg_sub : E_mic_nz.image f ⊆ Finset.Ico (prefK i k.1) (prefK i (k.1 + 1)) := by
            intro idx hidx
            rcases Finset.mem_image.mp hidx with ⟨e, he, rfl⟩
            simp only [E_mic_nz, E_mic, E, Finset.mem_filter, Finset.mem_univ, true_and] at he
            have hm := he.1.2
            have hnz := he.2
            have hP := he.1.1
            have hri : e.1 / (M + 1) ≤ i.1 := by
              dsimp only [preCost] at hnz
              simp only [hm, ↓reduceIte] at hnz
              split_ifs at hnz with h1
              · exact h1
              · exact absurd rfl hnz
            have hidx_lt : f e < prefK i n := by
              have h1 : f e < (i.1 + 1) * M := by
                dsimp only [f]
                calc (e.1 / (M + 1)) * M + e.1 % (M + 1) < (e.1 / (M + 1)) * M + M := Nat.add_lt_add_left hm _
                  _ = (e.1 / (M + 1) + 1) * M := by ring
                  _ ≤ (i.1 + 1) * M := Nat.mul_le_mul_right M (Nat.succ_le_succ hri)
              have h2 : (i.1 + 1) * M ≤ j * M := Nat.mul_le_mul_right M i.2
              have h3 := hKcap_ge i
              rw [← hprefK_n i] at h3
              omega
            dsimp only [P_pre] at hP
            simp only [hm, hri, and_self, ↓reduceIte] at hP
            have hspec := hbinOfMicro_spec i (f e) hidx_lt
            rw [hP] at hspec
            exact Finset.mem_Ico.mpr hspec
          have h1 : E_mic_nz.card = (E_mic_nz.image f).card :=
            (Finset.card_image_of_injOn fun x hx y hy h => hf_inj x hx y hy h).symm
          have h2 : (E_mic_nz.image f).card ≤ (Finset.Ico (prefK i k.1) (prefK i (k.1 + 1))).card :=
            Finset.card_le_card himg_sub
          rw [Nat.card_Ico, hprefK_succ, Nat.add_sub_cancel_left] at h2
          omega
        rw [hnz_eq]
        calc ∑ e ∈ E_mic_nz, preCost i e
            ≤ ∑ _ ∈ E_mic_nz, μ := by
              apply Finset.sum_le_sum; intro e he
              have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              dsimp only [preCost]
              simp only [hm, ↓reduceIte]
              split_ifs <;> linarith [hμ_pos]
          _ = (E_mic_nz.card : ℝ) * μ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Kcap i k : ℝ) * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_mic) hμ_pos.le
          _ ≤ (cap i k / μ) * μ := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (by
              dsimp only [cap]; split_ifs <;> linarith [hσ1]) hμ_pos.le)) hμ_pos.le
          _ = cap i k := div_mul_cancel₀ _ hμ_pos.ne'
      calc preLoad i k = ∑ e ∈ E_sig ∪ E_mic, preCost i e := by rw [← hE_split]
        _ = ∑ e ∈ E_sig, preCost i e + ∑ e ∈ E_mic, preCost i e := Finset.sum_union hE_disj
        _ ≤ (if k.1 < sCount i then σ else 0) + cap i k := add_le_add hsig_le hmic_le
        _ = 1 := by dsimp only [cap]; split_ifs <;> ring
    let c : Valuation n m_tot := fun i e =>
      if he : e.1 < m_pre then
        if hi : i.1 < j then preCost ⟨i.1, hi⟩ ⟨e.1, he⟩
        else preCost ⟨0, hj1⟩ ⟨e.1, he⟩
      else
        let k_bin : Fin n := ⟨(e.1 - m_pre) / F, Nat.div_lt_of_lt_mul (by
          have he2 : e.1 < m_pre + n * F := e.2
          have := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt he) he2
          linarith)⟩
        if hi : i.1 < j then (1 - preLoad ⟨i.1, hi⟩ k_bin) / F
        else (1 - preLoad ⟨0, hj1⟩ k_bin) / F
    have hc_nn : ∀ i e, 0 ≤ c i e := by
      intro i e; dsimp only [c]
      split_ifs
      · exact hpre_nn _ _
      · exact hpre_nn _ _
      · exact div_nonneg (sub_nonneg.mpr (hpreLoad_le _ _)) hF_pos.le
      · exact div_nonneg (sub_nonneg.mpr (hpreLoad_le _ _)) hF_pos.le
    have hc_sig : ∀ (i : Fin j) (e : Fin m_tot), c (i.castLE hjn) e ≤ σ := by
      intro i e; dsimp only [c]
      have hi : (i.castLE hjn).1 < j := i.2
      split_ifs with he
      · exact hpre_sig _ _
      · have hkb_lt : (e.1 - m_pre) / F < n := Nat.div_lt_of_lt_mul (by
          have he2 : e.1 < m_pre + n * F := e.2
          have := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt he) he2
          linarith)
        have hrem_le1 : 1 - preLoad ⟨i.1, hi⟩ ⟨(e.1 - m_pre) / F, hkb_lt⟩ ≤ 1 := by
          linarith [hpreLoad_nn ⟨i.1, hi⟩ ⟨(e.1 - m_pre) / F, hkb_lt⟩]
        calc (1 - preLoad ⟨i.1, hi⟩ ⟨(e.1 - m_pre) / F, hkb_lt⟩) / F
            ≤ 1 / F := div_le_div_of_nonneg_right hrem_le1 hF_pos.le
          _ ≤ σ := hFσ
    have hc_mms : ∀ i : Fin n, choresMMS c i = 1 := by
      intro i
      let i' : Fin j := if hi : i.1 < j then ⟨i.1, hi⟩ else ⟨0, hj1⟩
      let P : Allocation n m_tot := fun e =>
        if he : e.1 < m_pre then P_pre i' ⟨e.1, he⟩
        else ⟨(e.1 - m_pre) / F, Nat.div_lt_of_lt_mul (by
          have he2 : e.1 < m_pre + n * F := e.2
          have := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt he) he2
          linarith)⟩
      refine (equipartition_mms c i P 1 ?_).2
      intro k
      unfold bundleValue bundle
      let B_pre := Finset.univ.filter fun e : Fin m_tot => P e = k ∧ e.1 < m_pre
      let B_fill := Finset.univ.filter fun e : Fin m_tot => P e = k ∧ m_pre ≤ e.1
      have hB_split : Finset.univ.filter (fun e : Fin m_tot => P e = k) = B_pre ∪ B_fill := by
        ext e; simp only [B_pre, B_fill, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; by_cases he : e.1 < m_pre; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hB_disj : Disjoint B_pre B_fill := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [B_pre, B_fill, Finset.mem_filter] at h1 h2; omega
      have hsum_pre : ∑ e ∈ B_pre, c i e = preLoad i' k := by
        have himg : B_pre = (Finset.univ.filter fun e : Fin m_pre => P_pre i' e = k).image
            (fun e => (⟨e.1, Nat.lt_of_lt_of_le e.2 (Nat.le_add_right _ _)⟩ : Fin m_tot)) := by
          ext e; simp only [B_pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          constructor
          · rintro ⟨hP, he⟩; exact ⟨⟨e.1, he⟩, by dsimp only [P] at hP; simp only [he, ↓reduceDIte] at hP; exact hP, rfl⟩
          · rintro ⟨e', hP, heq⟩
            have he : e.1 < m_pre := by rw [← heq]; exact e'.2
            have he' : (⟨e.1, he⟩ : Fin m_pre) = e' := Fin.ext heq.symm
            refine ⟨?_, he⟩
            dsimp only [P]; simp only [he, ↓reduceDIte, he']; exact hP
        rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using h))]
        apply Finset.sum_congr rfl; intro e _
        dsimp only [c, i']; simp only [e.2, ↓reduceDIte]
        split_ifs with hi <;> rfl
      have hsum_fill : ∑ e ∈ B_fill, c i e = 1 - preLoad i' k := by
        have hf_lt : ∀ f : Fin F, m_pre + k.1 * F + f.1 < m_tot := fun f => by
          calc m_pre + k.1 * F + f.1 < m_pre + k.1 * F + F := Nat.add_lt_add_left f.2 _
            _ = m_pre + (k.1 + 1) * F := by ring
            _ ≤ m_pre + n * F := Nat.add_le_add_left (Nat.mul_le_mul_right F (by omega)) _
        have himg : B_fill = Finset.univ.image (fun f : Fin F =>
            (⟨m_pre + k.1 * F + f.1, hf_lt f⟩ : Fin m_tot)) := by
          ext e; simp only [B_fill, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          constructor
          · rintro ⟨hP, he⟩
            have hnlt : ¬ (e.1 < m_pre) := by omega
            dsimp only [P] at hP; simp only [hnlt, ↓reduceDIte] at hP
            refine ⟨⟨(e.1 - m_pre) % F, Nat.mod_lt _ (by omega)⟩, ?_⟩
            have hk_eq : (e.1 - m_pre) / F = k.1 := by simpa [Fin.ext_iff] using hP
            dsimp only
            calc m_pre + k.1 * F + (e.1 - m_pre) % F
                = m_pre + (F * ((e.1 - m_pre) / F) + (e.1 - m_pre) % F) := by rw [hk_eq, mul_comm, add_assoc]
              _ = m_pre + (e.1 - m_pre) := by rw [Nat.div_add_mod]
              _ = e.1 := Nat.add_sub_of_le he
          · rintro ⟨f, hf⟩
            have hmp : m_pre ≤ e.1 := by rw [← hf]; omega
            refine ⟨?_, hmp⟩
            have hnlt : ¬ (e.1 < m_pre) := by omega
            dsimp only [P]; simp only [hnlt, ↓reduceDIte]
            have hadd : e.1 - m_pre = f.1 + k.1 * F := by rw [← hf]; omega
            rw [hadd, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt f.2, zero_add]
        rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simp at h; omega))]
        have hterm : ∀ f : Fin F, c i ⟨m_pre + k.1 * F + f.1, hf_lt f⟩ = (1 - preLoad i' k) / F := by
          intro f
          have hnlt : ¬ (m_pre + k.1 * F + f.1 < m_pre) := by omega
          dsimp only [c, i']; simp only [hnlt, ↓reduceDIte]
          have hbin_lt : (m_pre + k.1 * F + f.1 - m_pre) / F < n := by
            have hadd : m_pre + k.1 * F + f.1 - m_pre = f.1 + k.1 * F := by omega
            rw [hadd, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt f.2, zero_add]
            exact k.2
          have hbin : (⟨(m_pre + k.1 * F + f.1 - m_pre) / F, hbin_lt⟩ : Fin n) = k := by
            ext; simp only
            have hadd : m_pre + k.1 * F + f.1 - m_pre = f.1 + k.1 * F := by omega
            rw [hadd, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt f.2, zero_add]
          split_ifs with hi <;> simp [hbin]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hF_pos.ne']
      rw [hB_split, Finset.sum_union hB_disj, hsum_pre, hsum_fill]
      ring
    -- Track the algorithm across the j rounds on c_norm i e = c (i.castLE hjn) e:
    let c_norm : Fin j → Fin m_tot → ℝ := fun i e => c (i.castLE hjn) e / choresMMS c (i.castLE hjn)
    have hc_norm_eq : ∀ (i : Fin j) (e : Fin m_tot), c_norm i e = c (i.castLE hjn) e := by
      intro i e; dsimp only [c_norm]; rw [hc_mms, div_one]
    have hround_step : ∀ (r : ℕ) (hr : r ≤ j),
        if hne : r < j then
          ∃ loads' : Fin j → ℝ,
            (∀ h : Fin j, r ≤ h.1 → loads' h = 0) ∧
            choreStateAt n j m_tot hjn b c_norm (r * (M + 1)) (by
              calc r * (M + 1) ≤ j * (M + 1) := Nat.mul_le_mul_right (M + 1) hr
                _ = m_pre := rfl
                _ ≤ m_tot := Nat.le_add_right _ _) =
              some ⟨loads', Finset.univ.filter (fun h : Fin j => r ≤ h.1), d - min r d⟩
        else
          choreStateAt n j m_tot hjn b c_norm (r * (M + 1)) (by
            calc r * (M + 1) ≤ j * (M + 1) := Nat.mul_le_mul_right (M + 1) hr
              _ = m_pre := rfl
              _ ≤ m_tot := Nat.le_add_right _ _) = none := by
      intro r hr
      induction r with
      | zero =>
        simp only [zero_mul, choreStateAt]
        have h0j : 0 < j := hj1
        simp only [h0j, ↓reduceDIte]
        refine ⟨0, fun _ _ => rfl, ?_⟩
        congr 2
        · ext h; simp
        · simp [hd_eq]
      | succ r ih =>
        have hr_lt : r < j := by omega
        have ihr := ih (Nat.le_of_lt hr_lt)
        simp only [hr_lt, ↓reduceDIte] at ihr
        rcases ihr with ⟨loads0, hloads0, hst0⟩
        have hmicro : ∀ (t : ℕ) (ht : t ≤ M),
            choreStateAt n j m_tot hjn b c_norm (r * (M + 1) + t) (by
              calc r * (M + 1) + t ≤ r * (M + 1) + M := Nat.add_le_add_left ht _
                _ ≤ (r + 1) * (M + 1) := by ring_nf; omega
                _ ≤ j * (M + 1) := Nat.mul_le_mul_right _ hr
                _ ≤ m_tot := Nat.le_add_right _ _) =
            some ⟨Function.update loads0 ⟨r, hr_lt⟩ ((t : ℝ) * μ),
              Finset.univ.filter (fun h : Fin j => r ≤ h.1), d - min r d⟩ := by
          intro t ht
          induction t with
          | zero =>
            have hupd0 : Function.update loads0 ⟨r, hr_lt⟩ ((0 : ℕ) * μ) = loads0 := by
              rw [Nat.cast_zero, zero_mul, Function.update_eq_self_iff]
              exact (hloads0 ⟨r, hr_lt⟩ (le_refl _)).symm
            have hzero_eq : r * (M + 1) + 0 = r * (M + 1) := Nat.add_zero _
            have hrm_le : r * (M + 1) ≤ m_tot :=
              Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hr_lt)) (Nat.le_add_right _ _)
            rw [choreStateAt_eq_of_eq hjn b c_norm hzero_eq _ hrm_le, hst0, hupd0]
          | succ t iht =>
            have ht_le : t ≤ M := Nat.le_of_lt ht
            have iht_res := iht ht_le
            have hle_m : r * (M + 1) + t + 1 ≤ m_tot := by
              calc r * (M + 1) + t + 1 ≤ r * (M + 1) + M := by omega
                _ ≤ (r + 1) * (M + 1) := by ring_nf; omega
                _ ≤ j * (M + 1) := Nat.mul_le_mul_right _ hr
                _ ≤ m_tot := Nat.le_add_right _ _
            have hsucc_eq : r * (M + 1) + (t + 1) = (r * (M + 1) + t) + 1 := by ring
            rw [choreStateAt_eq_of_eq hjn b c_norm hsucc_eq _ hle_m, choreStateAt_succ, iht_res]
            dsimp only [choreRemovalStep]
            set act_r : Finset (Fin j) := Finset.univ.filter fun h : Fin j => r ≤ h.1
            have hr_act : (⟨r, hr_lt⟩ : Fin j) ∈ act_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩
            have hact_ne : act_r.Nonempty := ⟨⟨r, hr_lt⟩, hr_act⟩
            have he_pre : r * (M + 1) + t < m_pre := by
              calc r * (M + 1) + t < (r + 1) * (M + 1) := by ring_nf; omega
                _ ≤ j * (M + 1) := Nat.mul_le_mul_right _ hr
            have hcost_eq : ∀ h ∈ act_r, c_norm h ⟨r * (M + 1) + t, by omega⟩ = μ := by
              intro h hh
              rw [hc_norm_eq]
              dsimp only [c]
              have hi_lt : (h.castLE hjn).1 < j := h.2
              simp only [he_pre, ↓reduceDIte, hi_lt]
              dsimp only [preCost]
              have hdiv : (r * (M + 1) + t) / (M + 1) = r := by
                rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
              have hmod : (r * (M + 1) + t) % (M + 1) = t := by
                rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              have hr_le_h : r ≤ (h.castLE hjn).1 := (Finset.mem_filter.mp hh).2
              have ht_lt : t < M := ht
              simp only [hdiv, hmod, ht_lt, ↓reduceIte, hr_le_h]
            have hpick_r : ∀ (s : Finset (Fin j)) (hs : s.Nonempty) (hrs : (⟨r, hr_lt⟩ : Fin j) ∈ s)
                (hsub : s ⊆ act_r),
                cheapestActive s hs (fun h => c_norm h ⟨r * (M + 1) + t, by omega⟩) = ⟨r, hr_lt⟩ := by
              intro s hs hrs hsub
              apply cheapestActive_min' s hs _ hrs
              · intro g hg; rw [hcost_eq _ (hsub hrs), hcost_eq g (hsub hg)]
              · intro g hg _; exact Fin.mk_le_mk.mpr (Finset.mem_filter.mp (hsub hg)).2
            have hupd_eq : Function.update (Function.update loads0 ⟨r, hr_lt⟩ ((t : ℝ) * μ))
                ⟨r, hr_lt⟩ ((t : ℝ) * μ + μ) =
                Function.update loads0 ⟨r, hr_lt⟩ (((t + 1 : ℕ) : ℝ) * μ) := by
              rw [Function.update_idem]; congr 1; push_cast; ring
            have hfit_r : (t : ℝ) * μ + μ ≤ b := by
              have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast ht
              have h1 : (t : ℝ) * μ + μ = ((t + 1 : ℕ) : ℝ) * μ := by push_cast; ring
              have h2 : ((t + 1 : ℕ) : ℝ) * μ ≤ (M : ℝ) * μ := mul_le_mul_of_nonneg_right ht1_le hμ_pos.le
              have h3 : (M : ℝ) * μ = ℓ := by dsimp only [μ]; field_simp [hM_pos.ne']
              linarith
            simp only [hact_ne, ↓reduceDIte]
            by_cases houts : 0 < d - min r d
            · simp only [houts, ↓reduceDIte, hpick_r act_r hact_ne hr_act (Finset.Subset.refl _),
                Function.update_self, hcost_eq ⟨r, hr_lt⟩ hr_act, hfit_r, ↓reduceIte, hupd_eq]
            · simp only [houts, ↓reduceDIte]
              have hact'_eq : (act_r.filter fun h =>
                  Function.update loads0 ⟨r, hr_lt⟩ ((t : ℝ) * μ) h + c_norm h ⟨r * (M + 1) + t, by omega⟩ ≤ b) = act_r := by
                ext h; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hh
                rw [hcost_eq h hh]
                by_cases hhr : h = ⟨r, hr_lt⟩
                · subst hhr; simp [Function.update_self, hfit_r]
                · rw [Function.update_of_ne hhr, hloads0 h (Finset.mem_filter.mp hh).2, zero_add]
                  have h1_le : (1 : ℝ) ≤ M := by exact_mod_cast hM1
                  have hμ_le_ℓ : μ ≤ ℓ := by
                    calc μ = 1 * μ := (one_mul _).symm
                      _ ≤ M * μ := mul_le_mul_of_nonneg_right h1_le hμ_pos.le
                      _ = ℓ := by dsimp only [μ]; field_simp [hM_pos.ne']
                  linarith
              have hact'_ne : (act_r.filter fun h =>
                  Function.update loads0 ⟨r, hr_lt⟩ ((t : ℝ) * μ) h + c_norm h ⟨r * (M + 1) + t, by omega⟩ ≤ b).Nonempty := by
                rw [hact'_eq]; exact hact_ne
              simp only [hact'_ne, ↓reduceDIte,
                hpick_r _ hact'_ne (by rw [hact'_eq]; exact hr_act) (Finset.filter_subset _ _),
                Function.update_self, hcost_eq ⟨r, hr_lt⟩ hr_act, hupd_eq]
              have hd0 : d - min r d = 0 := by
                have hle : d ≤ r := by
                  by_contra hlt
                  have hlt' : r < d := Nat.lt_of_not_le hlt
                  have hpos : 0 < d - min r d := by
                    rw [min_eq_left hlt'.le]
                    exact Nat.sub_pos_of_lt hlt'
                  exact houts hpos
                rw [min_eq_right hle, Nat.sub_self]
              rw [Option.some.injEq, ChoreState.mk.injEq]
              exact ⟨rfl, hact'_eq, hd0.symm⟩
        -- Now step t = M -> (r + 1) * (M + 1)
        have hm_res := hmicro M (le_refl M)
        have hMμ : (M : ℝ) * μ = ℓ := by dsimp only [μ]; field_simp [hM_pos.ne']
        have hsucc_eq : (r + 1) * (M + 1) = (r * (M + 1) + M) + 1 := by ring
        have hle_m : (r + 1) * (M + 1) ≤ m_tot := by
          calc (r + 1) * (M + 1) ≤ j * (M + 1) := Nat.mul_le_mul_right _ hr
            _ ≤ m_tot := Nat.le_add_right _ _
        have he_pre : r * (M + 1) + M < m_pre := by
          calc r * (M + 1) + M < r * (M + 1) + (M + 1) := Nat.add_lt_add_left (Nat.lt_succ_self M) _
            _ = (r + 1) * (M + 1) := by ring
            _ ≤ j * (M + 1) := Nat.mul_le_mul_right _ hr
        have hdiv : (r * (M + 1) + M) / (M + 1) = r := by
          rw [add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos M), Nat.div_eq_of_lt (Nat.lt_succ_self M), zero_add]
        have hmod : (r * (M + 1) + M) % (M + 1) = M := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self M)]
        set act_r : Finset (Fin j) := Finset.univ.filter fun h : Fin j => r ≤ h.1
        have hr_act : (⟨r, hr_lt⟩ : Fin j) ∈ act_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩
        have hact_ne : act_r.Nonempty := ⟨⟨r, hr_lt⟩, hr_act⟩
        have hover : ¬ (ℓ + σ ≤ b) := by linarith
        have hact_next : act_r.erase ⟨r, hr_lt⟩ = Finset.univ.filter (fun h : Fin j => r + 1 ≤ h.1) := by
          ext h; dsimp only [act_r]
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
          exact ⟨fun ⟨h1, h2⟩ => Nat.lt_of_le_of_ne h2 (Ne.symm h1), fun h1 => ⟨ne_of_gt h1, Nat.le_of_lt h1⟩⟩
        by_cases hrd : r < d
        · have hr1_lt : r + 1 < j := by omega
          simp only [hr1_lt, ↓reduceDIte]
          refine ⟨Function.update loads0 ⟨r, hr_lt⟩ ℓ, fun h hh => ?_, ?_⟩
          · have hne : h ≠ ⟨r, hr_lt⟩ := fun heq => by
              have h1 : h.1 = r := congrArg Fin.val heq
              exact absurd (h1 ▸ hh) (Nat.not_succ_le_self r)
            rw [Function.update_of_ne hne, hloads0 h (Nat.le_of_succ_le hh)]
          · rw [choreStateAt_eq_of_eq hjn b c_norm hsucc_eq hle_m (hsucc_eq ▸ hle_m), choreStateAt_succ, hm_res]
            dsimp only [choreRemovalStep]
            have houts : 0 < d - min r d := by rw [min_eq_left hrd.le]; exact Nat.sub_pos_of_lt hrd
            have hcost_eq : ∀ h ∈ act_r, c_norm h ⟨r * (M + 1) + M, by omega⟩ = σ := by
              intro h hh; rw [hc_norm_eq]; dsimp only [c]
              have hi_lt : (h.castLE hjn).1 < j := h.2
              simp only [he_pre, ↓reduceDIte, hi_lt]
              dsimp only [preCost]; simp [hdiv, hmod, hrd, (Finset.mem_filter.mp hh).2]
            have hpick : cheapestActive act_r hact_ne (fun h => c_norm h ⟨r * (M + 1) + M, by omega⟩) = ⟨r, hr_lt⟩ := by
              apply cheapestActive_min' act_r hact_ne _ hr_act
              · intro g hg; rw [hcost_eq _ hr_act, hcost_eq g hg]
              · intro g hg _; exact Fin.mk_le_mk.mpr (Finset.mem_filter.mp hg).2
            have hlt_n : n - (d - min r d) < n := by
              rw [min_eq_left hrd.le]
              exact Nat.sub_lt hn1 (Nat.sub_pos_of_lt hrd)
            have houts_eq : d - min r d - 1 = d - min (r + 1) d := by
              rw [min_eq_left hrd.le, min_eq_left hrd]; omega
            simp only [hact_ne, ↓reduceDIte, houts, hpick, Function.update_self, hMμ,
              hcost_eq ⟨r, hr_lt⟩ hr_act, hover, ↓reduceIte]
            rw [hact_next]
            have hrem_ne' : (Finset.univ.filter (fun h : Fin j => r + 1 ≤ h.1)).Nonempty :=
              ⟨⟨r + 1, hr1_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩⟩
            simp only [hrem_ne', ↓reduceIte, hlt_n, ↓reduceDIte, houts_eq]
        · have hrd_ge : d ≤ r := by omega
          have houts0 : ¬ (0 < d - min r d) := by rw [min_eq_right hrd_ge]; omega
          have hcost_r : c_norm ⟨r, hr_lt⟩ ⟨r * (M + 1) + M, by omega⟩ = σ := by
            rw [hc_norm_eq]; dsimp only [c]
            have hr_lt' : ((⟨r, hr_lt⟩ : Fin j).castLE hjn).1 < j := hr_lt
            simp only [he_pre, ↓reduceDIte, hr_lt']
            dsimp only [preCost]; simp [hdiv, hmod, hrd]
          have hcost_gt : ∀ h : Fin j, r + 1 ≤ h.1 → c_norm h ⟨r * (M + 1) + M, by omega⟩ = 0 := by
            intro h hh; rw [hc_norm_eq]; dsimp only [c]
            have hi_lt : (h.castLE hjn).1 < j := h.2
            simp only [he_pre, ↓reduceDIte, hi_lt]
            dsimp only [preCost]
            have hne : r ≠ h.1 := by omega
            simp [hdiv, hmod, hrd, hne]
          have hact'_eq : (act_r.filter fun h =>
              Function.update loads0 ⟨r, hr_lt⟩ ((M : ℝ) * μ) h + c_norm h ⟨r * (M + 1) + M, by omega⟩ ≤ b) =
              Finset.univ.filter (fun h : Fin j => r + 1 ≤ h.1) := by
            ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, act_r]
            constructor
            · rintro ⟨hrh, hfit⟩
              by_cases heq : h = ⟨r, hr_lt⟩
              · subst heq; simp only [Function.update_self, hMμ, hcost_r] at hfit; exact absurd hfit hover
              · have : h.1 ≠ r := fun hh => heq (Fin.ext hh)
                omega
            · intro hrh
              have hne : h ≠ ⟨r, hr_lt⟩ := fun heq => by
                have h1 : h.1 = r := congrArg Fin.val heq
                exact absurd (h1 ▸ hrh) (Nat.not_succ_le_self r)
              refine ⟨Nat.le_of_succ_le hrh, ?_⟩
              rw [Function.update_of_ne hne, hloads0 h (Nat.le_of_succ_le hrh), hcost_gt h hrh, add_zero]
              linarith [hb_ge_sig, hσ0]
          by_cases hr1_lt : r + 1 < j
          · simp only [hr1_lt, ↓reduceDIte]
            have hact'_ne : (act_r.filter fun h =>
                Function.update loads0 ⟨r, hr_lt⟩ ((M : ℝ) * μ) h + c_norm h ⟨r * (M + 1) + M, by omega⟩ ≤ b).Nonempty := by
              rw [hact'_eq]; exact ⟨⟨r + 1, hr1_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩⟩
            set i' := cheapestActive _ hact'_ne (fun h => c_norm h ⟨r * (M + 1) + M, by omega⟩)
            have hi'_mem : i' ∈ Finset.univ.filter (fun h : Fin j => r + 1 ≤ h.1) := by
              rw [← hact'_eq]; exact cheapestActive_mem _ hact'_ne _
            have hi'_r : r + 1 ≤ i'.1 := (Finset.mem_filter.mp hi'_mem).2
            refine ⟨Function.update (Function.update loads0 ⟨r, hr_lt⟩ ((M : ℝ) * μ)) i'
                (Function.update loads0 ⟨r, hr_lt⟩ ((M : ℝ) * μ) i' + c_norm i' ⟨r * (M + 1) + M, by omega⟩),
              fun h hh => ?_, ?_⟩
            · by_cases hhi' : h = i'
              · subst hhi'
                have hne : i' ≠ ⟨r, hr_lt⟩ := fun heq => by
                  have h1 : i'.1 = r := congrArg Fin.val heq
                  exact absurd (h1 ▸ hi'_r) (Nat.not_succ_le_self r)
                rw [Function.update_self, Function.update_of_ne hne, hloads0 i' (Nat.le_of_succ_le hi'_r), hcost_gt i' hi'_r, add_zero]
              · have hne : h ≠ ⟨r, hr_lt⟩ := fun heq => by
                  have h1 : h.1 = r := congrArg Fin.val heq
                  exact absurd (h1 ▸ hh) (Nat.not_succ_le_self r)
                rw [Function.update_of_ne hhi', Function.update_of_ne hne, hloads0 h (Nat.le_of_succ_le hh)]
            · rw [choreStateAt_eq_of_eq hjn b c_norm hsucc_eq hle_m (hsucc_eq ▸ hle_m), choreStateAt_succ, hm_res]
              dsimp only [choreRemovalStep]
              simp only [hact_ne, ↓reduceDIte, houts0, hact'_ne]
              have hd0 : d - min (r + 1) d = 0 := by rw [min_eq_right (by omega : d ≤ r + 1)]; omega
              rw [Option.some.injEq, ChoreState.mk.injEq]
              exact ⟨rfl, hact'_eq, hd0.symm⟩
          · have hr1_eq : r + 1 = j := by omega
            have hnot : ¬ (r + 1 < j) := by omega
            simp only [hnot, ↓reduceDIte]
            have hact'_empty : ¬ (act_r.filter fun h =>
                Function.update loads0 ⟨r, hr_lt⟩ ((M : ℝ) * μ) h + c_norm h ⟨r * (M + 1) + M, by omega⟩ ≤ b).Nonempty := by
              rw [hact'_eq, Finset.not_nonempty_iff_eq_empty]
              ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              omega
            rw [choreStateAt_eq_of_eq hjn b c_norm hsucc_eq hle_m (hsucc_eq ▸ hle_m), choreStateAt_succ, hm_res]
            dsimp only [choreRemovalStep]
            simp [hact_ne, houts0, hact'_empty]
    have hnone_pre : choreStateAt n j m_tot hjn b c_norm m_pre (Nat.le_add_right _ _) = none := by
      have hr := hround_step j (le_refl j)
      simp only [lt_self_iff_false, ↓reduceDIte] at hr
      exact hr
    have hnone_tot : choreStateAt n j m_tot hjn b c_norm m_tot (le_refl _) = none :=
      choreStateAt_none_mono hjn b c_norm (Nat.le_add_right _ _) (le_refl _) (Nat.le_add_right _ _) hnone_pre
    refine ⟨m_tot, c, hc_nn, hc_mms, hc_sig, ?_⟩
    unfold runChoreRemoval
    rw [show (choreStateAt n j m_tot hjn b (fun i e => c (i.castLE hjn) e / choresMMS c (i.castLE hjn)) m_tot (le_refl _)).isSome = false by
      rw [hnone_tot]; rfl]
    rfl

end ChoreRemoval

end OnlineMMS
