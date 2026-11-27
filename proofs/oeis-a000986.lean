import OMAStatements.S_oeis_a000986
import Mathlib


/-!
Infrastructure for A000986: counting symmetric 0/1 matrices with a prescribed row-sum vector.
-/

namespace A986

open Finset

/-- Row sum of a 0/1 matrix, entries read as natural numbers. -/
def rs {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) (i : Fin n) : ℕ := ∑ j, (M i j : ℕ)

/-- Number of symmetric 0/1 matrices with row-sum vector `d`. -/
def cnt (n : ℕ) (d : Fin n → ℕ) : ℕ :=
  #{M : Matrix (Fin n) (Fin n) (Fin 2) | M.IsSymm ∧ ∀ i, rs M i = d i}

/-- Reindexing rows and columns by a permutation does not change the count. -/
theorem rs_submatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) (Fin 2))
    (i : Fin n) : rs (M.submatrix σ σ) i = rs M (σ i) := by
  unfold rs
  simp only [Matrix.submatrix_apply]
  exact Equiv.sum_comp σ (fun j => (M (σ i) j : ℕ))

/-- Reindexing rows and columns by a permutation does not change the count. -/
theorem cnt_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℕ) :
    cnt n (d ∘ σ) = cnt n d := by
  let e : Matrix (Fin n) (Fin n) (Fin 2) ≃ Matrix (Fin n) (Fin n) (Fin 2) :=
    { toFun := fun M => M.submatrix σ σ
      invFun := fun M => M.submatrix σ.symm σ.symm
      left_inv := by intro M; ext i j; simp
      right_inv := by intro M; ext i j; simp }
  unfold cnt
  symm
  apply Finset.card_equiv e
  intro M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, hr⟩
    refine ⟨hs.submatrix σ, fun i => ?_⟩
    show rs (M.submatrix σ σ) i = d (σ i)
    rw [rs_submatrix, hr]
  · rintro ⟨hs, hr⟩
    refine ⟨?_, fun i => ?_⟩
    · have := hs.submatrix σ.symm
      simpa [e] using this
    · have := hr (σ.symm i)
      change rs (M.submatrix σ σ) (σ.symm i) = d (σ (σ.symm i)) at this
      rw [rs_submatrix] at this
      simpa using this

/-! ### Splitting off the last row and column -/

section Split
variable {n : ℕ}

def top (M : Matrix (Fin (n+1)) (Fin (n+1)) (Fin 2)) : Matrix (Fin n) (Fin n) (Fin 2) :=
  M.submatrix Fin.castSucc Fin.castSucc

def col (M : Matrix (Fin (n+1)) (Fin (n+1)) (Fin 2)) : Fin n → Fin 2 :=
  fun i => M i.castSucc (Fin.last n)

def cor (M : Matrix (Fin (n+1)) (Fin (n+1)) (Fin 2)) : Fin 2 := M (Fin.last n) (Fin.last n)

def glue (T : Matrix (Fin n) (Fin n) (Fin 2)) (x : Fin n → Fin 2) (e : Fin 2) :
    Matrix (Fin (n+1)) (Fin (n+1)) (Fin 2) :=
  fun i j => Fin.lastCases (Fin.lastCases e (fun j' => x j') j)
    (fun i' => Fin.lastCases (x i') (fun j' => T i' j') j) i

@[simp] theorem glue_cc (T : Matrix (Fin n) (Fin n) (Fin 2)) x e (i j : Fin n) :
    glue T x e i.castSucc j.castSucc = T i j := by simp [glue]
@[simp] theorem glue_cl (T : Matrix (Fin n) (Fin n) (Fin 2)) x e (i : Fin n) :
    glue T x e i.castSucc (Fin.last n) = x i := by simp [glue]
@[simp] theorem glue_lc (T : Matrix (Fin n) (Fin n) (Fin 2)) x e (j : Fin n) :
    glue T x e (Fin.last n) j.castSucc = x j := by simp [glue]
@[simp] theorem glue_ll (T : Matrix (Fin n) (Fin n) (Fin 2)) x e :
    glue T x e (Fin.last n) (Fin.last n) = e := by simp [glue]

theorem glue_isSymm {T : Matrix (Fin n) (Fin n) (Fin 2)} (hT : T.IsSymm) x e :
    (glue T x e).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [hT.apply]

theorem rs_castSucc (M : Matrix (Fin (n+1)) (Fin (n+1)) (Fin 2)) (i : Fin n) :
    rs M i.castSucc = rs (top M) i + (col M i : ℕ) := by
  unfold rs; rw [Fin.sum_univ_castSucc]; rfl

theorem rs_last {M : Matrix (Fin (n+1)) (Fin (n+1)) (Fin 2)} (hM : M.IsSymm) :
    rs M (Fin.last n) = (∑ i, (col M i : ℕ)) + (cor M : ℕ) := by
  unfold rs; rw [Fin.sum_univ_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [col]
  rw [hM.apply]

theorem glue_top {M : Matrix (Fin (n+1)) (Fin (n+1)) (Fin 2)} (hM : M.IsSymm) :
    glue (top M) (col M) (cor M) = M := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [top, col, cor, hM.apply]

theorem top_glue (T : Matrix (Fin n) (Fin n) (Fin 2)) x e : top (glue T x e) = T := by
  ext i j; simp [top]
theorem col_glue (T : Matrix (Fin n) (Fin n) (Fin 2)) x e : col (glue T x e) = x := by
  ext i; simp [col]
theorem cor_glue (T : Matrix (Fin n) (Fin n) (Fin 2)) x e : cor (glue T x e) = e := by
  simp [cor]

end Split

/-- Deleting the last row and column: the count at size `n+1` as a sum over the new column `x`
and corner `e`. -/
theorem cnt_succ {n : ℕ} (d : Fin (n+1) → ℕ) :
    cnt (n+1) d = ∑ x : Fin n → Fin 2, ∑ e : Fin 2,
      if (∑ i, (x i : ℕ)) + (e : ℕ) = d (Fin.last n) then
        #{T : Matrix (Fin n) (Fin n) (Fin 2) | T.IsSymm ∧ ∀ i, rs T i + (x i : ℕ) = d i.castSucc}
      else 0 := by
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun M => (col M, cor M)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.filter_filter]
  split_ifs with h
  · apply Finset.card_nbij' (fun M => top M) (fun T => glue T x e)
    · intro M hM
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Prod.mk.injEq] at hM ⊢
      obtain ⟨⟨hs, hr⟩, hc, he⟩ := hM
      refine ⟨hs.submatrix _, fun i => ?_⟩
      rw [← hr i.castSucc, rs_castSucc, hc]
    · intro T hT
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Prod.mk.injEq] at hT ⊢
      obtain ⟨hs, hr⟩ := hT
      refine ⟨⟨glue_isSymm hs x e, fun i => ?_⟩, col_glue T x e, cor_glue T x e⟩
      cases i using Fin.lastCases with
      | last => rw [rs_last (glue_isSymm hs x e), col_glue, cor_glue, h]
      | cast i => rw [rs_castSucc, top_glue, col_glue, hr i]
    · intro M hM
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Prod.mk.injEq] at hM
      obtain ⟨⟨hs, _⟩, hc, he⟩ := hM
      simp only
      rw [← hc, ← he, glue_top hs]
    · intro T _
      simp only [top_glue]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _ hM
    obtain ⟨⟨hs, hr⟩, hce⟩ := hM
    simp only [Prod.mk.injEq] at hce
    apply h
    rw [← hr (Fin.last n), rs_last hs, hce.1, hce.2]

/-- Permutations act transitively on subsets of a given size. -/
theorem exists_perm_image {n k : ℕ} (s t : Finset (Fin n)) (hs : s.card = k) (ht : t.card = k) :
    ∃ σ : Equiv.Perm (Fin n), s.image σ = t := by
  have := Set.powersetCard.isPretransitive (α := Fin n) (n := k)
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n))
    (Set.powersetCard.ofCard hs) (Set.powersetCard.ofCard ht)
  refine ⟨σ, ?_⟩
  have h := congrArg (fun u : Set.powersetCard (Fin n) k => (u : Finset (Fin n))) hσ
  simp only [Set.powersetCard.coe_smul] at h
  rw [Finset.smul_finset_def] at h
  simpa [Equiv.Perm.smul_def] using h

/-- A 0/1 vector with entry sum 1 is a single 1. -/
theorem sum_eq_one_iff {n : ℕ} (x : Fin n → Fin 2) :
    (∑ i, (x i : ℕ)) = 1 ↔ ∃ j, x = Pi.single j 1 := by
  constructor
  · intro h
    have hex : ∃ j, x j = 1 := by
      by_contra hne
      push Not at hne
      have : ∀ i, (x i : ℕ) = 0 := fun i => by
        have := hne i; omega
      simp [this] at h
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, funext fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [hj]
    · rw [Pi.single_eq_of_ne hij]
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => (x i : ℕ)) (Finset.mem_univ j)
      have hle : (x i : ℕ) ≤ ∑ k ∈ Finset.univ.erase j, (x k : ℕ) :=
        Finset.single_le_sum (f := fun k => (x k : ℕ)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      rw [hj] at hsplit
      simp only [Fin.isValue, Fin.val_one] at hsplit
      have : (x i : ℕ) = 0 := by omega
      exact Fin.ext this
  · rintro ⟨j, rfl⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp

/-- Summing over vectors with exactly one 1 is summing over the position of that 1. -/
theorem sum_single {n : ℕ} (F : (Fin n → Fin 2) → ℕ) :
    (∑ x : Fin n → Fin 2, if (∑ i, (x i : ℕ)) = 1 then F x else 0) =
      ∑ j : Fin n, F (Pi.single j 1) := by
  rw [← Finset.sum_filter]
  have hfil : (Finset.univ.filter fun x : Fin n → Fin 2 => (∑ i, (x i : ℕ)) = 1) =
      Finset.univ.image (fun j : Fin n => (Pi.single j 1 : Fin n → Fin 2)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [sum_eq_one_iff]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
  rw [hfil, Finset.sum_image]
  intro a _ b _ hab
  have := congrFun hab a
  by_contra hne
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact absurd this (by decide)

/-! ### The three local equations -/

/-- All rows sum to 2 (the OEIS count). -/
def A (t : ℕ) : ℕ := cnt t (fun _ => 2)
/-- One extra row (the last) sums to 1, the other `t` rows to 2. -/
def B (t : ℕ) : ℕ := cnt (t + 1) (Fin.lastCases 1 (fun _ => 2))

/-- Counting with targets `rs T i + x i = 2` is counting with targets `2 - x i`. -/
theorem tc_two {n : ℕ} (x : Fin n → Fin 2) :
    #{T : Matrix (Fin n) (Fin n) (Fin 2) | T.IsSymm ∧ ∀ i, rs T i + (x i : ℕ) = 2} =
      cnt n (fun i => 2 - (x i : ℕ)) := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro T _
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  have := (x i).isLt
  show rs T i + (x i : ℕ) = 2 ↔ rs T i = 2 - (x i : ℕ)
  omega

theorem sum_zero_vec {n : ℕ} (F : (Fin n → Fin 2) → ℕ) :
    (∑ x : Fin n → Fin 2, if (∑ i, (x i : ℕ)) = 0 then F x else 0) = F 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro x _ hx
    rw [if_neg]
    intro h
    apply hx
    funext i
    have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    exact Fin.ext (by simpa using this)
  · simp

theorem B_perm (s : ℕ) (j : Fin (s + 1)) :
    cnt (s + 1) (fun i => 2 - ((Pi.single j (1 : Fin 2) : Fin (s+1) → Fin 2) i : ℕ)) = B s := by
  have hf : (fun i => 2 - ((Pi.single j (1 : Fin 2) : Fin (s+1) → Fin 2) i : ℕ)) =
      (Fin.lastCases (motive := fun _ => ℕ) 1 (fun _ => 2)) ∘ (Equiv.swap j (Fin.last s)) := by
    funext i
    simp only [Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hil : i = Fin.last s
      · subst hil
        rw [Equiv.swap_apply_right, Pi.single_eq_of_ne hij]
        obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr (Ne.symm hij)
        subst hj'
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne hij hil, Pi.single_eq_of_ne hij]
        obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr hil
        subst hi'
        simp
  rw [hf, cnt_perm]
  rfl

/-- E1: deleting the row with sum 1. -/
theorem E1 (s : ℕ) : B (s + 1) = A (s + 1) + (s + 1) * B s := by
  conv_lhs => unfold B
  rw [cnt_succ]
  rw [Finset.sum_comm, Fin.sum_univ_two]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.isValue, Fin.val_zero,
    Fin.val_one, add_zero, tc_two]
  rw [sum_single]
  have h0 : (∑ x : Fin (s+1) → Fin 2,
      if (∑ i, (x i : ℕ)) + 1 = 1 then cnt (s + 1) (fun i => 2 - (x i : ℕ)) else 0) = A (s + 1) := by
    rw [show (fun x : Fin (s+1) → Fin 2 =>
        if (∑ i, (x i : ℕ)) + 1 = 1 then cnt (s + 1) (fun i => 2 - (x i : ℕ)) else 0) =
        (fun x => if (∑ i, (x i : ℕ)) = 0 then cnt (s + 1) (fun i => 2 - (x i : ℕ)) else 0) by
      funext x; simp]
    rw [sum_zero_vec]
    simp [A]
  rw [h0, add_comm]
  congr 1
  simp only [B_perm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Two extra rows (the last two) sum to 1, the other `t` rows to 2. -/
def D (t : ℕ) : ℕ :=
  cnt (t + 2) (Fin.lastCases 1 (Fin.lastCases 1 (fun _ => 2)))

/-- General target shift: `rs T i + x i = d i` is `rs T i = d i - x i` when `x ≤ d`. -/
theorem tc_sub {n : ℕ} (x : Fin n → Fin 2) (d : Fin n → ℕ) (hxd : ∀ i, (x i : ℕ) ≤ d i) :
    #{T : Matrix (Fin n) (Fin n) (Fin 2) | T.IsSymm ∧ ∀ i, rs T i + (x i : ℕ) = d i} =
      cnt n (fun i => d i - (x i : ℕ)) := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro T _
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  have := hxd i
  show rs T i + (x i : ℕ) = d i ↔ rs T i = d i - (x i : ℕ)
  omega

/-- A row with sum 0 can be removed. -/
theorem cnt_zero_last {n : ℕ} (d : Fin n → ℕ) :
    cnt (n + 1) (Fin.lastCases 0 d) = cnt n d := by
  rw [cnt_succ, Finset.sum_comm, Fin.sum_univ_two]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.isValue, Fin.val_zero,
    Fin.val_one, add_zero]
  have h1 : (∑ x : Fin n → Fin 2, if (∑ i, (x i : ℕ)) + 1 = 0 then
      #{T : Matrix (Fin n) (Fin n) (Fin 2) | T.IsSymm ∧ ∀ i, rs T i + (x i : ℕ) = d i} else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => if_neg (by omega))
  rw [h1, add_zero, sum_zero_vec]
  unfold cnt
  simp

theorem D_perm (s : ℕ) (j : Fin (s + 1)) :
    #{T : Matrix (Fin (s+2)) (Fin (s+2)) (Fin 2) | T.IsSymm ∧ ∀ i,
      rs T i + ((Pi.single (Fin.castSucc j) (1 : Fin 2) : Fin (s+2) → Fin 2) i : ℕ) =
        (Fin.lastCases 1 (fun _ => 2) : Fin (s + 2) → ℕ) i} = D s := by
  rw [tc_sub]
  · have hf : (fun i => (Fin.lastCases 1 (fun _ => 2) : Fin (s + 2) → ℕ) i -
        ((Pi.single (Fin.castSucc j) (1 : Fin 2) : Fin (s+2) → Fin 2) i : ℕ)) =
        (Fin.lastCases (motive := fun _ => ℕ) 1 (Fin.lastCases 1 (fun _ => 2))) ∘
          (Equiv.swap (Fin.castSucc j) (Fin.castSucc (Fin.last s))) := by
      funext i
      simp only [Function.comp_apply]
      by_cases hij : i = Fin.castSucc j
      · subst hij; simp
      · by_cases hil : i = Fin.castSucc (Fin.last s)
        · subst hil
          rw [Equiv.swap_apply_right, Pi.single_eq_of_ne hij]
          have hj : j ≠ Fin.last s := fun h => hij (by rw [h])
          obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hj
          subst hj'
          simp
        · rw [Equiv.swap_apply_of_ne_of_ne hij hil, Pi.single_eq_of_ne hij]
          cases i using Fin.lastCases with
          | last => simp
          | cast i =>
            have hi : i ≠ Fin.last s := fun h => hil (by rw [h])
            obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr hi
            subst hi'
            simp
    rw [hf, cnt_perm]
    rfl
  · intro i
    by_cases hij : i = Fin.castSucc j
    · subst hij; simp
    · rw [Pi.single_eq_of_ne hij]; simp

/-- E12: deleting one of the two rows with sum 1. -/
theorem E12 (t : ℕ) : D t = B t + A t + t * D (t - 1) := by
  conv_lhs => unfold D
  rw [cnt_succ, Finset.sum_comm, Fin.sum_univ_two]
  simp only [Fin.lastCases_last, Fin.isValue, Fin.val_zero, Fin.val_one, add_zero]
  rw [sum_single]
  have h0 : (∑ x : Fin (t+1) → Fin 2, if (∑ i, (x i : ℕ)) + 1 = 1 then
      #{T : Matrix (Fin (t+1)) (Fin (t+1)) (Fin 2) | T.IsSymm ∧ ∀ i, rs T i + (x i : ℕ) =
        (Fin.lastCases 1 (Fin.lastCases 1 (fun _ => 2)) : Fin (t + 2) → ℕ) i.castSucc} else 0)
        = B t := by
    rw [show (fun x : Fin (t+1) → Fin 2 => if (∑ i, (x i : ℕ)) + 1 = 1 then
        #{T : Matrix (Fin (t+1)) (Fin (t+1)) (Fin 2) | T.IsSymm ∧ ∀ i, rs T i + (x i : ℕ) =
          (Fin.lastCases 1 (Fin.lastCases 1 (fun _ => 2)) : Fin (t + 2) → ℕ) i.castSucc} else 0) =
        (fun x => if (∑ i, (x i : ℕ)) = 0 then
        #{T : Matrix (Fin (t+1)) (Fin (t+1)) (Fin 2) | T.IsSymm ∧ ∀ i, rs T i + (x i : ℕ) =
          (Fin.lastCases 1 (Fin.lastCases 1 (fun _ => 2)) : Fin (t + 2) → ℕ) i.castSucc} else 0) by
      funext x; simp]
    rw [sum_zero_vec]
    unfold B cnt
    simp only [Pi.zero_apply, Fin.isValue, Fin.val_zero, add_zero, Fin.lastCases_castSucc]
  rw [h0, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc]
  have hlast : #{T : Matrix (Fin (t+1)) (Fin (t+1)) (Fin 2) | T.IsSymm ∧ ∀ i,
      rs T i + ((Pi.single (Fin.last t) (1 : Fin 2) : Fin (t+1) → Fin 2) i : ℕ) =
        (Fin.lastCases 1 (fun _ => 2) : Fin (t + 1) → ℕ) i} = A t := by
    rw [tc_sub]
    · rw [show (fun i => (Fin.lastCases 1 (fun _ => 2) : Fin (t + 1) → ℕ) i -
          ((Pi.single (Fin.last t) (1 : Fin 2) : Fin (t+1) → Fin 2) i : ℕ)) =
          Fin.lastCases 0 (fun _ => 2) by
        funext i
        cases i using Fin.lastCases with
        | last => simp
        | cast i => rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]; simp]
      rw [cnt_zero_last]; rfl
    · intro i
      cases i using Fin.lastCases with
      | last => simp
      | cast i => rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]; simp
  rw [hlast]
  cases t with
  | zero => simp; ring
  | succ s =>
    simp only [D_perm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.add_sub_cancel]
    ring

/-! ### Vectors with exactly two ones -/

def supp {n : ℕ} (x : Fin n → Fin 2) : Finset (Fin n) := Finset.univ.filter fun i => x i = 1

theorem val_eq_ite (a : Fin 2) : (a : ℕ) = if a = 1 then 1 else 0 := by
  fin_cases a <;> simp

theorem sum_eq_card_supp {n : ℕ} (x : Fin n → Fin 2) : (∑ i, (x i : ℕ)) = (supp x).card := by
  rw [supp, Finset.card_filter]
  exact Finset.sum_congr rfl (fun i _ => val_eq_ite (x i))

def ind {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin 2 := fun i => if i ∈ S then 1 else 0

theorem supp_ind {n : ℕ} (S : Finset (Fin n)) : supp (ind S) = S := by
  ext i; by_cases h : i ∈ S <;> simp [supp, ind, h]

theorem ind_supp {n : ℕ} (x : Fin n → Fin 2) : ind (supp x) = x := by
  funext i; simp only [ind, supp, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · apply Fin.ext
    have h1 := (x i).isLt
    have h2 : (x i : ℕ) ≠ 1 := fun e => h (Fin.ext e)
    simp only [Fin.val_zero]
    omega

theorem card_sum_eq {n k : ℕ} :
    (Finset.univ.filter fun x : Fin n → Fin 2 => (∑ i, (x i : ℕ)) = k).card = n.choose k := by
  have hc := Finset.card_powersetCard k (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [← hc]
  refine Finset.card_nbij' (fun x => supp x) (fun S => ind S) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp only [Finset.mem_coe,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [← sum_eq_card_supp, hx]
  · intro S hS
    simp only [Finset.mem_coe,
      Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [sum_eq_card_supp, supp_ind, hS]
  · intro x _; exact ind_supp x
  · intro S _; exact supp_ind S

theorem two_perm (n : ℕ) (x : Fin (n+2) → Fin 2) (hx : (∑ i, (x i : ℕ)) = 2) :
    cnt (n + 2) (fun i => 2 - (x i : ℕ)) = D n := by
  let T0 : Finset (Fin (n+2)) := {Fin.last (n+1), Fin.castSucc (Fin.last n)}
  have hT0 : T0.card = 2 := by
    simp only [T0]
    rw [Finset.card_pair]
    exact (Fin.castSucc_ne_last _).symm
  have hc : ∀ j : Fin (n+2), (Fin.lastCases (motive := fun _ => ℕ) 1
      (Fin.lastCases 1 (fun _ => 2)) : Fin (n + 2) → ℕ) j = if j ∈ T0 then 1 else 2 := by
    intro j
    cases j using Fin.lastCases with
    | last => simp [T0]
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp [T0]
      | cast j =>
        have h1 : Fin.castSucc (Fin.castSucc j) ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
        have h2 : Fin.castSucc (Fin.castSucc j) ≠ Fin.castSucc (Fin.last n) := by
          intro h; exact Fin.castSucc_ne_last j (Fin.castSucc_injective _ h)
        simp [T0, h1, h2]
  rw [sum_eq_card_supp] at hx
  obtain ⟨σ, hσ⟩ := exists_perm_image (supp x) T0 hx hT0
  have hf : (fun i => 2 - (x i : ℕ)) =
      (Fin.lastCases (motive := fun _ => ℕ) 1 (Fin.lastCases 1 (fun _ => 2))) ∘ σ := by
    funext i
    simp only [Function.comp_apply, hc]
    have hmem : σ i ∈ T0 ↔ x i = 1 := by
      rw [← hσ, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, hai⟩
        have := σ.injective hai
        subst this
        simpa [supp] using ha
      · intro h; exact ⟨i, by simpa [supp] using h, rfl⟩
    by_cases h : x i = 1
    · rw [if_pos (hmem.mpr h), h]; rfl
    · rw [if_neg (fun hh => h (hmem.mp hh))]
      have : (x i : ℕ) = 0 := by
        have h1 := (x i).isLt
        have h2 : (x i : ℕ) ≠ 1 := fun e => h (Fin.ext e)
        omega
      rw [this]
  rw [hf, cnt_perm]
  rfl

/-- E2 (in the form produced by deleting a row of an all-twos matrix). -/
theorem E2_nat (m : ℕ) (hm : 1 ≤ m) :
    A (m + 1) = m * B (m - 1) + m.choose 2 * D (m - 2) := by
  conv_lhs => unfold A
  rw [cnt_succ, Finset.sum_comm, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, add_zero, tc_two]
  -- e = 1 part: vectors with one 1
  have h1 : (∑ x : Fin m → Fin 2, if (∑ i, (x i : ℕ)) + 1 = 2 then
      cnt m (fun i => 2 - (x i : ℕ)) else 0) = m * B (m - 1) := by
    rw [show (fun x : Fin m → Fin 2 => if (∑ i, (x i : ℕ)) + 1 = 2 then
        cnt m (fun i => 2 - (x i : ℕ)) else 0) =
        (fun x => if (∑ i, (x i : ℕ)) = 1 then cnt m (fun i => 2 - (x i : ℕ)) else 0) by
      funext x; simp]
    rw [sum_single]
    obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
    simp only [B_perm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.add_sub_cancel]
  -- e = 0 part: vectors with two 1s
  have h2 : (∑ x : Fin m → Fin 2, if (∑ i, (x i : ℕ)) = 2 then
      cnt m (fun i => 2 - (x i : ℕ)) else 0) = m.choose 2 * D (m - 2) := by
    rw [← Finset.sum_filter]
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · have hm1 : m = 1 := by omega
      subst hm1
      have : (Finset.univ.filter fun x : Fin 1 → Fin 2 => (∑ i, (x i : ℕ)) = 2) = ∅ := by
        rw [← Finset.card_eq_zero, card_sum_eq]; rfl
      rw [this]; simp
    · obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
      rw [Finset.sum_congr rfl (fun x hx => two_perm s x (Finset.mem_filter.mp hx).2),
        Finset.sum_const, card_sum_eq, smul_eq_mul, Nat.add_sub_cancel]
  rw [h2, h1, add_comm]

/-- E2 in the doubled form used by `R_of_E`. -/
theorem E2 (t : ℕ) (ht : 2 ≤ t) :
    2 * (A t : ℤ) = 2 * ((t : ℤ) - 1) * B (t - 2) + ((t : ℤ) - 1) * ((t : ℤ) - 2) * D (t - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [E2_nat m (by omega)]
  have hn : m.choose 2 * 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
  have hc : (m.choose 2 : ℤ) * 2 = (m : ℤ) * ((m : ℤ) - 1) := by
    have hp : 1 ≤ m := by omega
    have := congrArg (Nat.cast : ℕ → ℤ) hn
    push_cast [Nat.cast_sub hp] at this
    linarith
  simp only [show m + 1 - 2 = m - 1 by omega, show m + 1 - 3 = m - 2 by omega]
  push_cast
  linear_combination (D (m - 2) : ℤ) * hc

end A986


/-- The order-4 recurrence R follows from three local equations by pure algebra. -/
theorem A986.R_of_E (A B D : ℕ → ℤ)
    (E1 : ∀ t : ℕ, 1 ≤ t → B t = A t + t * B (t - 1))
    (E12 : ∀ t : ℕ, D t = B t + A t + t * D (t - 1))
    (E2 : ∀ t : ℕ, 2 ≤ t → 2 * A t = 2 * ((t : ℤ) - 1) * B (t - 2) +
      ((t : ℤ) - 1) * ((t : ℤ) - 2) * D (t - 3))
    (m : ℕ) (hm : 3 ≤ m) :
    2 * A (m + 1) - 4 * (m : ℤ) * A m + 2 * (m : ℤ) * ((m : ℤ) - 2) * A (m - 1) +
      (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * A (m - 3) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have a1 := E2 (k + 4) (by omega)
  have a2 := E2 (k + 3) (by omega)
  have a3 := E2 (k + 2) (by omega)
  have b1 := E1 (k + 2) (by omega)
  have b2 := E1 (k + 1) (by omega)
  have d1 := E12 (k + 1)
  have d2 := E12 k
  simp only [show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega,
    show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega,
    show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega,
    show k + 1 - 1 = k by omega, show k + 3 + 1 = k + 4 by omega,
    show k + 3 - 1 = k + 2 by omega] at a1 a2 a3 b1 b2 d1 ⊢
  push_cast at a1 a2 a3 b1 b2 d1 d2 ⊢
  have hm' : ((k : ℤ) + 3) = ((k + 3 : ℕ) : ℤ) := by push_cast; ring
  linear_combination a1 - 2 * ((k : ℤ) + 3) * a2 + ((k : ℤ) + 3) * ((k : ℤ) + 2) * a3 +
    2 * ((k : ℤ) + 3) * b1 - ((k : ℤ) + 3) * ((k : ℤ) + 2) * b2 +
    ((k : ℤ) + 3) * ((k : ℤ) + 2) * d1 - ((k : ℤ) + 3) * ((k : ℤ) + 2) * ((k : ℤ) + 1) * d2


/-! ### Assembly -/

theorem A986.A_eq (t : ℕ) : A986.A t = OMA.S_oeis_a000986.a t := rfl

theorem A986.R_holds (m : ℕ) (hm : 3 ≤ m) :
    2 * (OMA.S_oeis_a000986.a (m + 1) : ℤ) - 4 * (m : ℤ) * OMA.S_oeis_a000986.a m +
      2 * (m : ℤ) * ((m : ℤ) - 2) * OMA.S_oeis_a000986.a (m - 1) +
      (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * OMA.S_oeis_a000986.a (m - 3) = 0 := by
  have := A986.R_of_E (fun t => (A986.A t : ℤ)) (fun t => (A986.B t : ℤ)) (fun t => (A986.D t : ℤ))
    (fun t ht => by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact_mod_cast A986.E1 s)
    (fun t => by
      have h := A986.E12 t
      exact_mod_cast h)
    (fun t ht => A986.E2 t ht) m hm
  simpa only [A986.A_eq] using this

theorem OMA.solution : type_of% @OMA.S_oeis_a000986.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h1 := A986.R_holds (k + 4) (by omega)
  have h2 := A986.R_holds (k + 3) (by omega)
  simp only [show k + 4 + 1 = k + 5 by omega, show k + 4 - 1 = k + 3 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 3 + 1 = k + 4 by omega,
    show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega] at h1 h2
  simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
    show k + 5 - 5 = k by omega]
  push_cast at h1 h2 ⊢
  linear_combination h1 - h2
