import OMAStatements.S_oeis_a025064
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Order.Interval.Finset.Nat

/-!
# A025064: the formula follows from the completeness of Euler's idoneal numbers

`Representable m` says `m = ab + bc + ac` with `0 < a < b < c`; the numbers that are not
representable are Euler's idoneal numbers (A000926). Below `1849` exactly `65` numbers are not
representable (the known idoneal numbers, the largest being `1848`), and among `3j^2` with
`j ≤ 24` exactly `j = 1, 2, 4` fail. Both facts are checked here by kernel computation.

If every `m > 1848` is representable, then with `k = n + 3` the position of `3k^2` among the values
`3j^2` is `k - 3 = n`, and its rank in A025060 is `3k^2 - 65 = 3n^2 + 18n - 38`.

* `H1` (finite, by computation): every `m` with `1848 < m ≤ 10000` is representable.
* `H2` (open): every `m > 10000` is representable. This is the completeness of the list of
  idoneal numbers, known under the Generalized Riemann Hypothesis (Weinberger 1973) and open
  unconditionally.
-/

namespace OMA.R_oeis_a025064_R1

open OMA.S_oeis_a025064

/-- The finite range: every `m` with `1848 < m ≤ 10000` is representable. -/
def H1 : Prop := ∀ m : ℕ, 1848 < m → m ≤ 10000 → OMA.S_oeis_a025064.Representable m

/-- The open tail: every `m > 10000` is representable (no idoneal number beyond 1848). -/
def H2 : Prop := ∀ m : ℕ, 10000 < m → OMA.S_oeis_a025064.Representable m

/-- A bounded search that decides representability for `m ≤ 1848`. -/
theorem rep_iff_search (m : ℕ) (hm : m ≤ 1848) :
    Representable m ↔ ((List.range 25).any fun a => (List.range 43).any fun b =>
      decide (0 < a) && decide (a < b) && decide (a * b < m) &&
        (m - a * b) % (a + b) == 0 && decide (b < (m - a * b) / (a + b))) = true := by
  constructor
  · rintro ⟨a, b, c, ha, hab, hbc, rfl⟩
    have ha25 : a < 25 := by
      by_contra h; rw [not_lt] at h; nlinarith
    have hb43 : b < 43 := by
      by_contra h; rw [not_lt] at h; nlinarith
    have hsub : a * b + b * c + a * c - a * b = (a + b) * c := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
    have hpos : 0 < a + b := by omega
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    refine ⟨a, ha25, b, hb43, ⟨⟨⟨⟨ha, hab⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · nlinarith
    · rw [hsub, Nat.mul_mod_right]
    · rw [hsub, Nat.mul_div_cancel_left _ hpos]; exact hbc
  · intro h
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨a, -, b, -, ⟨⟨⟨⟨ha, hab⟩, hlt⟩, hmod⟩, hc⟩⟩ := h
    refine ⟨a, b, (m - a * b) / (a + b), ha, hab, hc, ?_⟩
    have hdvd : (a + b) ∣ (m - a * b) := Nat.dvd_of_mod_eq_zero hmod
    have hmul := Nat.mul_div_cancel' hdvd
    have : m = a * b + (a + b) * ((m - a * b) / (a + b)) := by rw [hmul]; omega
    rw [this] at *
    nth_rewrite 1 [this]
    ring

set_option maxRecDepth 200000 in
theorem count_small :
    ((Finset.Icc 1 1848).filter fun m => ((List.range 25).any fun a => (List.range 43).any fun b =>
      decide (0 < a) && decide (a < b) && decide (a * b < m) &&
        (m - a * b) % (a + b) == 0 && decide (b < (m - a * b) / (a + b))) = true).card = 1783 := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem count_squares :
    ((Finset.Icc 1 24).filter fun j => ((List.range 25).any fun a => (List.range 43).any fun b =>
      decide (0 < a) && decide (a < b) && decide (a * b < 3 * j ^ 2) &&
        (3 * j ^ 2 - a * b) % (a + b) == 0 &&
          decide (b < (3 * j ^ 2 - a * b) / (a + b))) = true).card = 21 := by
  decide +kernel

theorem card_rep_small : countTo Representable 1848 = 1783 := by
  classical
  unfold countTo
  rw [← count_small]
  congr 1
  apply Finset.filter_congr
  intro m hm
  exact rep_iff_search m (Finset.mem_Icc.mp hm).2

theorem card_sq_small :
    countTo (fun j => Representable (3 * j ^ 2)) 24 = 21 := by
  classical
  unfold countTo
  rw [← count_squares]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have := (Finset.mem_Icc.mp hj).2
  exact rep_iff_search (3 * j ^ 2) (by nlinarith)

/-- Counting a predicate on `[1, N]` that holds everywhere above `M`. -/
theorem card_filter_split (P : ℕ → Prop) (M N : ℕ) (hMN : M ≤ N)
    (hP : ∀ m, M < m → P m) :
    countTo P N = countTo P M + (N - M) := by
  classical
  unfold countTo
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]
  congr 1
  rw [Finset.filter_true_of_mem (fun x hx => hP x (by simp only [Finset.mem_Icc] at hx; omega)),
    Nat.card_Icc]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025064.main := by
  intro h1 h2
  have hrep : ∀ m, 1848 < m → Representable m := by
    intro m hm
    by_cases hle : m ≤ 10000
    · exact h1 m hm hle
    · exact h2 m (by omega)
  intro n hn
  refine ⟨n + 3, by omega, hrep _ (by nlinarith), ?_, ?_⟩
  · rw [card_filter_split (fun j => Representable (3 * j ^ 2)) 24 (n + 3) (by omega)
      (fun j hj => hrep _ (by nlinarith)), card_sq_small]
    omega
  · have hk : 1848 ≤ 3 * (n + 3) ^ 2 := by nlinarith
    rw [card_filter_split _ 1848 _ hk hrep, card_rep_small]
    have e : 3 * (n + 3) ^ 2 = 3 * n ^ 2 + 18 * n + 27 := by ring
    rw [e]
    have : 22 * 22 ≤ n ^ 2 := by nlinarith
    omega

end OMA.R_oeis_a025064_R1
