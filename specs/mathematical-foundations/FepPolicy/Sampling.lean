import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Uniform sampling without replacement from N policies with an arbitrary fixed
tie ordering. Policy rank is zero-based, the subset size is k+1, and
`winner` is only used on nonempty subsets. No distribution on scores is assumed.
-/

open Finset

namespace FEP.PolicySampling

def winner (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

private theorem nonempty {n k : ℕ} {s : Finset ℕ}
    (h : s ∈ (range n).powersetCard (k+1)) : s.Nonempty :=
  card_pos.mp (by rw [(mem_powersetCard.mp h).2]; omega)

private theorem winner_mem {s : Finset ℕ} (hs : s.Nonempty) : winner s ∈ s := by
  rw [winner, dite_eq_left hs]
  exact min'_mem s hs

private theorem winner_le {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : winner s ≤ i := by
  rw [winner, dite_eq_left (show s.Nonempty from ⟨_, hi⟩)]
  exact min'_le s i hi

/-- Choosing the other k indices strictly below the winning rank in score order
is bijective to erasing the winner. Impossible ranks have zero count. -/
theorem winner_count {n j : ℕ} (hj : j < n) (k : ℕ) :
    #{s ∈ (range n).powersetCard (k+1) | winner s = j} =
    (n - (j+1)).choose k := by
  rw [← Nat.card_Ico (j+1) n, ← card_powersetCard]
  refine card_bij' (fun s _ => s.erase j) (fun t _ => insert j t) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h, he⟩ := mem_filter.mp hs
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h
    have hj' : j ∈ s := he ▸ winner_mem (nonempty h)
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hj', hc]; omega⟩
    intro i hi
    obtain ⟨hne, hin⟩ := mem_erase.mp hi
    have := winner_le hin
    exact mem_Ico.mpr ⟨by omega, mem_range.mp (hsub hin)⟩
  · intro t ht
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp ht
    have hj' : j ∉ t := fun h => by have := (mem_Ico.mp (hsub h)).1; omega
    have bounds : ∀ i ∈ insert j t, j ≤ i ∧ i < n := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact ⟨le_rfl, hj⟩
      · obtain ⟨h₁, h₂⟩ := mem_Ico.mp (hsub h)
        exact ⟨by omega, h₂⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by rw [card_insert_of_notMem hj', hc]⟩, ?_⟩
    · exact fun i hi => mem_range.mpr (bounds i hi).2
    · exact le_antisymm (winner_le (mem_insert_self j t))
        (bounds _ (winner_mem ⟨_, mem_insert_self j t⟩)).1
  · intro s hs
    obtain ⟨h, he⟩ := mem_filter.mp hs
    exact insert_erase (he ▸ winner_mem (nonempty h))
  · intro t ht
    apply erase_insert
    intro hf
    have := (mem_Ico.mp ((mem_powersetCard.mp ht).1 hf)).1
    omega

/-- Partition any sum over uniformly weighted subsets by the winning rank. -/
theorem sum_winners {M : Type*} [AddCommMonoid M] (n k : ℕ) (f : ℕ → M) :
    ∑ s ∈ (range n).powersetCard (k+1), f (winner s) =
    ∑ j ∈ range n, (n - (j+1)).choose k • f j := by
  have maps : ∀ s ∈ (range n).powersetCard (k+1), winner s ∈ range n :=
    fun _ hs => (mem_powersetCard.mp hs).1 (winner_mem (nonempty hs))
  rw [← sum_fiberwise_of_maps_to maps (fun s => f (winner s))]
  refine sum_congr rfl ?_
  intro j hj
  rw [← winner_count (mem_range.mp hj), ← sum_const]
  exact sum_congr rfl fun _ hs => congrArg f (mem_filter.mp hs).2

theorem normalized (n k : ℕ) :
    ∑ j ∈ range n, (n - (j+1)).choose k = n.choose (k+1) := by
  simpa using (sum_winners n k (fun _ => (1 : ℕ))).symm

/-- For scores sorted from best to worst, ties need no special treatment. -/
theorem winner_best {n k : ℕ} {g : ℕ → ℝ}
    (sorted : ∀ i j, i ≤ j → j < n → g j ≤ g i)
    {s : Finset ℕ} (hs : s ∈ (range n).powersetCard (k+1)) :
    IsGreatest (g '' (s : Set ℕ)) (g (winner s)) := by
  refine ⟨⟨_, winner_mem (nonempty hs), rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact sorted _ i (winner_le hi) (mem_range.mp ((mem_powersetCard.mp hs).1 hi))

/-- For each feasible nonempty budget, exact mean regret over all subsets. -/
theorem expected_regret {n k : ℕ} (feasible : k+1 ≤ n) (g : ℕ → ℝ) :
    (0 < (#((range n).powersetCard (k+1)) : ℝ)) ∧
    (∑ s ∈ (range n).powersetCard (k+1), (g 0 - g (winner s))) /
       (#((range n).powersetCard (k+1)) : ℝ) =
    (∑ j ∈ range n, ((n - (j+1)).choose k : ℝ) * (g 0 - g j)) /
       (n.choose (k+1) : ℝ) := by
  rw [card_powersetCard, card_range]
  refine ⟨by exact_mod_cast Nat.choose_pos feasible, ?_⟩
  simpa only [nsmul_eq_mul] using congrArg (fun a : ℝ => a / (n.choose (k+1) : ℝ))
    (sum_winners n k (fun j => g 0 - g j))


/-- Missing the first r policies amounts to selecting the entire sample
from the remaining n-r indices. -/
theorem miss_count (n k r : ℕ) :
    #{s ∈ (range n).powersetCard (k+1) | r ≤ winner s} =
    (n-r).choose (k+1) := by
  rw [← Nat.card_Ico r n, ← card_powersetCard]
  apply congrArg Finset.card
  ext s
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hc⟩, hw⟩
    refine ⟨?_, hc⟩
    exact fun _ hi => mem_Ico.mpr ⟨le_trans hw (winner_le hi), mem_range.mp (hsub hi)⟩
  · rintro ⟨hsub, hc⟩
    have hne : s.Nonempty := card_pos.mp (by rw [hc]; omega)
    exact ⟨⟨fun _ hi => mem_range.mpr (mem_Ico.mp (hsub hi)).2, hc⟩,
      (mem_Ico.mp (hsub (winner_mem hne))).1⟩

/-- Executable counts include a zero for every impossible winning rank. -/
def counts (n k : ℕ) : List ℕ :=
  (List.range n).map fun j => (n - (j+1)).choose k

theorem counts_length (n k : ℕ) : (counts n k).length = n := by
  simp [counts]

theorem counts_spec (n k j : ℕ) (h : j < (counts n k).length) :
    (counts n k)[j] =
    #{s ∈ (range n).powersetCard (k+1) | winner s = j} := by
  rw [winner_count (by rwa [counts_length] at h : j < n)]
  simp [counts]


/-- When the admissible policies form the first r ranks, deterministic
success in every nonempty sample is equivalent to exceeding the number
of inadmissible policies. For infeasible sizes the left side is vacuous. -/
theorem guaranteed_iff (n k r : ℕ) :
    (∀ s ∈ (range n).powersetCard (k+1), winner s < r) ↔ n-r < k+1 := by
  have noMiss :
      (∀ s ∈ (range n).powersetCard (k+1), winner s < r) ↔
      #{s ∈ (range n).powersetCard (k+1) | r ≤ winner s} = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    simp only [mem_filter, not_and, not_le]
  rw [noMiss, miss_count]
  constructor
  · intro h
    exact lt_of_not_ge fun hge => (Nat.choose_pos hge).ne' h
  · exact Nat.choose_eq_zero_of_lt

end FEP.PolicySampling
