module

public import Mathlib

@[expose] public section

/-!
# Controls: the hypotheses of the compared statements are used

Not compared. Two checks that the compared statements do not hold for trivial reasons.

* `control_cubic_needed`: without `ρ³ = ρ + 1`, statement 2 fails. At `ρ = 3/2`, `m = 2`,
  `k = 1`, the clock condition holds (`3/2 = 1 + 2 (-2 + 0·ρ + 1·ρ²)`), but
  `Int.fract (3/2 · 1/2) = 3/4 ≠ 1/2`.
* `control_m_one`: at `m = 1` no `k > 0` returns `1` to itself, since every iterate lies in
  `[0, 1)`; so statement 1 fails at `m = 1` and the hypothesis `2 ≤ m` is needed.
-/

namespace PlasticClock

theorem control_cubic_needed :
    ¬ ∀ ρ : ℝ, 1 < ρ → ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, 0 < k →
      (∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2)) →
      (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / (m : ℝ)) = 1 / m := by
  intro hall
  have h := hall (3 / 2) (by norm_num) 2 le_rfl 1 one_pos ⟨-2, 0, 1, by norm_num⟩
  simp only [Function.iterate_one] at h
  have e : (3 / 2 : ℝ) * (1 / ((2 : ℕ) : ℝ)) = 3 / 4 := by norm_num
  rw [e, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩] at h
  norm_num at h

theorem control_m_one (ρ : ℝ) (k : ℕ) (hk : 0 < k) :
    (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / ((1 : ℕ) : ℝ)) ≠ 1 / ((1 : ℕ) : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have := Int.fract_lt_one (ρ * (fun x : ℝ => Int.fract (ρ * x))^[j] (1 / ((1 : ℕ) : ℝ)))
  intro h
  rw [h] at this
  norm_num at this

end PlasticClock
