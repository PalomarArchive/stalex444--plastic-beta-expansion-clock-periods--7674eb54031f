module

public import Mathlib
public import PlasticClock.Main

@[expose] public section

/-!
# Proofs of the compared statements

The statements are those of `Challenge.lean`, word for word. The proofs are in
`PlasticClock.Basic` (the clock match) and `PlasticClock.Main` (the restatement in
Mathlib's vocabulary and the passage from least return times to all return times).
-/

namespace PlasticClock

/-- The least return time of `1/m` under `x ↦ Int.fract (ρ x)` is the least `k > 0` with
`ρ^k ≡ 1 (mod m ℤ[ρ])`, for every `m ≥ 2`. -/
theorem return_time_eq_clock_order (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ)
    (hm : 2 ≤ m) :
    ∃ o : ℕ,
      IsLeast {k : ℕ | 0 < k ∧ (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / (m : ℝ)) = 1 / m} o ∧
      IsLeast {k : ℕ | 0 < k ∧
        ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2)} o :=
  return_time_eq_clock_order_aux ρ hρ h1 m hm

/-- Every `k > 0` with `ρ^k ≡ 1 (mod m ℤ[ρ])` is a return time of `1/m` under
`x ↦ Int.fract (ρ x)`, for every `m ≥ 2`. -/
theorem clock_time_is_return_time (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ)
    (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k)
    (hc : ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2)) :
    (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / (m : ℝ)) = 1 / m :=
  (returns_iff_clock_time_aux ρ hρ h1 m hm k hk).mpr hc

/-- Non-vacuity: the hypotheses `ρ³ = ρ + 1` and `1 < ρ` are met by a real number. -/
theorem exists_plastic : ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧ 1 < ρ := exists_rho

end PlasticClock
