module

public import Mathlib

@[expose] public section

/-!
# Return times of `1/m` under the β-transformation of the plastic number

This file compares exactly these three statements. Let `ρ` be the real root of `x³ = x + 1` (the plastic number,
the smallest Pisot number) and let `T x = ρ x - ⌊ρ x⌋` be its β-transformation, written
below with `Int.fract`.

1. `return_time_eq_clock_order`: for every integer `m ≥ 2`, the least `k > 0` with
   `T^k(1/m) = 1/m` equals the least `k > 0` with `ρ^k ≡ 1 (mod m ℤ[ρ])`, which is the
   order of `ρ` in the unit group of `ℤ[ρ]/mℤ[ρ]`.
2. `clock_time_is_return_time`: for every `m ≥ 2` and every `k > 0` with
   `ρ^k ≡ 1 (mod m ℤ[ρ])`, `T^k(1/m) = 1/m`. The converse, that every return time is a
   clock time, is the standard half: it is the algebra of relation (2.1) of Adamczewski,
   Frougny, Siegel and Steiner, and Vaz and Martins Rodrigues (2012, §2.1) state the
   matching divisibility of periods for their family of Pisot units. It is proved in
   `PlasticClock.Basic` (`period_forces_congruence`) and not compared. With it, the return
   times of `1/m` are exactly the clock times (`PlasticClock.returns_iff_clock_time_aux`,
   not compared).
3. `exists_plastic`: non-vacuity; a real number `ρ > 1` with `ρ³ = ρ + 1` exists.

The congruence `ρ^k ≡ 1 (mod m ℤ[ρ])` is written with explicit integer coordinates in the
basis `1, ρ, ρ²` of `ℤ[ρ]`: `ρ^k = 1 + m (a + b ρ + c ρ²)` for some integers `a, b, c`.
The hypotheses `ρ³ = ρ + 1` and `1 < ρ` determine `ρ`.
-/

namespace PlasticClock

/-- The least return time of `1/m` under `x ↦ Int.fract (ρ x)` is the least `k > 0` with
`ρ^k ≡ 1 (mod m ℤ[ρ])`, for every `m ≥ 2`. -/
theorem return_time_eq_clock_order (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ)
    (hm : 2 ≤ m) :
    ∃ o : ℕ,
      IsLeast {k : ℕ | 0 < k ∧ (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / (m : ℝ)) = 1 / m} o ∧
      IsLeast {k : ℕ | 0 < k ∧
        ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2)} o := by
  sorry

/-- Every `k > 0` with `ρ^k ≡ 1 (mod m ℤ[ρ])` is a return time of `1/m` under
`x ↦ Int.fract (ρ x)`, for every `m ≥ 2`. -/
theorem clock_time_is_return_time (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ)
    (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k)
    (hc : ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2)) :
    (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / (m : ℝ)) = 1 / m := by
  sorry

/-- Non-vacuity: the hypotheses `ρ³ = ρ + 1` and `1 < ρ` are met by a real number. -/
theorem exists_plastic : ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧ 1 < ρ := by
  sorry

end PlasticClock
