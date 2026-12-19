module

public import PlasticClock.Basic

@[expose] public section

/-!
# The compared statements, in Mathlib's own vocabulary

`PlasticClock.Basic` works with triples `(u, v, w)` standing for `u + v ρ + w ρ²` and with
`Cong1 m k`, componentwise divisibility of the triple of `ρ^k` minus `(1, 0, 0)` by `m`.
This file restates its results with `Int.fract` for the tick and with an explicit
`∃ a b c : ℤ` for the congruence `ρ^k ≡ 1 (mod m ℤ[ρ])`, and proves that the return times
are exactly the clock times for every `m ≥ 2` (the file `Basic` proves this for `m ≥ 61`
and the least return time for every `m ≥ 2`).
-/

namespace PlasticClock

lemma tick_eq_fract (ρ : ℝ) : tick ρ = fun x => Int.fract (ρ * x) := rfl

/-- `Cong1 m k` is the congruence `ρ^k ≡ 1 (mod m ℤ[ρ])`, written with explicit
coordinates in the basis `1, ρ, ρ²`. -/
lemma cong1_iff {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (m : ℕ) (k : ℕ) :
    Cong1 m k ↔ ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2) := by
  have hpk := pow_eq_ev h k
  unfold ev at hpk
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    refine ⟨a, b, c, ?_⟩
    rw [hpk]
    have ha' : ((pw k).1 : ℝ) = 1 + (m : ℝ) * a := by
      have : (pw k).1 = 1 + (m : ℤ) * a := by linarith
      rw [this]; push_cast; ring
    have hb' : ((pw k).2.1 : ℝ) = (m : ℝ) * b := by rw [hb]; push_cast; ring
    have hc' : ((pw k).2.2 : ℝ) = (m : ℝ) * c := by rw [hc]; push_cast; ring
    rw [ha', hb', hc']; ring
  · rintro ⟨a, b, c, hk⟩
    have h0 := ev_eq_zero h ((pw k).1 - 1 - (m : ℤ) * a, (pw k).2.1 - (m : ℤ) * b,
      (pw k).2.2 - (m : ℤ) * c) (by
        unfold ev
        push_cast
        linear_combination hpk.symm.trans hk)
    simp only [Prod.mk.injEq] at h0
    obtain ⟨e1, e2, e3⟩ := h0
    exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩, ⟨c, by linarith⟩⟩

/-- A set of positive integers closed under sums and under differences of a smaller from a
larger member consists of the positive multiples of its least element. -/
lemma iff_dvd_of_isLeast (P : ℕ → Prop) (o : ℕ) (ho : IsLeast {k | 0 < k ∧ P k} o)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsub : ∀ a b, a < b → P a → P b → P (b - a)) :
    ∀ k, 0 < k → (P k ↔ o ∣ k) := by
  obtain ⟨⟨ho0, hoP⟩, hmin⟩ := ho
  have hmul : ∀ q, 1 ≤ q → P (o * q) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simpa using hoP
    | succ q _ ih => rw [Nat.mul_succ]; exact hadd _ _ ih hoP
  intro k hk
  constructor
  · intro hP
    have hko : o ≤ k := hmin ⟨hk, hP⟩
    by_contra hnd
    have hr : 0 < k % o := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hq : 1 ≤ k / o := (Nat.one_le_div_iff ho0).mpr hko
    have hdecomp : o * (k / o) + k % o = k := Nat.div_add_mod k o
    have hlt : o * (k / o) < k := by omega
    have hPr := hsub _ _ hlt (hmul _ hq) hP
    rw [show k - o * (k / o) = k % o by omega] at hPr
    have := hmin ⟨hr, hPr⟩
    exact absurd (Nat.mod_lt k ho0) (by omega)
  · rintro ⟨q, rfl⟩
    have : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; simp at hk
      · exact h0
    exact hmul q this

lemma cong1_add {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (m : ℕ) (a b : ℕ) (ha : Cong1 m a)
    (hb : Cong1 m b) : Cong1 m (a + b) := by
  rw [cong1_iff h] at ha hb ⊢
  obtain ⟨a1, b1, c1, h1⟩ := ha
  obtain ⟨a2, b2, c2, h2⟩ := hb
  refine ⟨a1 + a2 + m * (a1 * a2 + b1 * c2 + c1 * b2),
    b1 + b2 + m * (a1 * b2 + b1 * a2 + b1 * c2 + c1 * b2 + c1 * c2),
    c1 + c2 + m * (a1 * c2 + b1 * b2 + c1 * a2 + c1 * c2), ?_⟩
  rw [pow_add, h1, h2]
  push_cast
  linear_combination ((m : ℝ) ^ 2 * ((b1 * c2 + c1 * b2 : ℝ) + c1 * c2 * ρ)) * h

lemma cong1_sub (m : ℕ) (a b : ℕ) (hab : a < b) (ha : Cong1 m a) (hb : Cong1 m b) :
    Cong1 m (b - a) := by
  apply cong_of_tricong (m : ℤ) a b hab
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨?_, dvd_sub b2 a2, dvd_sub b3 a3⟩
  have e : (pw b).1 - (pw a).1 = ((pw b).1 - 1) - ((pw a).1 - 1) := by ring
  rw [e]; exact dvd_sub b1 a1

/-- **The least return time is the clock order, every `m ≥ 2`** (Mathlib vocabulary). -/
theorem return_time_eq_clock_order_aux (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ)
    (hm : 2 ≤ m) :
    ∃ o : ℕ,
      IsLeast {k : ℕ | 0 < k ∧ (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / (m : ℝ)) = 1 / m} o ∧
      IsLeast {k : ℕ | 0 < k ∧
        ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2)} o := by
  obtain ⟨o, hR, hC⟩ := clock_match_all hρ h1 m hm
  refine ⟨o, ?_, ?_⟩
  · simpa only [tick_eq_fract] using hR
  · have hset : {k : ℕ | 0 < k ∧ ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2)} =
        {k : ℕ | 0 < k ∧ Cong1 m k} := by
      ext k; simp only [Set.mem_ofPred_eq, cong1_iff hρ]
    rw [hset]; exact hC

/-- **The return times are exactly the clock times, every `m ≥ 2`.** -/
theorem returns_iff_clock_time_aux (ρ : ℝ) (hρ : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ)
    (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k) :
    (fun x : ℝ => Int.fract (ρ * x))^[k] (1 / (m : ℝ)) = 1 / m ↔
      ∃ a b c : ℤ, ρ ^ k = 1 + (m : ℝ) * (a + b * ρ + c * ρ ^ 2) := by
  obtain ⟨o, hR, hC⟩ := clock_match_all hρ h1 m hm
  set f := tick ρ with hf
  have hRiff := iff_dvd_of_isLeast (fun k => f^[k] (1 / (m : ℝ)) = 1 / m) o hR
    (fun a b ha hb => by
      show f^[a + b] _ = _
      rw [Function.iterate_add_apply, hb, ha])
    (fun a b hab ha hb => by
      show f^[b - a] _ = _
      have : f^[b] (1 / (m : ℝ)) = f^[b - a] (f^[a] (1 / (m : ℝ))) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
      rw [ha] at this; rw [← this, hb])
    k hk
  have hCiff := iff_dvd_of_isLeast (fun k => Cong1 m k) o hC
    (fun a b ha hb => cong1_add hρ m a b ha hb)
    (fun a b hab ha hb => cong1_sub m a b hab ha hb) k hk
  rw [← cong1_iff hρ, ← tick_eq_fract]
  exact hRiff.trans hCiff.symm

end PlasticClock
