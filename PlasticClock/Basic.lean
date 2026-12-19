module

public import Mathlib

@[expose] public section

/-!
# The clock match for every `m`

`ρ` is the real root of `x³ = x + 1` and `T x = ρ x - ⌊ρ x⌋` is the cubic tick.

* `clock_match_all`: for every `m ≥ 2`, the least return time of `1/m` under `T`
  equals the order of `ρ` in the finite clock `ℤ[ρ]/m`.
* `returns_iff_clock`: for `m ≥ 61`, the return times coincide exactly:
  `T^k(1/m) = 1/m ↔ ρ^k ≡ 1 (mod m)` for every `k > 0`.

The proof for `m ≥ 61` runs the orbit backwards from a clock time `k`. The
discrepancy `w_j = T^{k-j}(x) - x/ρ^j` lies in `ℤ[ρ]`; its complex conjugate is
bounded because in the digits of an orbit a 1 is followed by at least four 0s
(`d(1, ρ) = 10001`); the norm `N(w) ∈ ℤ` then pins a nonzero `w_j` into
`[400/1681, 3321/3721]`. A digit 1 at a backward step would push `w` above the
window; five digits 0 would shrink it by `ρ⁵ > 4` below it. So `w_0 = 0`.
The cases `m ≤ 60` are kernel certificates (`clock_match_table`).
-/

namespace PlasticClock

open Polynomial ComplexConjugate

/-! ### Triples, values in any commutative ring -/

abbrev Tri := ℤ × ℤ × ℤ

def mulρ (t : Tri) : Tri := (t.2.2, t.1 + t.2.2, t.2.1)

/-- Division by `ρ` on triples (`ρ⁻¹ = ρ² - 1`). -/
def invρ (t : Tri) : Tri := (t.2.1 - t.1, t.2.2, t.1)

def pw : ℕ → Tri
  | 0 => (1, 0, 0)
  | k + 1 => mulρ (pw k)

/-- The value `u + v θ + w θ²`. -/
def evK {K : Type*} [CommRing K] (θ : K) (t : Tri) : K := t.1 + t.2.1 * θ + t.2.2 * θ ^ 2

section ring
variable {K : Type*} [CommRing K] {θ : K}

lemma evK_mulρ (h : θ ^ 3 = θ + 1) (t : Tri) : evK θ (mulρ t) = θ * evK θ t := by
  obtain ⟨u, v, w⟩ := t
  simp only [evK, mulρ]; push_cast
  linear_combination (-(w : K)) * h

lemma evK_invρ (h : θ ^ 3 = θ + 1) (t : Tri) : θ * evK θ (invρ t) = evK θ t := by
  obtain ⟨u, v, w⟩ := t
  simp only [evK, invρ]; push_cast
  linear_combination (u : K) * h

lemma evK_add (s t : Tri) : evK θ (s + t) = evK θ s + evK θ t := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨u, v, w⟩ := t
  simp only [evK, Prod.mk_add_mk]; push_cast; ring

lemma evK_sub (s t : Tri) : evK θ (s - t) = evK θ s - evK θ t := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨u, v, w⟩ := t
  simp only [evK, Prod.mk_sub_mk]; push_cast; ring

lemma evK_digit (d : ℤ) : evK θ (d, 0, 0) = d := by simp [evK]

lemma evK_one : evK θ (1, 0, 0) = 1 := by simp [evK]

lemma pow_eq_evK (h : θ ^ 3 = θ + 1) (k : ℕ) : θ ^ k = evK θ (pw k) := by
  induction k with
  | zero => simp [pw, evK]
  | succ k ih => rw [pw, evK_mulρ h, ← ih, pow_succ, mul_comm]

end ring

/-- `ρ^k ≡ 1 (mod m ℤ[ρ])`. -/
def Cong1 (m : ℤ) (k : ℕ) : Prop :=
  m ∣ (pw k).1 - 1 ∧ m ∣ (pw k).2.1 ∧ m ∣ (pw k).2.2

instance (m : ℤ) (k : ℕ) : Decidable (Cong1 m k) := by unfold Cong1; infer_instance

/-! ### Independence of `1, θ, θ²` in any characteristic-zero field -/

noncomputable def cubicZ : ℤ[X] := X ^ 3 - X - 1

lemma cubicZ_monic : cubicZ.Monic := by unfold cubicZ; monicity!

lemma cubicZ_map2 : cubicZ.map (Int.castRingHom (ZMod 2)) = X ^ 3 + X + 1 := by
  unfold cubicZ
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have e : (2 : ZMod 2) = 0 := by decide
    calc (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := (C_ofNat 2).symm
      _ = C (0 : ZMod 2) := by rw [e]
      _ = 0 := by simp
  linear_combination (-(X : (ZMod 2)[X]) - 1) * h2

lemma cubic_irred_zmod2 : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    rw [Finset.mem_Icc, hd]
    omega
  · intro x
    rw [IsRoot.def]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

lemma cubicQ_irreducible : Irreducible (X ^ 3 - X - 1 : ℚ[X]) := by
  have hZ : Irreducible cubicZ := by
    apply cubicZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    rw [cubicZ_map2]
    exact cubic_irred_zmod2
  have h := (cubicZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hZ
  have hmap : cubicZ.map (algebraMap ℤ ℚ) = (X ^ 3 - X - 1 : ℚ[X]) := by
    unfold cubicZ
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rwa [hmap] at h

theorem evK_eq_zero {K : Type*} [Field K] [CharZero K] {θ : K} (h : θ ^ 3 = θ + 1) (t : Tri)
    (h0 : evK θ t = 0) : t = (0, 0, 0) := by
  obtain ⟨a, b, c⟩ := t
  have hmonic : (X ^ 3 - X - 1 : ℚ[X]).Monic := by monicity!
  have hroot : aeval θ (X ^ 3 - X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    linear_combination h
  have hmin : minpoly ℚ θ = X ^ 3 - X - 1 :=
    (minpoly.eq_of_irreducible_of_monic cubicQ_irreducible hroot hmonic).symm
  set p : ℚ[X] := C (a : ℚ) + C (b : ℚ) * X + C (c : ℚ) * X ^ 2 with hp
  have hpe : aeval θ p = 0 := by
    have e : aeval θ p = (a : K) + b * θ + c * θ ^ 2 := by
      simp only [hp, map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast, Rat.cast_intCast]
    rw [e]
    simpa [evK] using h0
  have hp0 : p = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero ℚ θ hne hpe
    rw [hmin] at h1
    have h3 : (X ^ 3 - X - 1 : ℚ[X]).degree = 3 := by compute_degree!
    have h2 : p.degree ≤ 2 := by rw [hp]; compute_degree
    rw [h3] at h1
    have := h1.trans h2
    exact absurd this (by decide)
  have ca : p.coeff 0 = a := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have cb : p.coeff 1 = b := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have cc : p.coeff 2 = c := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hp0, coeff_zero] at ca cb cc
  have ha : a = 0 := by exact_mod_cast ca.symm
  have hb : b = 0 := by exact_mod_cast cb.symm
  have hc : c = 0 := by exact_mod_cast cc.symm
  rw [ha, hb, hc]

/-! ### The norm form -/

/-- The norm `N(a + b ρ + c ρ²)` of `ℚ(ρ)/ℚ`, an integer polynomial. -/
def normZ (t : Tri) : ℤ :=
  t.1 ^ 3 + 2 * t.1 ^ 2 * t.2.2 - t.1 * t.2.1 ^ 2 - 3 * t.1 * t.2.1 * t.2.2 + t.1 * t.2.2 ^ 2 +
    t.2.1 ^ 3 - t.2.1 * t.2.2 ^ 2 + t.2.2 ^ 3

/-- `|σ(a + b ρ + c ρ²)|²` written with `σ + σ̄ = -ρ`, `σ σ̄ = 1/ρ`. -/
noncomputable def qf (ρ : ℝ) (t : Tri) : ℝ :=
  (t.1 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 / ρ + (t.2.2 : ℝ) ^ 2 / ρ ^ 2 - ρ * t.1 * t.2.1 +
    (ρ ^ 2 - 2 / ρ) * t.1 * t.2.2 - t.2.1 * t.2.2

lemma ev_mul_qf {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (t : Tri) :
    evK ρ t * qf ρ t = normZ t := by
  have hρ : ρ ≠ 0 := by positivity
  obtain ⟨a, b, c⟩ := t
  simp only [evK, qf, normZ]
  push_cast
  have key : ((a + b * ρ + c * ρ ^ 2) *
      (a ^ 2 + b ^ 2 / ρ + c ^ 2 / ρ ^ 2 - ρ * a * b + (ρ ^ 2 - 2 / ρ) * a * c - b * c) -
      (a ^ 3 + 2 * a ^ 2 * c - a * b ^ 2 - 3 * a * b * c + a * c ^ 2 + b ^ 3 - b * c ^ 2 + c ^ 3))
        * ρ ^ 2 =
      (ρ ^ 3 * a * c ^ 2 + ρ * (2 * a ^ 2 * c - a * b ^ 2 + a * c ^ 2 - b * c ^ 2) - a * c ^ 2) *
        (ρ ^ 3 - ρ - 1) := by
    field_simp
    ring
  have hz : ρ ^ 3 - ρ - 1 = 0 := by linarith
  rw [hz, mul_zero] at key
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have := (mul_eq_zero.mp key).resolve_right hρ2
  linarith

/-! ### The complex conjugate `σ` -/

/-- The complex root of `x³ = x + 1` in the upper half plane. -/
noncomputable def sig (ρ : ℝ) : ℂ := ⟨-ρ / 2, Real.sqrt (4 / ρ - ρ ^ 2) / 2⟩

section sigma
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ)
include h h1

lemma disc_pos : 0 ≤ 4 / ρ - ρ ^ 2 := by
  have hρ : 0 < ρ := by linarith
  rw [sub_nonneg, le_div_iff₀ hρ]
  nlinarith

lemma sig_add_conj : sig ρ + conj (sig ρ) = (-ρ : ℝ) := by
  apply Complex.ext <;> simp [sig] <;> ring

lemma sig_mul_conj : sig ρ * conj (sig ρ) = ((1 / ρ : ℝ) : ℂ) := by
  have hs := Real.sq_sqrt (disc_pos h h1)
  have hρ : ρ ≠ 0 := by positivity
  apply Complex.ext
  · simp only [sig, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    linear_combination (1 / 4 : ℝ) * hs
  · simp [sig]; ring

lemma sig_quad : sig ρ ^ 2 + (ρ : ℂ) * sig ρ + ((1 / ρ : ℝ) : ℂ) = 0 := by
  have e1 := sig_add_conj h h1
  have e2 := sig_mul_conj h h1
  push_cast at e1 e2 ⊢
  linear_combination (sig ρ) * e1 - e2

lemma sig_cubic : sig ρ ^ 3 = sig ρ + 1 := by
  have hq := sig_quad h h1
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show ρ ≠ 0 by positivity)
  have hr : (ρ : ℂ) ^ 3 = ρ + 1 := by exact_mod_cast h
  push_cast at hq
  have : (ρ : ℂ) ^ 2 - 1 / ρ = 1 := by
    field_simp
    linear_combination hr
  linear_combination (sig ρ - ρ) * hq + (sig ρ) * this + mul_inv_cancel₀ hρ

lemma normSq_sig : Complex.normSq (sig ρ) = 1 / ρ := by
  have e := sig_mul_conj h h1
  rw [Complex.mul_conj] at e
  exact_mod_cast e

lemma norm_sig_sq : ‖sig ρ‖ ^ 2 = 1 / ρ := by
  rw [← Complex.normSq_eq_norm_sq]; exact normSq_sig h h1

lemma norm_sig_pos : 0 < ‖sig ρ‖ := by
  have := norm_sig_sq h h1
  have hρ : 0 < 1 / ρ := by positivity
  rcases (norm_nonneg (sig ρ)).lt_or_eq with hp | hp
  · exact hp
  · rw [← hp] at this; simp at this; linarith

lemma norm_sig_le_one : ‖sig ρ‖ ≤ 1 := by
  have := norm_sig_sq h h1
  have hlt : 1 / ρ < 1 := by rw [div_lt_one (by linarith)]; exact h1
  nlinarith [norm_nonneg (sig ρ)]

lemma sig_ne_zero : sig ρ ≠ 0 := norm_pos_iff.mp (norm_sig_pos h h1)

/-- `|σ(t)|² = qf ρ t`. -/
lemma normSq_evK (t : Tri) : Complex.normSq (evK (sig ρ) t) = qf ρ t := by
  have e1 := sig_add_conj h h1
  have e2 := sig_mul_conj h h1
  have hc : conj (evK (sig ρ) t) = evK (conj (sig ρ)) t := by
    obtain ⟨a, b, c⟩ := t; simp [evK, map_add, map_mul, map_pow]
  have hprod : evK (sig ρ) t * evK (conj (sig ρ)) t =
      (t.1 : ℂ) ^ 2 + t.1 * t.2.1 * (sig ρ + conj (sig ρ)) +
        t.1 * t.2.2 * ((sig ρ + conj (sig ρ)) ^ 2 - 2 * (sig ρ * conj (sig ρ))) +
        t.2.1 ^ 2 * (sig ρ * conj (sig ρ)) +
        t.2.1 * t.2.2 * (sig ρ * conj (sig ρ)) * (sig ρ + conj (sig ρ)) +
        t.2.2 ^ 2 * (sig ρ * conj (sig ρ)) ^ 2 := by
    obtain ⟨a, b, c⟩ := t; simp only [evK]; ring
  have hρ : ρ ≠ 0 := by positivity
  have key : ((Complex.normSq (evK (sig ρ) t) : ℝ) : ℂ) = ((qf ρ t : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, hc, hprod, e1, e2]
    obtain ⟨a, b, c⟩ := t
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
    simp only [qf]
    push_cast
    field_simp
    ring
  exact_mod_cast key

lemma norm_evK_sq (t : Tri) : ‖evK (sig ρ) t‖ ^ 2 = qf ρ t := by
  rw [← Complex.normSq_eq_norm_sq]; exact normSq_evK h h1 t

/-- **Norm bound.** A nonzero `t ∈ ℤ[ρ]` has `|t| · |σ(t)|² ≥ 1`. -/
lemma norm_bound (t : Tri) (ht : t ≠ (0, 0, 0)) :
    1 ≤ |evK ρ t| * ‖evK (sig ρ) t‖ ^ 2 := by
  have hN := ev_mul_qf h h1 t
  have hN0 : normZ t ≠ 0 := by
    intro h0
    have hq : evK ρ t * qf ρ t = 0 := by rw [hN, h0]; simp
    rcases mul_eq_zero.mp hq with he | hq'
    · exact ht (evK_eq_zero h t he)
    · rw [← normSq_evK h h1, Complex.normSq_eq_zero] at hq'
      exact ht (evK_eq_zero (sig_cubic h h1) t hq')
  have h1' : (1 : ℝ) ≤ |(normZ t : ℝ)| := by
    have : (1 : ℤ) ≤ |normZ t| := Int.one_le_abs hN0
    exact_mod_cast this
  rw [norm_evK_sq h h1, ← abs_of_nonneg (show 0 ≤ qf ρ t from by
    rw [← normSq_evK h h1]; exact Complex.normSq_nonneg _), ← abs_mul, hN]
  exact h1'

end sigma

/-! ### The cubic tick and its conjugate orbit -/

noncomputable def tick (ρ x : ℝ) : ℝ := ρ * x - ⌊ρ * x⌋

/-- The digit emitted at step `n`. -/
noncomputable def dig (ρ x : ℝ) (n : ℕ) : ℤ := ⌊ρ * (tick ρ)^[n] x⌋

/-- The conjugate orbit: same digits, `σ` in place of `ρ`. -/
noncomputable def zs (ρ x : ℝ) : ℕ → ℂ
  | 0 => (x : ℂ)
  | n + 1 => sig ρ * zs ρ x n - (dig ρ x n : ℂ)

lemma iter_succ (ρ x : ℝ) (n : ℕ) :
    (tick ρ)^[n + 1] x = ρ * (tick ρ)^[n] x - dig ρ x n := by
  rw [Function.iterate_succ_apply', tick, dig]

lemma tick_mem (ρ x : ℝ) : 0 ≤ tick ρ x ∧ tick ρ x < 1 := by
  unfold tick
  exact ⟨by linarith [Int.floor_le (ρ * x)], by linarith [Int.lt_floor_add_one (ρ * x)]⟩

lemma iter_mem (ρ x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ (tick ρ)^[n] x ∧ (tick ρ)^[n] x < 1 := by
  cases n with
  | zero => exact ⟨hx0, hx1⟩
  | succ n => rw [Function.iterate_succ_apply']; exact tick_mem ρ _

lemma rho_window {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) :
    13247 / 10000 < ρ ∧ ρ < 13248 / 10000 := by
  constructor
  · by_contra hc
    have hc' : ρ ≤ 13247 / 10000 := not_lt.mp hc
    set L : ℝ := 13247 / 10000 with hL
    have e : L ^ 3 - L - 1 = (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : L ^ 3 - L - 1 < 0 := by rw [hL]; norm_num
    have hp : 0 ≤ (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · by_contra hc
    have hc' : 13248 / 10000 ≤ ρ := not_lt.mp hc
    set U : ℝ := 13248 / 10000 with hU
    have e : U ^ 3 - U - 1 = (U - ρ) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : 0 < U ^ 3 - U - 1 := by rw [hU]; norm_num
    have hU1 : 1 < U := by rw [hU]; norm_num
    have hp : 0 ≤ (ρ - U) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith [mul_pos (by linarith : (0 : ℝ) < U) (by linarith : (0 : ℝ) < ρ)])
    linarith

section orbit
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
include h h1 hx0 hx1

lemma dig_mem (n : ℕ) : dig ρ x n = 0 ∨ dig ρ x n = 1 := by
  obtain ⟨a, b⟩ := iter_mem ρ x hx0 hx1 n
  have hw := rho_window h h1
  have lo : 0 ≤ ρ * (tick ρ)^[n] x := mul_nonneg (by linarith) a
  have hi : ρ * (tick ρ)^[n] x < 2 := by
    have := mul_lt_mul_of_pos_left b (show (0 : ℝ) < ρ by linarith)
    linarith
  have f0 : 0 ≤ dig ρ x n := Int.floor_nonneg.mpr lo
  have f1 : dig ρ x n < 2 := by
    unfold dig; rw [Int.floor_lt]; push_cast; exact hi
  omega

/-- After a digit 1, the next four digits are 0. -/
lemma after_one (n : ℕ) (hd : dig ρ x n = 1) (s : ℕ) (hs : s ≤ 3) :
    dig ρ x (n + 1 + s) = 0 ∧ (tick ρ)^[n + 1 + s] x < ρ ^ s * (ρ - 1) := by
  have hy1 : (tick ρ)^[n + 1] x < ρ - 1 := by
    rw [iter_succ, hd]; push_cast
    have := mul_lt_mul_of_pos_left (iter_mem ρ x hx0 hx1 n).2 (show (0 : ℝ) < ρ by linarith)
    linarith
  have h4 : ρ ^ 4 * (ρ - 1) = 1 := by linear_combination (ρ ^ 2 - ρ + 1) * h
  have hw := rho_window h h1
  induction s with
  | zero =>
    refine ⟨?_, by simpa using hy1⟩
    have lo : 0 ≤ ρ * (tick ρ)^[n + 1 + 0] x := by
      have := (iter_mem ρ x hx0 hx1 (n + 1 + 0)).1; positivity
    have hi : ρ * (tick ρ)^[n + 1 + 0] x < 1 := by
      simp only [add_zero]
      have := mul_lt_mul_of_pos_left hy1 (show (0 : ℝ) < ρ by linarith)
      nlinarith
    unfold dig; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  | succ s ih =>
    obtain ⟨hd', hy⟩ := ih (by omega)
    have hy' : (tick ρ)^[n + 1 + (s + 1)] x < ρ ^ (s + 1) * (ρ - 1) := by
      rw [show n + 1 + (s + 1) = (n + 1 + s) + 1 by omega, iter_succ, hd']
      have := mul_lt_mul_of_pos_left hy (show (0 : ℝ) < ρ by linarith)
      simp only [Int.cast_zero, sub_zero]
      calc ρ * (tick ρ)^[n + 1 + s] x < ρ * (ρ ^ s * (ρ - 1)) := this
        _ = ρ ^ (s + 1) * (ρ - 1) := by ring
    refine ⟨?_, hy'⟩
    have lo : 0 ≤ ρ * (tick ρ)^[n + 1 + (s + 1)] x := by
      have := (iter_mem ρ x hx0 hx1 (n + 1 + (s + 1))).1; positivity
    have hpow : ρ ^ (s + 1 + 1) * (ρ - 1) ≤ 1 := by
      have hρ1 : 0 ≤ ρ - 1 := by linarith
      calc ρ ^ (s + 1 + 1) * (ρ - 1) ≤ ρ ^ 4 * (ρ - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1.le (by omega)) hρ1
        _ = 1 := h4
    have hi : ρ * (tick ρ)^[n + 1 + (s + 1)] x < 1 := by
      calc ρ * (tick ρ)^[n + 1 + (s + 1)] x < ρ * (ρ ^ (s + 1) * (ρ - 1)) := by
            exact mul_lt_mul_of_pos_left hy' (by linarith)
        _ = ρ ^ (s + 1 + 1) * (ρ - 1) := by ring
        _ ≤ 1 := hpow
    unfold dig; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- A digit 1 at step `n` forces 0 at the four steps before it. -/
lemma before_one (n : ℕ) (hd : dig ρ x n = 1) (i : ℕ) (hi1 : 1 ≤ i) (hi4 : i ≤ 4) (hin : i ≤ n) :
    dig ρ x (n - i) = 0 := by
  rcases dig_mem h h1 hx0 hx1 (n - i) with h0 | h0
  · exact h0
  · have := (after_one h h1 hx0 hx1 (n - i) h0 (i - 1) (by omega)).1
    rw [show n - i + 1 + (i - 1) = n by omega, hd] at this
    exact absurd this (by norm_num)

/-- The error `e_n = z_n - σⁿ x`. -/
lemma es_succ (n : ℕ) :
    zs ρ x (n + 1) - sig ρ ^ (n + 1) * x = sig ρ * (zs ρ x n - sig ρ ^ n * x) - dig ρ x n := by
  simp only [zs]; ring

lemma es_zeros (n j : ℕ) (hj : j ≤ n) (hz : ∀ i, 1 ≤ i → i ≤ j → dig ρ x (n - i) = 0) :
    zs ρ x n - sig ρ ^ n * x = sig ρ ^ j * (zs ρ x (n - j) - sig ρ ^ (n - j) * x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih (by omega) (fun i a b => hz i a (by omega))]
    have hd := hz (j + 1) (by omega) le_rfl
    have e := es_succ h h1 hx0 hx1 (n - (j + 1))
    rw [show n - (j + 1) + 1 = n - j by omega, hd] at e
    rw [e]; push_cast; ring

/-- **The conjugate orbit stays within `199/100` of `σⁿ x`** (digit spacing 10001). -/
lemma es_bound (hr5 : ‖sig ρ‖ ^ 5 ≤ 99 / 199) (n : ℕ) :
    ‖zs ρ x n - sig ρ ^ n * x‖ ≤ 199 / 100 := by
  have hr1 := norm_sig_le_one h h1
  have hr0 := norm_nonneg (sig ρ)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => norm_num [zs]
    | succ n =>
      rcases dig_mem h h1 hx0 hx1 n with hd | hd
      · rw [es_succ h h1 hx0 hx1, hd]
        simp only [Int.cast_zero, sub_zero, norm_mul]
        have := ih n (by omega)
        nlinarith
      · by_cases hn : 4 ≤ n
        · have hz : ∀ i, 1 ≤ i → i ≤ 4 → dig ρ x (n - i) = 0 :=
            fun i a b => before_one h h1 hx0 hx1 n hd i a b (by omega)
          rw [es_succ h h1 hx0 hx1, es_zeros h h1 hx0 hx1 n 4 hn hz, hd]
          have hb := ih (n - 4) (by omega)
          calc ‖sig ρ * (sig ρ ^ 4 * (zs ρ x (n - 4) - sig ρ ^ (n - 4) * ↑x)) - ((1 : ℤ) : ℂ)‖
              ≤ ‖sig ρ * (sig ρ ^ 4 * (zs ρ x (n - 4) - sig ρ ^ (n - 4) * ↑x))‖ + 1 := by
                have := norm_sub_le (sig ρ * (sig ρ ^ 4 * (zs ρ x (n - 4) - sig ρ ^ (n - 4) * ↑x)))
                  ((1 : ℤ) : ℂ)
                simpa using this
            _ = ‖sig ρ‖ ^ 5 * ‖zs ρ x (n - 4) - sig ρ ^ (n - 4) * ↑x‖ + 1 := by
                rw [norm_mul, norm_mul, norm_pow]; ring
            _ ≤ 99 / 199 * (199 / 100) + 1 := by
                gcongr
            _ ≤ 199 / 100 := by norm_num
        · have hz : ∀ i, 1 ≤ i → i ≤ n → dig ρ x (n - i) = 0 :=
            fun i a b => before_one h h1 hx0 hx1 n hd i a (by omega) b
          rw [es_succ h h1 hx0 hx1, es_zeros h h1 hx0 hx1 n n le_rfl hz, hd]
          simp [zs]
          norm_num

/-- Joint form: after `n` ticks, `yₙ = ρⁿ x - t` and `zₙ = σⁿ x - σ(t)` with the same `t`. -/
lemma joint_form (n : ℕ) :
    ∃ t : Tri, (tick ρ)^[n] x = ρ ^ n * x - evK ρ t ∧ zs ρ x n = sig ρ ^ n * x - evK (sig ρ) t := by
  induction n with
  | zero => exact ⟨(0, 0, 0), by simp [evK], by simp [zs, evK]⟩
  | succ n ih =>
    obtain ⟨t, ht, hz⟩ := ih
    refine ⟨mulρ t + (dig ρ x n, 0, 0), ?_, ?_⟩
    · rw [iter_succ, ht, evK_add, evK_mulρ h, evK_digit]; ring
    · simp only [zs]
      rw [hz, evK_add, evK_mulρ (sig_cubic h h1), evK_digit]; ring

end orbit

/-! ### Constants -/

section consts
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ)
include h h1

lemma rho_pow5 : ρ ^ 5 = ρ ^ 2 + ρ + 1 := by linear_combination (ρ ^ 2 + 1) * h

lemma r5_le : ‖sig ρ‖ ^ 5 ≤ 99 / 199 := by
  have hs := norm_sig_sq h h1
  have hw := rho_window h h1
  have r0 := norm_nonneg (sig ρ)
  have h10 : (‖sig ρ‖ ^ 5) ^ 2 = 1 / ρ ^ 5 := by
    rw [← pow_mul, show 5 * 2 = 2 * 5 by norm_num, pow_mul, hs]; field_simp
  have hρ5 : (199 / 99 : ℝ) ^ 2 ≤ ρ ^ 5 := by rw [rho_pow5 h h1]; nlinarith
  have hle : (‖sig ρ‖ ^ 5) ^ 2 ≤ (99 / 199) ^ 2 := by
    rw [h10]
    calc 1 / ρ ^ 5 ≤ 1 / (199 / 99 : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) hρ5
      _ = (99 / 199) ^ 2 := by norm_num
  nlinarith [pow_nonneg r0 5]

lemma inv_norm_pow_le (j : ℕ) (hj : j ≤ 6) : 1 / ‖sig ρ‖ ^ j ≤ ρ ^ 3 := by
  have hs := norm_sig_sq h h1
  have r0 := norm_sig_pos h h1
  have r1 := norm_sig_le_one h h1
  have h6 : ‖sig ρ‖ ^ 6 = 1 / ρ ^ 3 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, hs]; field_simp
  have hle : ‖sig ρ‖ ^ 6 ≤ ‖sig ρ‖ ^ j := pow_le_pow_of_le_one r0.le r1 hj
  calc 1 / ‖sig ρ‖ ^ j ≤ 1 / ‖sig ρ‖ ^ 6 := one_div_le_one_div_of_le (by positivity) hle
    _ = ρ ^ 3 := by rw [h6]; field_simp

end consts

/-! ### The clock order is at least 7 -/

lemma cong_ge_seven (m : ℤ) (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k) (hc : Cong1 m k) : 7 ≤ k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c1, c2, c3⟩ := hc
  interval_cases k
  · have e : (pw 1).2.1 = 1 := rfl
    rw [e] at c2; have := Int.le_of_dvd one_pos c2; omega
  · have e : (pw 2).2.2 = 1 := rfl
    rw [e] at c3; have := Int.le_of_dvd one_pos c3; omega
  · have e : (pw 3).2.1 = 1 := rfl
    rw [e] at c2; have := Int.le_of_dvd one_pos c2; omega
  · have e : (pw 4).2.1 = 1 := rfl
    rw [e] at c2; have := Int.le_of_dvd one_pos c2; omega
  · have e : (pw 5).2.1 = 1 := rfl
    rw [e] at c2; have := Int.le_of_dvd one_pos c2; omega
  · have e : (pw 6).2.2 = 1 := rfl
    rw [e] at c3; have := Int.le_of_dvd one_pos c3; omega

lemma evK_of_cong {K : Type*} [CommRing K] (θ : K) (m : ℤ) (k : ℕ) (p1 p2 p3 : ℤ)
    (hp1 : (pw k).1 - 1 = m * p1) (hp2 : (pw k).2.1 = m * p2) (hp3 : (pw k).2.2 = m * p3) :
    evK θ (pw k) = 1 + m * evK θ (p1, p2, p3) := by
  have e1 : ((pw k).1 : K) = 1 + m * p1 := by
    have : (pw k).1 = 1 + m * p1 := by linarith
    rw [this]; push_cast; ring
  have e2 : ((pw k).2.1 : K) = m * p2 := by rw [hp2]; push_cast; ring
  have e3 : ((pw k).2.2 : K) = m * p3 := by rw [hp3]; push_cast; ring
  simp only [evK]; rw [e1, e2, e3]; ring

/-! ### The backward walk -/

/-- The discrepancy `w_j = y_{k-j} - x/ρ^j`. -/
noncomputable def wv (ρ x : ℝ) (k j : ℕ) : ℝ := (tick ρ)^[k - j] x - x / ρ ^ j

section chain
variable {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
include h h1 hx0 hx1

lemma chain (m : ℤ) (hm : (m : ℝ) * x = 1) (k : ℕ) (hc : Cong1 m k) (j : ℕ) (hj : j ≤ k) :
    ∃ u : Tri, evK ρ u = wv ρ x k j ∧ evK (sig ρ) u = zs ρ x (k - j) - x / sig ρ ^ j := by
  have hρ0 : ρ ≠ 0 := by positivity
  have hσ0 := sig_ne_zero h h1
  induction j with
  | zero =>
    obtain ⟨t, ht, hz⟩ := joint_form h h1 hx0 hx1 k
    obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩, ⟨p3, hp3⟩⟩ := hc
    refine ⟨(p1, p2, p3) - t, ?_, ?_⟩
    · rw [evK_sub, wv, Nat.sub_zero, ht, pow_eq_evK h k, evK_of_cong ρ m k p1 p2 p3 hp1 hp2 hp3]
      have : (m : ℝ) * x * evK ρ (p1, p2, p3) = evK ρ (p1, p2, p3) := by rw [hm, one_mul]
      simp only [pow_zero, div_one]
      linear_combination -this
    · have hmC : (m : ℂ) * (x : ℂ) = 1 := by exact_mod_cast hm
      rw [evK_sub, Nat.sub_zero, hz, pow_eq_evK (sig_cubic h h1) k,
        evK_of_cong (sig ρ) m k p1 p2 p3 hp1 hp2 hp3]
      have : (m : ℂ) * x * evK (sig ρ) (p1, p2, p3) = evK (sig ρ) (p1, p2, p3) := by
        rw [hmC, one_mul]
      simp only [pow_zero, div_one]
      linear_combination -this
  | succ j ih =>
    obtain ⟨u, hu, hv⟩ := ih (by omega)
    have hkj : k - j = (k - (j + 1)) + 1 := by omega
    refine ⟨invρ (u + (dig ρ x (k - (j + 1)), 0, 0)), ?_, ?_⟩
    · apply mul_left_cancel₀ hρ0
      rw [evK_invρ h, evK_add, evK_digit, hu, wv, wv, hkj, iter_succ]
      field_simp
      ring
    · apply mul_left_cancel₀ hσ0
      rw [evK_invρ (sig_cubic h h1), evK_add, evK_digit, hv, hkj]
      simp only [zs]
      field_simp
      ring

lemma wv_succ (k j : ℕ) (hj : j + 1 ≤ k) :
    wv ρ x k (j + 1) = (wv ρ x k j + dig ρ x (k - (j + 1))) / ρ := by
  have hρ0 : ρ ≠ 0 := by positivity
  have hkj : k - j = (k - (j + 1)) + 1 := by omega
  rw [wv, wv, hkj, iter_succ]
  field_simp
  ring

/-- **The window.** For `x ≤ 1/61` and `j ≤ 6`, a nonzero discrepancy lies in
`[400/1681, 3321/3721]`. -/
lemma window (hx61 : x ≤ 1 / 61) (m : ℤ) (hm : (m : ℝ) * x = 1) (k : ℕ) (hc : Cong1 m k)
    (j : ℕ) (hj : j ≤ 6) (hjk : j ≤ k) (hne : wv ρ x k j ≠ 0) :
    400 / 1681 ≤ wv ρ x k j ∧ wv ρ x k j ≤ 3321 / 3721 := by
  obtain ⟨u, hu, hv⟩ := chain h h1 hx0 hx1 m hm k hc j hjk
  have hw := rho_window h h1
  have hρ3 : ρ ^ 3 < 233 / 100 := by rw [h]; linarith
  have r1 := norm_sig_le_one h h1
  have r0 := norm_sig_pos h h1
  -- conjugate bound
  have hes := es_bound h h1 hx0 hx1 (r5_le h h1) (k - j)
  have hpow : ‖sig ρ ^ (k - j) * (x : ℂ)‖ ≤ x := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
    exact mul_le_of_le_one_left hx0 (pow_le_one₀ r0.le r1)
  have hdiv : ‖(x : ℂ) / sig ρ ^ j‖ ≤ x * ρ ^ 3 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (inv_norm_pow_le h h1 j hj) hx0
  have hC : ‖evK (sig ρ) u‖ ≤ 41 / 20 := by
    rw [hv]
    have e : zs ρ x (k - j) - ↑x / sig ρ ^ j =
        (zs ρ x (k - j) - sig ρ ^ (k - j) * x) + sig ρ ^ (k - j) * x - ↑x / sig ρ ^ j := by ring
    rw [e]
    calc ‖(zs ρ x (k - j) - sig ρ ^ (k - j) * x) + sig ρ ^ (k - j) * x - ↑x / sig ρ ^ j‖
        ≤ ‖zs ρ x (k - j) - sig ρ ^ (k - j) * x‖ + ‖sig ρ ^ (k - j) * (x : ℂ)‖ +
            ‖(x : ℂ) / sig ρ ^ j‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ 199 / 100 + x + x * ρ ^ 3 := by gcongr
      _ ≤ 41 / 20 := by nlinarith
  -- real range
  obtain ⟨y0, y1⟩ := iter_mem ρ x hx0 hx1 (k - j)
  have hρj : 1 ≤ ρ ^ j := one_le_pow₀ h1.le
  have hxj0 : 0 ≤ x / ρ ^ j := by positivity
  have hxj1 : x / ρ ^ j ≤ x := div_le_self hx0 hρj
  have wlo : -x ≤ wv ρ x k j := by rw [wv]; linarith
  have whi : wv ρ x k j < 1 := by
    rw [wv]
    have : 0 < x / ρ ^ j ∨ x / ρ ^ j = 0 := hxj0.lt_or_eq.symm.elim (fun e => Or.inr e.symm) Or.inl
    rcases this with hp | hz
    · linarith
    · linarith
  -- lower bound from the norm
  have hu0 : u ≠ (0, 0, 0) := by
    intro e; apply hne; rw [← hu, e]; simp [evK]
  have nb := norm_bound h h1 u hu0
  rw [hu] at nb
  have hsq : ‖evK (sig ρ) u‖ ^ 2 ≤ (41 / 20) ^ 2 := by
    gcongr
  have habs : 400 / 1681 ≤ |wv ρ x k j| := by
    by_contra hlt
    push Not at hlt
    have a1 := mul_le_mul_of_nonneg_left hsq (abs_nonneg (wv ρ x k j))
    have a2 : |wv ρ x k j| * (41 / 20) ^ 2 < 1 := by nlinarith
    linarith
  have hpos : 0 < wv ρ x k j := by
    rcases le_or_gt (wv ρ x k j) 0 with hle | hgt
    · rw [abs_of_nonpos hle] at habs; linarith
    · exact hgt
  refine ⟨by rwa [abs_of_pos hpos] at habs, ?_⟩
  -- upper bound from the norm of 1 - u
  have hv0 : (1, 0, 0) - u ≠ ((0, 0, 0) : Tri) := by
    intro e
    have := congrArg (evK ρ) e
    rw [evK_sub, evK_one, hu] at this
    simp [evK] at this
    linarith
  have nb2 := norm_bound h h1 _ hv0
  simp only [evK_sub, evK_one, hu] at nb2
  have hC2 : ‖(1 : ℂ) - evK (sig ρ) u‖ ≤ 61 / 20 := by
    calc ‖(1 : ℂ) - evK (sig ρ) u‖ ≤ ‖(1 : ℂ)‖ + ‖evK (sig ρ) u‖ := norm_sub_le _ _
      _ ≤ 61 / 20 := by rw [norm_one]; linarith
  have hsq2 : ‖(1 : ℂ) - evK (sig ρ) u‖ ^ 2 ≤ (61 / 20) ^ 2 := by gcongr
  have h1w : 0 < 1 - wv ρ x k j := by linarith
  rw [abs_of_pos h1w] at nb2
  by_contra hgt
  push Not at hgt
  have : 1 - wv ρ x k j < 400 / 3721 := by linarith
  have a1 := mul_le_mul_of_nonneg_left hsq2 h1w.le
  have a2 : (1 - wv ρ x k j) * (61 / 20) ^ 2 < 1 := by nlinarith
  linarith

/-- **Main lemma.** For `x = 1/m` with `m ≥ 61`, every clock return is a tick return. -/
lemma return_of_cong (hx61 : x ≤ 1 / 61) (m : ℤ) (hm2 : 2 ≤ m) (hm : (m : ℝ) * x = 1)
    (k : ℕ) (hk : 0 < k) (hc : Cong1 m k) : (tick ρ)^[k] x = x := by
  have hk7 := cong_ge_seven m hm2 k hk hc
  have hw := rho_window h h1
  have hρ0 : 0 < ρ := by linarith
  by_contra hne
  have hw0 : wv ρ x k 0 ≠ 0 := by
    rw [wv, Nat.sub_zero, pow_zero, div_one]; exact sub_ne_zero.mpr hne
  -- each step j < 5: the digit is 0 and w_{j+1} = w_j / ρ, staying nonzero
  have step : ∀ j, j < 5 → wv ρ x k j ≠ 0 →
      wv ρ x k (j + 1) = wv ρ x k j / ρ ∧ wv ρ x k (j + 1) ≠ 0 := by
    intro j hj hwj
    obtain ⟨lo, hi⟩ := window h h1 hx0 hx1 hx61 m hm k hc j (by omega) (by omega) hwj
    have hs := wv_succ h h1 hx0 hx1 k j (by omega)
    rcases dig_mem h h1 hx0 hx1 (k - (j + 1)) with hd | hd
    · rw [hd, Int.cast_zero, add_zero] at hs
      refine ⟨hs, ?_⟩
      rw [hs]; exact div_ne_zero hwj hρ0.ne'
    · exfalso
      rw [hd, Int.cast_one] at hs
      have hne' : wv ρ x k (j + 1) ≠ 0 := by
        rw [hs]; exact div_ne_zero (by linarith) hρ0.ne'
      obtain ⟨_, hi'⟩ := window h h1 hx0 hx1 hx61 m hm k hc (j + 1) (by omega) (by omega) hne'
      rw [hs, div_le_iff₀ hρ0] at hi'
      nlinarith
  have chainw : ∀ j, j ≤ 5 → wv ρ x k j = wv ρ x k 0 / ρ ^ j ∧ wv ρ x k j ≠ 0 := by
    intro j hj
    induction j with
    | zero => simp [hw0]
    | succ j ih =>
      obtain ⟨e, ne⟩ := ih (by omega)
      obtain ⟨e', ne'⟩ := step j (by omega) ne
      refine ⟨?_, ne'⟩
      rw [e', e, pow_succ, div_div]
  obtain ⟨e5, ne5⟩ := chainw 5 le_rfl
  obtain ⟨lo5, _⟩ := window h h1 hx0 hx1 hx61 m hm k hc 5 (by omega) (by omega) ne5
  obtain ⟨_, hi0⟩ := window h h1 hx0 hx1 hx61 m hm k hc 0 (by omega) (by omega) hw0
  have h5 : (4079 / 1000 : ℝ) < ρ ^ 5 := by rw [rho_pow5 h h1]; nlinarith
  rw [e5, le_div_iff₀ (by positivity)] at lo5
  nlinarith

end chain

/-! ## The `m ≤ 60` certificates and the every-`m` congruence -/

/-- The value `u + v ρ + w ρ²` of a triple (same as `evK ρ`). -/
noncomputable def ev (ρ : ℝ) (t : Tri) : ℝ := t.1 + t.2.1 * ρ + t.2.2 * ρ ^ 2

lemma ev_mulρ {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (t : Tri) : ev ρ (mulρ t) = ρ * ev ρ t :=
  evK_mulρ h t

lemma pow_eq_ev {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (k : ℕ) : ρ ^ k = ev ρ (pw k) := pow_eq_evK h k

theorem ev_eq_zero {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (t : Tri) (h0 : ev ρ t = 0) : t = (0, 0, 0) :=
  evK_eq_zero h t h0

/-- After `k` ticks, `x` has become `ρ^k x` minus an element of `ℤ[ρ]`. -/
lemma iterate_form {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (x : ℝ) (k : ℕ) :
    ∃ t : Tri, (tick ρ)^[k] x = ρ ^ k * x - ev ρ t := by
  induction k with
  | zero => exact ⟨(0, 0, 0), by simp [ev]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨mulρ t + (⌊ρ * (tick ρ)^[k] x⌋, 0, 0), ?_⟩
    rw [Function.iterate_succ_apply', ht]
    have e : ev ρ (mulρ t + (⌊ρ * (ρ ^ k * x - ev ρ t)⌋, 0, 0)) =
        ρ * ev ρ t + ⌊ρ * (ρ ^ k * x - ev ρ t)⌋ := by
      rw [← ev_mulρ h]
      obtain ⟨u, v, w⟩ := mulρ t
      simp only [ev, Prod.mk_add_mk]
      push_cast
      ring
    rw [e, tick]
    ring

/-- **Every return time of `a/m` under the cubic tick is a return time of the
finite clock `ℤ[ρ]/m`** (all `m ≥ 1`, all `a` coprime to `m`). -/
theorem period_forces_congruence {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (m a : ℤ) (hm : m ≠ 0)
    (hcop : IsCoprime a m) (k : ℕ) (hk : (tick ρ)^[k] ((a : ℝ) / m) = (a : ℝ) / m) :
    Cong1 m k := by
  obtain ⟨t, ht⟩ := iterate_form h ((a : ℝ) / m) k
  rw [ht, pow_eq_ev h] at hk
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  unfold Cong1
  generalize pw k = s at hk ⊢
  obtain ⟨P, Q, R⟩ := s
  obtain ⟨u, v, w⟩ := t
  have key : ev ρ (a * (P - 1) - m * u, a * Q - m * v, a * R - m * w) = 0 := by
    simp only [ev] at hk ⊢
    field_simp at hk
    push_cast
    linear_combination hk
  have hz := ev_eq_zero h _ key
  simp only [Prod.mk.injEq] at hz
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, ?_⟩ <;> apply hcop.symm.dvd_of_dvd_mul_left
  · exact ⟨u, by linarith⟩
  · exact ⟨v, by linarith⟩
  · exact ⟨w, by linarith⟩

/-! ### Kernel certificates

The orbit of `1/m` stays in `(1/m) ℤ[ρ]`; its state is a triple. A step multiplies
by `ρ` and subtracts the digit `d`; the digit is correct when the new value lies
in `[0, m)`. That is checked with the rational bounds `L < ρ < U`. -/

/-- `L = 1.3247179572`, `U = 1.3247179573` (scaled by `D = 10¹⁰`). -/
def Ln : ℤ := 13247179572
def Un : ℤ := 13247179573
def Dn : ℤ := 10000000000

lemma rho_bounds {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) :
    (Ln : ℝ) < ρ * Dn ∧ ρ * Dn < (Un : ℝ) := by
  simp only [Ln, Un, Dn]
  push_cast
  constructor
  · by_contra hc
    have hc' : ρ ≤ 13247179572 / 10000000000 := by linarith [not_lt.mp hc]
    set L : ℝ := 13247179572 / 10000000000 with hL
    have e : L ^ 3 - L - 1 = (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : L ^ 3 - L - 1 < 0 := by rw [hL]; norm_num
    have hp : 0 ≤ (L - ρ) * (L ^ 2 + L * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · by_contra hc
    have hc' : 13247179573 / 10000000000 ≤ ρ := by linarith [not_lt.mp hc]
    set U : ℝ := 13247179573 / 10000000000 with hU
    have e : U ^ 3 - U - 1 = (U - ρ) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) := by linear_combination h
    have hn : 0 < U ^ 3 - U - 1 := by rw [hU]; norm_num
    have hp : 0 ≤ (ρ - U) * (U ^ 2 + U * ρ + ρ ^ 2 - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- Lower and upper bounds for one coefficient times a quantity in `[lo, hi]`. -/
def loT (v lo hi : ℤ) : ℤ := if 0 ≤ v then v * lo else v * hi
def hiT (v lo hi : ℤ) : ℤ := if 0 ≤ v then v * hi else v * lo

lemma loT_le (v lo hi : ℤ) (x : ℝ) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    (loT v lo hi : ℝ) ≤ v * x := by
  unfold loT
  split_ifs with hv
  · push_cast; exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast hv)
  · push_cast; exact mul_le_mul_of_nonpos_left h2 (by exact_mod_cast (not_le.mp hv).le)

lemma le_hiT (v lo hi : ℤ) (x : ℝ) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    v * x ≤ (hiT v lo hi : ℝ) := by
  unfold hiT
  split_ifs with hv
  · push_cast; exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hv)
  · push_cast; exact mul_le_mul_of_nonpos_left h1 (by exact_mod_cast (not_le.mp hv).le)

/-- `D² ·` (a lower bound for `ev ρ t`). -/
def lbD (t : Tri) : ℤ :=
  t.1 * Dn ^ 2 + loT t.2.1 (Ln * Dn) (Un * Dn) + loT t.2.2 (Ln ^ 2) (Un ^ 2)

/-- `D² ·` (an upper bound for `ev ρ t`). -/
def ubD (t : Tri) : ℤ :=
  t.1 * Dn ^ 2 + hiT t.2.1 (Ln * Dn) (Un * Dn) + hiT t.2.2 (Ln ^ 2) (Un ^ 2)

lemma sandwich {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) :
    ((Ln * Dn : ℤ) : ℝ) ≤ ρ * Dn * Dn ∧ ρ * Dn * Dn ≤ ((Un * Dn : ℤ) : ℝ) ∧
    ((Ln ^ 2 : ℤ) : ℝ) ≤ (ρ * Dn) ^ 2 ∧ (ρ * Dn) ^ 2 ≤ ((Un ^ 2 : ℤ) : ℝ) := by
  obtain ⟨hL, hU⟩ := rho_bounds h h1
  have hD : (0 : ℝ) ≤ Dn := by simp [Dn]
  have hL0 : (0 : ℝ) ≤ Ln := by simp [Ln]
  push_cast
  refine ⟨mul_le_mul_of_nonneg_right hL.le hD, mul_le_mul_of_nonneg_right hU.le hD, ?_, ?_⟩
  · exact pow_le_pow_left₀ hL0 hL.le 2
  · exact pow_le_pow_left₀ (hL0.trans hL.le) hU.le 2

lemma ev_scaled (ρ : ℝ) (t : Tri) :
    (Dn : ℝ) ^ 2 * ev ρ t = t.1 * Dn ^ 2 + t.2.1 * (ρ * Dn * Dn) + t.2.2 * (ρ * Dn) ^ 2 := by
  simp only [ev]; ring

lemma lbD_le {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (t : Tri) :
    (lbD t : ℝ) ≤ Dn ^ 2 * ev ρ t := by
  obtain ⟨a1, a2, a3, a4⟩ := sandwich h h1
  rw [ev_scaled]
  have := loT_le t.2.1 _ _ _ a1 a2
  have := loT_le t.2.2 _ _ _ a3 a4
  simp only [lbD]; push_cast; linarith

lemma le_ubD {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (t : Tri) :
    Dn ^ 2 * ev ρ t ≤ (ubD t : ℝ) := by
  obtain ⟨a1, a2, a3, a4⟩ := sandwich h h1
  rw [ev_scaled]
  have := le_hiT t.2.1 _ _ _ a1 a2
  have := le_hiT t.2.2 _ _ _ a3 a4
  simp only [ubD]; push_cast; linarith

/-- One certified tick: digit from the lower bound, then the new state. -/
def next (m : ℤ) (t : Tri) : Tri :=
  let s := mulρ t
  let d := lbD s / (m * Dn ^ 2)
  (s.1 - d * m, s.2.1, s.2.2)

/-- The new state's value lies strictly inside `(0, m)`. -/
def valid (m : ℤ) (t : Tri) : Bool := decide (0 < lbD t) && decide (ubD t < m * Dn ^ 2)

/-- Run `n` certified ticks from `t` and land on `(1, 0, 0)`. -/
def checkFrom (m : ℤ) : ℕ → Tri → Bool
  | 0, t => decide (t = (1, 0, 0))
  | n + 1, t => valid m (next m t) && checkFrom m n (next m t)

lemma tick_next {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℤ) (hm : 0 < m) (t : Tri)
    (hv : valid m (next m t) = true) : tick ρ (ev ρ t / m) = ev ρ (next m t) / m := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hlo, hhi⟩ := hv
  have hD : (0 : ℝ) < (Dn : ℝ) ^ 2 := by simp [Dn]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have lo := lbD_le h h1 (next m t)
  have hi := le_ubD h h1 (next m t)
  have hlo' : (0 : ℝ) < lbD (next m t) := by exact_mod_cast hlo
  have hhi' : (ubD (next m t) : ℝ) < m * Dn ^ 2 := by exact_mod_cast hhi
  have v0 : 0 < ev ρ (next m t) := by nlinarith
  have v1 : ev ρ (next m t) < m := by nlinarith
  set d := lbD (mulρ t) / (m * Dn ^ 2) with hd
  have hsplit : ρ * (ev ρ t / m) = d + ev ρ (next m t) / m := by
    rw [mul_div_assoc', ← ev_mulρ h]
    simp only [next, ev, ← hd]
    obtain ⟨a, b, c⟩ := mulρ t
    field_simp
    push_cast
    ring
  have hfl : ⌊ρ * (ev ρ t / m)⌋ = d := by
    rw [Int.floor_eq_iff, hsplit]
    constructor
    · have : 0 ≤ ev ρ (next m t) / m := div_nonneg v0.le hmR.le
      linarith
    · have : ev ρ (next m t) / m < 1 := (div_lt_one hmR).mpr v1
      linarith
  rw [tick, hfl, hsplit]
  ring

theorem checkFrom_sound {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℤ) (hm : 0 < m) :
    ∀ (n : ℕ) (t : Tri), checkFrom m n t = true → (tick ρ)^[n] (ev ρ t / m) = 1 / m := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simp only [checkFrom, decide_eq_true_eq] at ht
    subst ht
    simp [ev]
  | succ n ih =>
    intro t ht
    simp only [checkFrom, Bool.and_eq_true] at ht
    rw [Function.iterate_succ_apply, tick_next h h1 m hm t ht.1]
    exact ih _ ht.2

/-- The finite clock: `ρ^k mod m` by iteration with reduction. -/
def pwMod (m : ℤ) : ℕ → Tri
  | 0 => (1 % m, 0, 0)
  | k + 1 => let s := mulρ (pwMod m k); (s.1 % m, s.2.1 % m, s.2.2 % m)

lemma pwMod_eq (m : ℤ) (k : ℕ) :
    pwMod m k = ((pw k).1 % m, (pw k).2.1 % m, (pw k).2.2 % m) := by
  induction k with
  | zero => simp [pwMod, pw]
  | succ k ih =>
    simp only [pwMod, pw, mulρ, ih, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · exact Int.emod_emod_of_dvd _ (dvd_refl m)
    · rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m),
        Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod]
    · exact Int.emod_emod_of_dvd _ (dvd_refl m)

lemma cong1_iff_pwMod (m : ℤ) (k : ℕ) :
    Cong1 m k ↔ pwMod m k = (1 % m, 0, 0) := by
  rw [pwMod_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (Int.modEq_iff_dvd.2 h1).symm
    · exact Int.emod_eq_zero_of_dvd h2
    · exact Int.emod_eq_zero_of_dvd h3
  · intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    exact ⟨Int.modEq_iff_dvd.1 (show (pw k).1 ≡ 1 [ZMOD m] from h1).symm,
      Int.dvd_of_emod_eq_zero h2, Int.dvd_of_emod_eq_zero h3⟩

/-- One step of the finite clock (multiply by `ρ`, reduce mod `m`). -/
def stepMod (m : ℤ) (t : Tri) : Tri := let s := mulρ t; (s.1 % m, s.2.1 % m, s.2.2 % m)

lemma pwMod_succ (m : ℤ) (k : ℕ) : pwMod m (k + 1) = stepMod m (pwMod m k) := rfl

/-- Walk the finite clock `n` more steps from time `k` (state `t`): no return before
the end, a return at the end. Linear in `n`. -/
def firstRet (m : ℤ) : ℕ → Tri → Bool
  | 0, t => decide (t = (1 % m, 0, 0))
  | n + 1, t => decide (t ≠ (1 % m, 0, 0)) && firstRet m n (stepMod m t)

lemma firstRet_sound (m : ℤ) : ∀ (n k : ℕ), firstRet m n (pwMod m k) = true →
    (∀ j, k ≤ j → j < k + n → pwMod m j ≠ (1 % m, 0, 0)) ∧ pwMod m (k + n) = (1 % m, 0, 0) := by
  intro n
  induction n with
  | zero =>
    intro k h
    simp only [firstRet, decide_eq_true_eq] at h
    exact ⟨fun j h1 h2 => by omega, h⟩
  | succ n ih =>
    intro k h
    simp only [firstRet, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← pwMod_succ] at h
    obtain ⟨h1, h2⟩ := ih (k + 1) h.2
    refine ⟨fun j hj1 hj2 => ?_, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h2⟩
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
    · exact h.1
    · exact h1 j hlt (by omega)

/-- First return of the finite clock: no return at `1, …, o-1`, return at `o`. -/
def ordCheck (m : ℤ) (o : ℕ) : Bool := firstRet m (o - 1) (pwMod m 1)

lemma ordCheck_sound (m : ℤ) (o : ℕ) (ho : 0 < o) (h : ordCheck m o = true) :
    Cong1 m o ∧ ∀ k, 0 < k → k < o → ¬ Cong1 m k := by
  obtain ⟨h1, h2⟩ := firstRet_sound m (o - 1) 1 h
  rw [show 1 + (o - 1) = o by omega] at h2
  refine ⟨(cong1_iff_pwMod m o).2 h2, fun k hk hko hc => ?_⟩
  exact h1 k hk (by omega) ((cong1_iff_pwMod m k).1 hc)

/-- **The clock match for one modulus**: given the two kernel-checked certificates,
the least return time of `1/m` under the cubic tick equals the least return time of
the finite clock `ℤ[ρ]/m`, and both equal `o`. -/
theorem clock_match_of_certs {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ) (o : ℕ)
    (hm : 0 < m) (ho : 0 < o) (hc : checkFrom m o (1, 0, 0) = true)
    (hord : ordCheck m o = true) :
    IsLeast {k : ℕ | 0 < k ∧ (tick ρ)^[k] (1 / (m : ℝ)) = 1 / m} o ∧
    IsLeast {k : ℕ | 0 < k ∧ Cong1 m k} o := by
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  obtain ⟨hco, hmin⟩ := ordCheck_sound m o ho hord
  have hret : (tick ρ)^[o] (1 / (m : ℝ)) = 1 / m := by
    have := checkFrom_sound h h1 (m : ℤ) hmZ o (1, 0, 0) hc
    simpa [ev] using this
  have lower : ∀ k, 0 < k → Cong1 m k → o ≤ k := fun k hk hc' => by
    by_contra hlt
    exact hmin k hk (by omega) hc'
  refine ⟨⟨⟨ho, hret⟩, fun k ⟨hk, hk'⟩ => lower k hk ?_⟩, ⟨⟨ho, hco⟩, fun k ⟨hk, hk'⟩ => lower k hk hk'⟩⟩
  have := period_forces_congruence h (m : ℤ) 1 hmZ.ne' isCoprime_one_left k
  push_cast at this
  exact this hk'

/-- The certificate table: `(m, o)` with `o = ord_m(ρ)`, for `m = 2, …, 60`. -/
def table : List (ℕ × ℕ) :=
  [(2, 7), (3, 13), (4, 14), (5, 24), (6, 91), (7, 48), (8, 28), (9, 39), (10, 168), (11, 120), (12, 182), (13, 183), (14, 336), (15, 312), (16, 56), (17, 288), (18, 273), (19, 180), (20, 168), (21, 624), (22, 840), (23, 506), (24, 364), (25, 120), (26, 1281), (27, 117), (28, 336), (29, 871), (30, 2184), (31, 993), (32, 112), (33, 1560), (34, 2016), (35, 48), (36, 546), (37, 1368), (38, 1260), (39, 2379), (40, 168), (41, 1723), (42, 4368), (43, 231), (44, 840), (45, 312), (46, 3542), (47, 2257), (48, 728), (49, 336), (50, 840), (51, 3744), (52, 2562), (53, 1404), (54, 819), (55, 120), (56, 336), (57, 2340), (58, 6097), (59, 58), (60, 2184)]

theorem table_certs :
    table.all (fun p => checkFrom (p.1 : ℤ) p.2 (1, 0, 0) && ordCheck (p.1 : ℤ) p.2) = true := by
  decide +kernel

/-- **Clock match, `m = 2, …, 60`.** For each listed `(m, o)`, the least return time of
`1/m` under the cubic tick is `o`, and so is the least `k > 0` with `ρ^k ≡ 1 (mod m)`. -/
theorem clock_match_table {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) :
    ∀ p ∈ table,
      IsLeast {k : ℕ | 0 < k ∧ (tick ρ)^[k] (1 / (p.1 : ℝ)) = 1 / p.1} p.2 ∧
      IsLeast {k : ℕ | 0 < k ∧ Cong1 p.1 k} p.2 := by
  intro p hp
  have hall := table_certs
  rw [List.all_eq_true] at hall
  have hpc := hall p hp
  simp only [Bool.and_eq_true] at hpc
  have hpos : 0 < p.1 ∧ 0 < p.2 := by
    have hall' : table.all (fun q => decide (0 < q.1) && decide (0 < q.2)) = true := by decide
    rw [List.all_eq_true] at hall'
    simpa using hall' p hp
  exact clock_match_of_certs h h1 p.1 p.2 hpos.1 hpos.2 hpc.1 hpc.2

/-! ## The clock exists for every `m` (pigeonhole) -/

lemma invρ_mulρ (t : Tri) : invρ (mulρ t) = t := by
  obtain ⟨u, v, w⟩ := t; simp [invρ, mulρ]

/-- Componentwise congruence of triples mod `m`. -/
def TriCong (m : ℤ) (s t : Tri) : Prop :=
  m ∣ t.1 - s.1 ∧ m ∣ t.2.1 - s.2.1 ∧ m ∣ t.2.2 - s.2.2

lemma TriCong.invρ {m : ℤ} {s t : Tri} (hc : TriCong m s t) : TriCong m (invρ s) (invρ t) := by
  obtain ⟨a, b, c⟩ := hc
  refine ⟨?_, c, a⟩
  show m ∣ (t.2.1 - t.1) - (s.2.1 - s.1)
  have e : (t.2.1 - t.1) - (s.2.1 - s.1) = (t.2.1 - s.2.1) - (t.1 - s.1) := by ring
  rw [e]; exact dvd_sub b a

lemma cong_of_tricong (m : ℤ) : ∀ i j : ℕ, i < j → TriCong m (pw i) (pw j) → Cong1 m (j - i)
  | 0, j, _, hc => by
    obtain ⟨a, b, c⟩ := hc
    simp only [pw, sub_zero] at a b c
    exact ⟨a, b, c⟩
  | i + 1, j + 1, hij, hc => by
    have hc' : TriCong m (pw i) (pw j) := by
      have := hc.invρ
      simpa only [pw, invρ_mulρ] using this
    have := cong_of_tricong m i j (by omega) hc'
    rwa [show j + 1 - (i + 1) = j - i by omega]
  | _ + 1, 0, hij, _ => absurd hij (by omega)

/-- **The finite clock `ℤ[ρ]/m` returns for every `m ≥ 1`.** -/
theorem clock_exists (m : ℕ) (hm : 0 < m) : ∃ k, 0 < k ∧ Cong1 m k := by
  have : NeZero m := ⟨by omega⟩
  let f : ℕ → ZMod m × ZMod m × ZMod m := fun k => ((pw k).1, (pw k).2.1, (pw k).2.2)
  obtain ⟨i, j, hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ a b : ℕ, f a = f b → TriCong m (pw a) (pw b) := by
    intro a b e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e1,
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e2,
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e3⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨j - i, by omega, cong_of_tricong m i j hlt (key i j hf)⟩
  · exact ⟨i - j, by omega, cong_of_tricong m j i hgt (key j i hf.symm)⟩

/-! ## The clock match for every `m` -/

/-- **For `m ≥ 61` the return times coincide exactly**: `T^k(1/m) = 1/m` iff
`ρ^k ≡ 1 (mod m ℤ[ρ])`, for every `k > 0`. -/
theorem returns_iff_clock {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ) (hm : 61 ≤ m)
    (k : ℕ) (hk : 0 < k) :
    (tick ρ)^[k] (1 / (m : ℝ)) = 1 / m ↔ Cong1 m k := by
  have hmR : (61 : ℝ) ≤ m := by exact_mod_cast hm
  have hmZ : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
  constructor
  · intro hr
    have := period_forces_congruence h (m : ℤ) 1 hmZ.ne' isCoprime_one_left k
    push_cast at this
    exact this hr
  · intro hc
    have hx0 : (0 : ℝ) ≤ 1 / m := by positivity
    have hx1 : 1 / (m : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hx61 : 1 / (m : ℝ) ≤ 1 / 61 := one_div_le_one_div_of_le (by norm_num) hmR
    have hmx : ((m : ℤ) : ℝ) * (1 / (m : ℝ)) = 1 := by
      push_cast; field_simp
    exact return_of_cong h h1 hx0 hx1 hx61 (m : ℤ) (by omega) hmx k hk hc

/-- **The clock match, every `m ≥ 2`.** The least return time of `1/m` under the cubic
tick equals the least `k > 0` with `ρ^k ≡ 1 (mod m ℤ[ρ])`. -/
theorem clock_match_all {ρ : ℝ} (h : ρ ^ 3 = ρ + 1) (h1 : 1 < ρ) (m : ℕ) (hm : 2 ≤ m) :
    ∃ o, IsLeast {k : ℕ | 0 < k ∧ (tick ρ)^[k] (1 / (m : ℝ)) = 1 / m} o ∧
      IsLeast {k : ℕ | 0 < k ∧ Cong1 m k} o := by
  by_cases hsmall : m ≤ 60
  · have hmem : ∀ n : Fin 61, 2 ≤ (n : ℕ) → ∃ p ∈ table, p.1 = n := by decide
    obtain ⟨p, hp, hpm⟩ := hmem ⟨m, by omega⟩ hm
    have := clock_match_table h h1 p hp
    simp only at hpm
    rw [hpm] at this
    exact ⟨p.2, this⟩
  · push Not at hsmall
    have hex := clock_exists m (by omega)
    classical
    let o := Nat.find hex
    have ho : 0 < o ∧ Cong1 m o := Nat.find_spec hex
    have hmin : ∀ k, 0 < k ∧ Cong1 m k → o ≤ k := fun k hk => Nat.find_min' hex hk
    have hset : {k : ℕ | 0 < k ∧ (tick ρ)^[k] (1 / (m : ℝ)) = 1 / m} =
        {k : ℕ | 0 < k ∧ Cong1 m k} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hk, hr⟩; exact ⟨hk, (returns_iff_clock h h1 m (by omega) k hk).mp hr⟩
      · rintro ⟨hk, hc⟩; exact ⟨hk, (returns_iff_clock h h1 m (by omega) k hk).mpr hc⟩
    have hL : IsLeast {k : ℕ | 0 < k ∧ Cong1 m k} o := ⟨ho, fun k hk => hmin k hk⟩
    exact ⟨o, by rw [hset]; exact hL, hL⟩

/-- Non-vacuity: the hypotheses `ρ³ = ρ + 1`, `1 < ρ` are met by a real number. -/
theorem exists_rho : ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧ 1 < ρ := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x - 1) 1) ((fun x : ℝ => x ^ 3 - x - 1) 2) by
      norm_num)
  refine ⟨r, by simp only at hr; linarith, lt_of_le_of_ne hr1 ?_⟩
  rintro rfl
  norm_num at hr

end PlasticClock

