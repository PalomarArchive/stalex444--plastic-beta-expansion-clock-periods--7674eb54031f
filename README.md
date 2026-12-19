# The return time of 1/m under the β-transformation of the plastic number

Let ρ ≈ 1.3247 be the real root of x³ = x + 1, the plastic number and the smallest Pisot number,
and let

  T x = ρ x − ⌊ρ x⌋

be its β-transformation on [0, 1). This repository proves, in Lean 4 with Mathlib, that for every
integer m ≥ 2 the fraction 1/m returns to itself under T after exactly as many steps as ρ needs to
return to 1 in the finite ring ℤ[ρ]/mℤ[ρ]:

  least k > 0 with T^k(1/m) = 1/m  =  least k > 0 with ρ^k ≡ 1 (mod m ℤ[ρ]).

The first values, for m = 2, 3, …, 12, are 7, 13, 14, 24, 91, 48, 28, 39, 168, 120, 182.

## 1. The compared statements (namespace `PlasticClock`)

Write "k is a clock time for m" when ρ^k = 1 + m (a + b ρ + c ρ²) for some integers a, b, c, that is
ρ^k ≡ 1 (mod m ℤ[ρ]) in the ℤ-basis 1, ρ, ρ² of ℤ[ρ]. The least clock time is the order of ρ in the
unit group of ℤ[ρ]/mℤ[ρ]. In Lean the tick is `fun x => Int.fract (ρ * x)`, and the hypotheses are
`ρ ^ 3 = ρ + 1` and `1 < ρ`.

1. `return_time_eq_clock_order`: for every m ≥ 2, the least return time of 1/m under T equals the
   least clock time for m.
2. `clock_time_is_return_time`: for every m ≥ 2, every clock time k for m is a return time,
   T^k(1/m) = 1/m.
3. `exists_plastic`: non-vacuity, a real ρ > 1 with ρ³ = ρ + 1 exists.

The converse of 2, that every return time is a clock time, is the standard half (section 2; its sources in section 4). It is
proved here for every reduced fraction a/m (`period_forces_congruence`) but not compared. With it,
the return times of 1/m are exactly the clock times (`returns_iff_clock_time_aux`, not compared).

The statements are about the numerator 1 only. They do not extend to every numerator: 3/4 returns
to itself after 28 steps, while the least clock time for 4 is 14. After 14 steps the orbit of 3/4 is
at 3/4 + ρ − ρ² ≈ 0.3198, a different purely periodic point congruent to 3/4 modulo ℤ[ρ]
(`sanity/periods_output.txt`, computed outside Lean).

## 2. The proof

**Return time implies clock time (the standard half).** If T^k(a/m) = a/m, then
ρ^k (a/m) − a/m is a sum of integer multiples of 1, ρ, ρ², so m divides a(ρ^k − 1) in ℤ[ρ], and, a
being coprime to m, ρ^k ≡ 1 (mod m). The independence of 1, ρ, ρ² over ℚ is proved from the
irreducibility of x³ − x − 1 (reduced mod 2).

**Clock time implies return time, m ≥ 61.** Fix a clock time k and run the orbit of x = 1/m
backwards. The discrepancy w_j = T^(k−j)(x) − x/ρ^j lies in ℤ[ρ], and w_0 = 0 is the claim.

* The digits of an orbit of T are 0 and 1, and after a digit 1 the next four digits are 0
  (`after_one`; the expansion of 1 in base ρ is 10001). This bounds the complex conjugate of w_j.
  Every clock time is at least 7 (`cong_ge_seven`), so the backward steps used below exist.
* The field norm of a nonzero w_j is a nonzero integer, so |w_j| · |σ(w_j)|² ≥ 1. Applied to w_j and
  to 1 − w_j, it confines every nonzero w_j (j ≤ 6) to the window [400/1681, 3321/3721]
  ≈ [0.238, 0.893].
* Going backwards, w_(j+1) = (w_j + d)/ρ with d the digit. A digit 1 would give at least
  (1 + 0.238)/ρ > 0.934, above the window; five digits 0 in a row would give at most
  0.893/ρ⁵ < 0.219, below it. So w_0 = 0.

**m = 2, …, 60.** A table of 59 certificates checked by `decide +kernel` (no `native_decide`):
for each m, stepping the orbit of 1/m with integer interval bounds for ρ confirms that it returns at
the listed step o, and stepping the powers of ρ modulo m confirms that o is the least clock time.
Since every return time is a clock time (the standard half), o is also the least return time.

**All return times.** For every m ≥ 2, both sets (return times, clock times) are closed under sums
and under differences, so each consists of the multiples of its least element; the least elements
agree, so the sets agree.

## 3. What is not claimed

* No equality for other numerators. The standard half holds for every reduced a/m, but the period of
  a/m can exceed the clock order (3/4 above).
* The compared statements do not answer the question of Vaz and Martins Rodrigues (2012) whether the
  period of a rational's expansion depends only on its denominator. The computation of section 1
  (outside Lean) shows that for ρ, with the numerator free, it does not.
* No statement for other Pisot numbers. The window argument uses ρ's constants (the digit rule
  10001 and |σ|⁵ ≤ 99/199).

## 4. Prior work

* **The setting.** The β-transformation is Rényi's (1957) and Parry's (1960). For a Pisot number
  every element of ℚ(β) ∩ [0, 1) has an eventually periodic expansion (Schmidt 1980, as quoted by Qu,
  Rao and Yang). Ito and Rao (2005) characterize the purely periodic points for every Pisot unit.
  Adamczewski, Frougny, Siegel and Steiner (2010) study which rationals are purely periodic, with
  the smallest Pisot number as their main example; their relation (2.1) is the algebra of the
  standard half above.
* **The quadratic case.** For quadratic Pisot units the period of a rational is the period of a
  linear recurrence modulo its denominator (Qu, Rao and Yang 2005, through a tiling of the plane).
  Before them, Schmidt (1980) studied the period length for β² = nβ + 1, as they report. The cubic analogues of their Lemma 2.3 and Theorem 1.2
  fail for ρ at 3/4.
* **The cubic case.** Vaz and Martins Rodrigues (2012) compare the two periods for Pisot units
  x^d − k₁x^(d−1) − … − k_d with k₁ ≥ … ≥ k_d = 1, show that the linear period divides the
  β-expansion period, and prove equality (their Proposition 2.4) for the tribonacci number, for
  every numerator, on rationals "in a neighborhood of zero" (their words); they report computations
  suggesting equality for every rational, and say the problem remains unsolved. ρ, with
  (k₁, k₂, k₃) = (0, 1, 1), is outside the family of their propositions, but inside the wider class
  their examples reach: their example β⁵ = β⁴ + β³ + 1 also breaks the ordering, gives a failure of
  equality at 1/2, and their remark that such failures are frequent when a coefficient is zero
  covers x³ − x − 1. ρ shows that kind of failure at 3/4, not at any 1/m.
* **Pure periodicity was known; the length is new.** Every rational below γ(ρ) ≈ 0.6667 (the value of
  Akiyama and Scheicher, recorded by Adamczewski, Frougny, Siegel and Steiner) has a purely periodic
  expansion, so every 1/m with m ≥ 2 was already known to return. What the entry adds is the length
  of the period.
* **Not found.** A source proving that the period of 1/m equals the order of the base modulo m for
  ρ, or for a family containing ρ, was what the search looked for, and none was found. Schmidt's
  paper and Ito and Rao's were known through quotations only, and the Vaz–Martins Rodrigues text
  was read in an extraction that dropped some words.
* **Motivation.** The OpenAI preprint "Simultaneous adelic comparison and arithmetic tensor geometry"
  compares the places of a number field simultaneously. The proof here also combines places of ℚ(ρ):
  the real place (the tick), the complex place (the conjugate bound) and the finite rings ℤ[ρ]/m.
  This is an analogy only; nothing in the proof uses the preprint.

## 5. Layout

* `Challenge.lean` — the three compared statements, with `sorry`; imports Mathlib only.
* `Solution.lean` — the same statements, proved.
* `PlasticClock/Basic.lean` — the clock match: the standard half, the window argument for m ≥ 61,
  the certificates for m ≤ 60, and the least-return-time theorem `clock_match_all`.
* `PlasticClock/Main.lean` — the restatement with `Int.fract` and explicit coordinates, and the
  passage from least return times to all return times.
* `PlasticClock/Controls.lean` — two controls, not compared: without ρ³ = ρ + 1 statement 2 fails
  (ρ = 3/2, m = 2, k = 1), and at m = 1 no return happens.
* `sanity/periods.py`, `sanity/periods_output.txt` — an independent check outside Lean with exact
  rational coordinates: the equality holds for m = 2, …, 150, and the case 3/4.
* `comparator.json`, `formalization.yaml`, `BUILD.txt` — the registry configuration, the metadata,
  and the build record with file hashes.

## 6. Build

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`lean-toolchain`,
`lake-manifest.json`).

```
lake exe cache get
lake build
```

`lake build` builds `PlasticClock`, `Challenge` and `Solution`. The warnings are the placeholders of
`Challenge.lean` and linter warnings in the proof modules. The compared statements depend on the
axioms `propext`, `Classical.choice` and `Quot.sound` only. The certificate table for m ≤ 60 is
the slow step (a rebuild of `PlasticClock.Basic` took about two minutes on the author's machine; `BUILD.txt`). `BUILD.txt` records the build, the axioms and a local run of the
registry's Comparator.

## 7. Authorship, production and licence

Stephanie Alexander. The Lean was developed with AI assistance (Anthropic Claude, in Claude Code)
under the author's direction. The shape of the argument for large m came from OpenAI ChatGPT, in a
chat with the author; its constants were re-derived here for the kernel. The prior-art check was made in
AI-assisted sessions and checked by separate audit passes; the builds and a local run of the
registry's Comparator were made on the author's machine. `formalization.yaml` (`automation`,
`review`) gives the account.

Licence: MIT (`LICENSE`).

## References

* B. Adamczewski, C. Frougny, A. Siegel, W. Steiner, Rational numbers with purely periodic
  β-expansion, Bull. London Math. Soc. 42 (2010) 538–552, doi:10.1112/blms/bdq019.
* S. Ito, H. Rao, Purely periodic β-expansions with Pisot unit base, Proc. Amer. Math. Soc. 133
  (2005) 953–964, doi:10.1090/S0002-9939-04-07794-9.
* W. Parry, On the β-expansions of real numbers, Acta Math. Acad. Sci. Hungar. 11 (1960) 401–416.
* Y. Qu, H. Rao, Y. Yang, Periods of β-expansions and linear recurrent sequences, Acta Arith. 120
  (2005) 27–37, doi:10.4064/aa120-1-2.
* A. Rényi, Representations for real numbers and their ergodic properties, Acta Math. Acad. Sci.
  Hungar. 8 (1957) 477–493.
* K. Schmidt, On periodic expansions of Pisot numbers and Salem numbers, Bull. London Math. Soc.
  12 (1980) 269–278, doi:10.1112/blms/12.4.269.
* S. Vaz, P. Martins Rodrigues, Periodicity of β-expansions for certain Pisot units, ESAIM: Proc. 36
  (2012) 48–60, doi:10.1051/proc/201236005.
* OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry, preprint, 14 December 2026,
  github.com/openai/math at b114a055eff859a44125453ac48797b1e16702db,
  `preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026`.
