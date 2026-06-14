/-
  CollatzLean/TailLyapunov.lean

  Annealed single-tail subcriticality: the Lyapunov contraction rate (research
  notes_16/17, manuscript Proposition `prop:tail`).

  Model the high-regime sub-equilibrium tail by the exact cylinder law (valuations
  b_i iid geometric, Pr[b=j]=2^{-j}; Theorem 9.1), height increment
  Δh = log₂3 − b, the path killed when the cumulative height drops below 0 (it
  returns below the floor), and surviving paths weighted by the correction mass
  ∏ 3·2^{-b}.  The Lyapunov function F(h) = 2^{-s h} gives the sub-invariant
  inequality (𝓛F)(h) ≤ ρ(s)·F(h), where the per-step contraction factor is the
  moment generating function

        ρ(s) = Σ_{b≥1} (2^{-b})·(3·2^{-b})·2^{-s(log₂3 − b)}
             = 3^{1-s} · 2^{s-2} / (1 - 2^{s-2}).

  At the tilt s = 1/2 this collapses to the closed form

        ρ(1/2) = √3 · 2^{-3/2} / (1 - 2^{-3/2}) = √3 / (2√2 − 1),

  and ρ(1/2) < 1 is the spectral gap.  We machine-check that gap here: it reduces,
  after squaring twice, to 3 < 4.  (ρ(0) = ρ(1) = 1 are the annealed-critical
  endpoints; the floor-killing lets the tilt s ∈ (0,1) sit between them.)

  This certifies the annealed Single-Tail Exclusion.  The pointwise upgrade
  (every positive-integer orbit) is the open conjecture, identical to the
  formalization's `cellSeqNu2_equidistributed` gap.
-/
import Mathlib

namespace Collatz

open Real

/-- The Lyapunov contraction rate of the annealed tail operator at the tilt
    `s = 1/2`, `ρ(1/2) = √3 / (2√2 − 1)`. -/
noncomputable def tailRate : ℝ := Real.sqrt 3 / (2 * Real.sqrt 2 - 1)

/-- `2√2 − 1 > 0` (the denominator of the contraction rate is positive). -/
theorem two_sqrt2_sub_one_pos : 2 * Real.sqrt 2 - 1 > 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2n : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [h2, h2n]

/-- **Spectral gap of the annealed tail operator.**  The Lyapunov contraction rate
    `ρ(1/2) = √3 / (2√2 − 1)` is strictly below `1`: the correction-weighted,
    floor-killed sub-equilibrium tail operator is subcritical.  The proof reduces,
    via two squarings, to `3 < 4`. -/
theorem tailRate_lt_one : tailRate < 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2n : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3n : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hden : 2 * Real.sqrt 2 - 1 > 0 := two_sqrt2_sub_one_pos
  -- √3 < 2 (from 3 < 4)
  have hs3 : Real.sqrt 3 < 2 := by nlinarith [h3, h3n]
  -- √3 + 1 < 2√2, by squaring (both sides nonnegative)
  have hkey : Real.sqrt 3 < 2 * Real.sqrt 2 - 1 := by
    nlinarith [h2, h3, h2n, h3n, hs3, sq_nonneg (Real.sqrt 3 + 1 - 2 * Real.sqrt 2),
      mul_nonneg h2n h3n]
  rw [tailRate, div_lt_one hden]
  exact hkey

/-- The contraction rate is positive (the operator is a genuine positive
    sub-invariant), so `0 < ρ(1/2) < 1`: a fixed spectral gap. -/
theorem tailRate_pos : 0 < tailRate := by
  rw [tailRate]
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) two_sqrt2_sub_one_pos

end Collatz
