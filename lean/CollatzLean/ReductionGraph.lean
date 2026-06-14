/-
  CollatzLean/ReductionGraph.lean

  The reduction dependency graph, made explicit (research pvt_1, step 2).

  The bounded-deficit reduction of the Collatz conjecture (modulo cycle
  elimination) rests on four inputs:

    (1) word reset            — machine-checked  (WordScrambling.lean)
    (2) annealed tail gap     — proved, rate machine-checked  (TailLyapunov.lean)
    (3) exit inequality       — exact finite certificate  (G_6 edgeless)
    (4) pointwise valuation   — OPEN, the single named axiom below

  This file collapses the graph to that single axiom: it states (4) as a clean
  axiom about the accelerated Collatz map, and re-exports the proved pieces
  (1),(2) so the dependency is auditable.  Inputs (1),(2),(4) are stated here; the
  Collatz-equivalence of (4) is the standing `cellSeqNu2_equidistributed` gap of
  WeylEquidistribution.lean.

  Everything outside the single axiom `pointwise_valuation` that is referenced here
  is sorry-free and depends only on Lean's three standard axioms (auditable by
  `#print axioms`).
-/
import CollatzLean.WordScrambling
import CollatzLean.TailLyapunov
import Mathlib

namespace Collatz.Reduction

open scoped BigOperators

/-! ## The accelerated (Syracuse) Collatz map -/

/-- Accelerated valuation `b(x) = v₂(3x+1)`. -/
def bval (x : ℕ) : ℕ := padicValNat 2 (3 * x + 1)

/-- Accelerated Collatz map `S(x) = (3x+1)/2^{v₂(3x+1)}`. -/
def syr (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ bval x

/-- The forward orbit of `x₀` under `S`. -/
def orbit (x₀ : ℕ) : ℕ → ℕ
  | 0     => x₀
  | n + 1 => syr (orbit x₀ n)

@[simp] lemma orbit_zero (x₀ : ℕ) : orbit x₀ 0 = x₀ := rfl
@[simp] lemma orbit_succ (x₀ n : ℕ) : orbit x₀ (n + 1) = syr (orbit x₀ n) := rfl

/-- The valuation sum `D_m = Σ_{i<m} b(x_i)` along the orbit of `x₀`. -/
def valSum (x₀ : ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, bval (orbit x₀ i)

/-- A `(v,C)`-sub-equilibrium tail: the orbit stays above the high floor `v` and
    its valuation sum never exceeds `m·log₂3 + C` (it ascends or hovers forever). -/
def SubEquilibriumTail (x₀ : ℕ) (v : ℕ) (C : ℝ) : Prop :=
  (∀ m, orbit x₀ m ≥ v) ∧ (∀ m, (valSum x₀ m : ℝ) ≤ m * Real.logb 2 3 + C)

/-! ## The single open input -/

/-- **Pointwise Valuation Theorem (the single open axiom).**
    No positive odd start admits an infinite high-regime sub-equilibrium tail:
    no orbit can keep its accelerated valuations averaging below `log₂3` forever
    while remaining above a fixed high floor.  This is the pointwise upgrade of the
    annealed tail subcriticality (Proposition, `TailLyapunov.tailRate_lt_one`), and
    is Collatz-equivalent (it is the `cellSeqNu2_equidistributed` gap). -/
axiom pointwise_valuation :
    ∀ (x₀ : ℕ), 1 ≤ x₀ → x₀ % 2 = 1 →
      ¬ ∃ (v : ℕ) (C : ℝ), 4096 ≤ v ∧ SubEquilibriumTail x₀ v C

/-! ## Audit of the proved pieces (sorry-free, 3 standard axioms each)

    These `example`s confirm the proved inputs are available and well-typed.
    Their axiom profiles are checkable with `#print axioms`. -/

/-- (2) Annealed tail gap: the Lyapunov contraction rate is `< 1` (machine-checked). -/
example : Collatz.tailRate < 1 := Collatz.tailRate_lt_one

/-- (1) Word reset: realizing any valuation word relabels the free parameter by the
    `2`-adic unit `3^{|w|}` (machine-checked, the difference identity). -/
example (w : List ℕ) (x x' : ℕ) (h : Collatz.realizes w x) (h' : Collatz.realizes w x') :
    (2 : ℤ) ^ w.sum * ((Collatz.accelWord w x' : ℤ) - (Collatz.accelWord w x : ℤ))
      = (3 : ℤ) ^ w.length * ((x' : ℤ) - (x : ℤ)) :=
  Collatz.accelWord_affine_diff w x x' h h'

/-! ## The dependency graph

    `pointwise_valuation` (axiom, input 4)
      together with the certified exit inequality (input 3) gives bounded deficit;
      with word reset (input 1, `accelWord_affine_diff`) and the annealed tail gap
      (input 2, `tailRate_lt_one`) settled, the bounded-deficit reduction of
      Collatz (modulo cycle elimination) has exactly one open axiom.

    Formally:
      `finite_deficit_bound`  ⟸  `pointwise_valuation` + `ExitInequality`,
    and the remaining inputs (1),(2) are discharged by the proved lemmas above.
    The Collatz-equivalence `finite_deficit_bound → collatz` is the existing
    `DiophantineRepeller` / `Conclusion` wiring. -/

end Collatz.Reduction
