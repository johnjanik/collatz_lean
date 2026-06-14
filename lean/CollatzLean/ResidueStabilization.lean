/-
  CollatzLean/ResidueStabilization.lean

  Residue-stabilization reformulation of the pointwise valuation theorem
  (research pvt_3, step 7).

  An infinite valuation word is realized by a positive integer x₀ iff its canonical
  residues `r_m = x₀ mod 2^{D_m+1}` stabilize (equivalently the lift digits
  `k_m = 0` eventually).  This file formalizes the elementary integer side of that
  equivalence and restates the open input as the sharper

      axiom no_stable_subequilibrium_survivor

  ("no infinite sub-equilibrium survivor word has eventually-zero lift digits"),
  which is the arithmetic heart of `cellSeqNu2_equidistributed`.
-/
import CollatzLean.ReductionGraph
import Mathlib

namespace Collatz.Reduction

open scoped BigOperators

/-- Canonical residue of the orbit of `x₀` at depth `m`: `x₀ mod 2^{D_m+1}`. -/
def canonRes (x₀ m : ℕ) : ℕ := x₀ % 2 ^ (valSum x₀ m + 1)

/-- The lift digit `k_m ∈ [0, 2^{b_m})` connecting consecutive canonical residues. -/
def liftDigit (x₀ m : ℕ) : ℕ :=
  (canonRes x₀ (m + 1) - canonRes x₀ m) / 2 ^ (valSum x₀ m + 1)

/-- **Stabilization (integer side).** Once the modulus exceeds `x₀`, the canonical
    residue equals `x₀` itself. -/
theorem canonRes_eq_self {x₀ m : ℕ} (h : x₀ < 2 ^ (valSum x₀ m + 1)) :
    canonRes x₀ m = x₀ :=
  Nat.mod_eq_of_lt h

/-- Each accelerated valuation is `≥ 1` along an odd orbit (since `3x+1` is even). -/
theorem one_le_bval_of_odd {x : ℕ} (hx : x % 2 = 1) : 1 ≤ bval x := by
  rw [bval, Nat.one_le_iff_ne_zero, Ne, padicValNat.eq_zero_iff]
  push_neg
  exact ⟨by norm_num, by omega, by omega⟩

/-- The orbit stays odd, so every step has valuation `≥ 1`. -/
theorem orbit_odd {x₀ : ℕ} (hx : x₀ % 2 = 1) : ∀ i, orbit x₀ i % 2 = 1 := by
  intro i
  induction i with
  | zero => simpa using hx
  | succ i _ =>
    have hy : 3 * orbit x₀ i + 1 ≠ 0 := by omega
    have heq : ordCompl[2] (3 * orbit x₀ i + 1) = syr (orbit x₀ i) := by
      rw [syr, bval, Nat.factorization_def _ Nat.prime_two]
    have h := Nat.not_dvd_ordCompl Nat.prime_two hy
    rw [heq] at h
    rw [orbit_succ]; omega

/-- Hence `D_m = valSum x₀ m ≥ m`: the valuation sum is unbounded along any odd start. -/
theorem m_le_valSum {x₀ : ℕ} (hx : x₀ % 2 = 1) (m : ℕ) : m ≤ valSum x₀ m := by
  rw [valSum]
  calc m = ∑ _i ∈ Finset.range m, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range m, bval (orbit x₀ i) :=
        Finset.sum_le_sum (fun i _ => one_le_bval_of_odd (orbit_odd hx i))

/-- **Integer realization ⇒ residue stabilization.** For an odd start `x₀`, the
    canonical residues are eventually constant `= x₀`, equivalently the lift digits
    vanish eventually. -/
theorem residue_stabilizes {x₀ : ℕ} (hx : x₀ % 2 = 1) :
    ∃ M, ∀ m ≥ M, canonRes x₀ m = x₀ := by
  refine ⟨x₀ + 1, fun m hm => canonRes_eq_self ?_⟩
  have hv : m ≤ valSum x₀ m := m_le_valSum hx m
  calc x₀ < 2 ^ x₀ := Nat.lt_two_pow_self
    _ ≤ 2 ^ (valSum x₀ m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Lift digits eventually vanish (integer side of `zero_lift_iff_stable`).**
    For every odd start, the lift digits are eventually zero---the residues having
    stabilized to the ordinary integer `x₀`.  Thus every positive integer's orbit
    contributes an eventually-zero-lift branch to the survivor tree; the open
    question is only whether any such branch is sub-equilibrium forever. -/
theorem liftDigit_eventually_zero {x₀ : ℕ} (hx : x₀ % 2 = 1) :
    ∃ M, ∀ m ≥ M, liftDigit x₀ m = 0 := by
  obtain ⟨M, hM⟩ := residue_stabilizes hx
  refine ⟨M, fun m hm => ?_⟩
  have h1 : canonRes x₀ m = x₀ := hM m hm
  have h2 : canonRes x₀ (m + 1) = x₀ := hM (m + 1) (by omega)
  rw [liftDigit, h1, h2, Nat.sub_self, Nat.zero_div]

/-- **The sharper open axiom (residue-stabilization form).**
    No odd start admits an infinite high-regime sub-equilibrium tail whose lift
    digits eventually vanish---equivalently, no sub-equilibrium survivor word has
    eventually stabilizing canonical residues.  By `residue_stabilizes` every
    positive integer's word does stabilize, so this is equivalent to
    `pointwise_valuation`: it asserts that no such word is sub-equilibrium and
    high-regime forever.  This is the arithmetic heart of the open input. -/
axiom no_stable_subequilibrium_survivor :
    ∀ (x₀ : ℕ), 1 ≤ x₀ → x₀ % 2 = 1 →
      ¬ ∃ (v : ℕ) (C : ℝ), 4096 ≤ v ∧ SubEquilibriumTail x₀ v C

end Collatz.Reduction
