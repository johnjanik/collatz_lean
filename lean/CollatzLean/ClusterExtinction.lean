/-
  CollatzLean/ClusterExtinction.lean

  The frozen pointwise-valuation reduction, in its terminal form (research pvt_18–22).

  After the pointwise valuation theorem was reduced and localized, its residual content
  is a single deterministic shrinking-target statement — the **Stabilized Residue Cluster
  Extinction Problem**: no fixed odd `x₀` admits an infinite high-regime sub-equilibrium
  tail (equivalently, whose canonical residues stabilize to `x₀` while the deficit stays
  confined).  This file records:

    * `ResidueClusterExtinction` — the named problem;
    * `det_borel_cantelli_criterion` — the deterministic Borel–Cantelli criterion: if every
      fixed odd residue has a *finite* confined hit set, the problem follows (a proved
      implication; the hypothesis is the open shrinking-target estimate);
    * the identification of the named problem with the existing open input
      `no_stable_subequilibrium_survivor` (no new axiom is introduced).

  The criterion is the honest content of the reduction: the residue map's hits to a fixed
  target are summable in the random model but maximally clustered for the deterministic
  orbit (the lift digits are nonnegative, so the residue is monotone), so the finiteness
  hypothesis is a deterministic clustered shrinking-target theorem, not ordinary
  Borel–Cantelli.
-/
import CollatzLean.ResidueStabilization
import Mathlib

namespace Collatz.Reduction

open scoped BigOperators

/-- The **confined hit set** of a fixed residue `x₀`: the depths `m` at which the
    canonical residue equals `x₀` and the valuation deficit is confined,
    `D_m ≤ m·log₂3 + C`.  For an integer orbit the residues stabilize to `x₀`
    (`residue_stabilizes`), so this set is cofinite exactly when the orbit stays
    confined forever — the maximal-clustering phenomenon. -/
def ConfinedHitSet (x₀ : ℕ) (C : ℝ) : Set ℕ :=
  {m | canonRes x₀ m = x₀ ∧ (valSum x₀ m : ℝ) ≤ m * Real.logb 2 3 + C}

/-- **Stabilized Residue Cluster Extinction** (the named terminal problem).
    No odd `x₀ ≥ 1` admits an infinite high-regime sub-equilibrium tail. -/
def ResidueClusterExtinction : Prop :=
  ∀ (x₀ : ℕ), 1 ≤ x₀ → x₀ % 2 = 1 →
    ¬ ∃ (v : ℕ) (C : ℝ), 4096 ≤ v ∧ SubEquilibriumTail x₀ v C

/-- **Deterministic residue Borel–Cantelli criterion.**
    If for every odd `x₀ ≥ 1` and every confinement constant `C` the confined hit set is
    finite, then Stabilized Residue Cluster Extinction holds.

    Proof: an infinite confined branch makes the residues stabilize to `x₀`
    (`residue_stabilizes`) and the deficit confined at every depth, so the hit set contains
    a cofinite tail `[M₀, ∞)` and is infinite — contradicting the finiteness hypothesis. -/
theorem det_borel_cantelli_criterion
    (H : ∀ (x₀ : ℕ), 1 ≤ x₀ → x₀ % 2 = 1 → ∀ C : ℝ, (ConfinedHitSet x₀ C).Finite) :
    ResidueClusterExtinction := by
  intro x₀ hx1 hodd hex
  obtain ⟨v, C, _hv, htail⟩ := hex
  obtain ⟨M₀, hM₀⟩ := residue_stabilizes hodd
  have hsub : Set.Ici M₀ ⊆ ConfinedHitSet x₀ C := by
    intro m hm
    exact ⟨hM₀ m hm, htail.2 m⟩
  have hinf : (ConfinedHitSet x₀ C).Infinite := (Set.Ici_infinite M₀).mono hsub
  exact hinf (H x₀ hx1 hodd C)

/-- The named problem is exactly the open input: it follows from
    `no_stable_subequilibrium_survivor` (and conversely is equivalent to it).
    Thus no new axiom is introduced; the reduction reorganizes the same hypothesis. -/
theorem residueClusterExtinction : ResidueClusterExtinction :=
  fun x₀ hx1 hodd => no_stable_subequilibrium_survivor x₀ hx1 hodd

/-- Conversely, the named problem implies the open input verbatim. -/
theorem no_stable_subequilibrium_survivor_of_extinction
    (h : ResidueClusterExtinction) :
    ∀ (x₀ : ℕ), 1 ≤ x₀ → x₀ % 2 = 1 →
      ¬ ∃ (v : ℕ) (C : ℝ), 4096 ≤ v ∧ SubEquilibriumTail x₀ v C :=
  h

end Collatz.Reduction
