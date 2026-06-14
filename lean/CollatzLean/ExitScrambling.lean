/-
  CollatzLean/ExitScrambling.lean

  Post-exit 2-adic scrambling for hard runs (research notes_10).

  The empirical battery (`exit_scramble.c`) shows that after a maximal hard
  (b = 1) run of length d, the next hard run length d₂ has the Haar-geometric law
  Pr(d₂ ≥ d') = 2^{-d'} EXACTLY, independent of d (freshness Q ≡ 1), and that this
  holds even under height ordering.  The algebraic reason is the reparametrization

        T^d(2^{d+1}·u − 1) = 2·3^d·u − 1 ,

  i.e. on the length-d hard-run cylinder the compressed map is an AFFINE map of the
  free parameter u whose multiplier 3^d is a 2-adic UNIT.  Consuming the d+1 low
  ones re-exposes u through the unit 3^d, so the post-run residue is a
  measure-preserving relabelling of u — the next-run law cannot depend on d.

  This file proves the reparametrization (`hardRun_exit_value`) and the unit /
  bijection facts that make "the budget resets to fresh bits" precise at the
  residue level.  The remaining (measure-theoretic) step to full nonrecurrence is
  the height-conditioned version for FULL critical excursions, the standing gap.
-/
import CollatzLean.HardRunBudget
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace Collatz

/-- **Hard-run reparametrization.**  Writing the length-`d` hard-run cylinder as
    `x = 2^{d+1}·u − 1`, the `d`-fold compressed map has the explicit affine form
    `T^d(x) = 2·3^d·u − 1`.  The multiplier `3^d` is a 2-adic unit, so the free
    parameter `u` is carried to the output by a measure-preserving relabelling. -/
theorem hardRun_exit_value (u d : ℕ) (hu : 1 ≤ u) :
    oddCollatzIter (2 ^ (d + 1) * u - 1) d = 2 * 3 ^ d * u - 1 := by
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hposU : 1 ≤ 2 ^ (d + 1) * u := Nat.one_le_iff_ne_zero.2 (by positivity)
  set x := 2 ^ (d + 1) * u - 1 with hxdef
  have hx1 : x + 1 = 2 ^ (d + 1) * u := by omega
  have heven : 2 ∣ 2 ^ (d + 1) * u := ⟨2 ^ d * u, by rw [pow_succ]; ring⟩
  have hxodd : x % 2 = 1 := by omega
  have hdvd : 2 ^ (d + 1) ∣ x + 1 := by rw [hx1]; exact Dvd.intro u rfl
  have hcf := runValue_closed_form x d hxodd hdvd
  rw [hx1] at hcf
  -- hcf : 2^d * (T^d x + 1) = 3^d * (2^{d+1} * u)
  have hkey : 2 ^ d * (oddCollatzIter x d + 1) = 2 ^ d * (2 * 3 ^ d * u) := by
    rw [hcf, pow_succ]; ring
  have hiter : oddCollatzIter x d + 1 = 2 * 3 ^ d * u :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) d) hkey
  omega

/-- `3` is a unit modulo `2^k` (it is coprime to `2`). -/
theorem three_coprime_two_pow (k : ℕ) : Nat.Coprime 3 (2 ^ k) :=
  (by decide : Nat.Coprime 3 2).pow_right k

/-- Hence `3^d` is a unit modulo `2^k`: the hard-run multiplier never degenerates,
    for any run length `d`. -/
theorem three_pow_isUnit_zmod (k d : ℕ) [NeZero (2 ^ k)] :
    IsUnit ((3 : ZMod (2 ^ k)) ^ d) := by
  have h3 : IsUnit (3 : ZMod (2 ^ k)) := by
    have hc : Nat.Coprime 3 (2 ^ k) := three_coprime_two_pow k
    simpa using (ZMod.isUnit_iff_coprime 3 (2 ^ k)).mpr hc
  exact h3.pow d

/-- **Freshness as a unit bijection.**  For every run length `d`, multiplication by
    the hard-run multiplier `3^d` is a bijection of `ZMod (2^k)`.  Consequently the
    post-run residue `2·3^d·u − 1` ranges over its target classes equally often as
    `u` does, with counts INDEPENDENT of `d` — the residue-level form of "the
    forced exit resets the trailing-ones budget to fresh higher-order bits".  (The
    measure-theoretic completion for full critical excursions is the open gap.) -/
theorem hardRun_mul_bijective (k d : ℕ) [NeZero (2 ^ k)] :
    Function.Bijective (fun u : ZMod (2 ^ k) => (3 : ZMod (2 ^ k)) ^ d * u) := by
  obtain ⟨v, hv⟩ := three_pow_isUnit_zmod k d
  refine ⟨fun a b hab => ?_, fun y => ⟨(↑v⁻¹ : ZMod (2 ^ k)) * y, ?_⟩⟩
  · -- injective: cancel the unit 3^d = ↑v
    have hab' : (3 : ZMod (2 ^ k)) ^ d * a = (3 : ZMod (2 ^ k)) ^ d * b := hab
    have h2 : (↑v⁻¹ * (↑v : ZMod (2 ^ k))) * a = (↑v⁻¹ * ↑v) * b := by
      rw [mul_assoc, mul_assoc, hv, hab']
    rwa [Units.inv_mul, one_mul, one_mul] at h2
  · -- surjective: 3^d * (v⁻¹ * y) = y
    show (3 : ZMod (2 ^ k)) ^ d * ((↑v⁻¹ : ZMod (2 ^ k)) * y) = y
    rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]

end Collatz
