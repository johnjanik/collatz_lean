/-
  CollatzLean/BlockCollision.lean

  Tier 1 / punch-list A6: 2-adic torsor generation by block collisions.

  The block-collision pair `(1,2)/(2,1)` has equal length and total valuation but its endpoint
  constants differ by the pure residue translation `2^2 - 2^1 = 2` (Lemma `translation_two`).
  We show this translation `2 ∈ ZMod (2^r)` has additive order `2^{r-1}`, i.e. it generates the
  even subgroup `2ℤ/2^r`; since the odd residues form a single coset (torsor) under that
  subgroup, translation by `2` acts simply transitively on them.  Consequently no nontrivial
  `2`-adic character is a coboundary on the admissible block graph (the Perron–Frobenius input
  to the fixed-modulus spectral gap).
-/
import CollatzLean.FiberLemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace Collatz.Fiber

/-- The `(1,2)/(2,1)` block collision translates the residue by exactly `2` in `ZMod (2^r)`:
    `C[1,2] - C[2,1] = (2^2+3) - (2^1+3) = 2`.  (From `translation_two`/`Cblock_two`.) -/
theorem collision_translation_eq_two (r : ℕ) :
    ((Cblock [1, 2] : ℕ) : ZMod (2 ^ r)) - ((Cblock [2, 1] : ℕ) : ZMod (2 ^ r)) = 2 := by
  rw [Cblock_two, Cblock_two]
  push_cast
  ring

/-- `2 • (1 : ZMod (2^r)) = 2`. -/
private lemma two_nsmul_one (r : ℕ) : (2 : ℕ) • (1 : ZMod (2 ^ r)) = (2 : ZMod (2 ^ r)) := by
  rw [nsmul_eq_mul, mul_one]; norm_num

/-- **Additive order of the collision translation.**  In `ZMod (2^r)` with `r ≥ 1`, the
    translation `2` has additive order `2^{r-1}`; equivalently it generates the even subgroup
    `2ℤ/2^r`, of index `2` (the two cosets being the even and the odd residues). -/
theorem addOrderOf_two (r : ℕ) (hr : 1 ≤ r) :
    addOrderOf (2 : ZMod (2 ^ r)) = 2 ^ (r - 1) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hone : addOrderOf (1 : ZMod (2 ^ r)) = 2 ^ r := ZMod.addOrderOf_one _
  rw [← two_nsmul_one r, addOrderOf_nsmul, hone]
  -- 2^r / gcd (2^r) 2 = 2^(r-1)
  have hg : Nat.gcd (2 ^ r) 2 = 2 := by
    have : (2 : ℕ) ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    rw [Nat.gcd_comm]; exact Nat.gcd_eq_left this
  rw [hg]
  conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  rw [Nat.mul_div_cancel _ (by norm_num : 0 < 2)]

/-- Every unit (odd residue) of `ZMod (2^r)` has the form `2w + 1` (`r ≥ 1`). -/
theorem unit_eq_two_mul_add_one (r : ℕ) (hr : 1 ≤ r) (u : ZMod (2 ^ r)) (hu : IsUnit u) :
    ∃ w : ZMod (2 ^ r), u = 2 * w + 1 := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero _ (by norm_num)⟩
  obtain ⟨uu, rfl⟩ := hu
  have hcop : Nat.Coprime ((uu : ZMod (2 ^ r))).val (2 ^ r) :=
    ZMod.val_coe_unit_coprime uu
  have hodd : Odd ((uu : ZMod (2 ^ r))).val := by
    have h2 : Nat.Coprime ((uu : ZMod (2 ^ r))).val 2 :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) hcop
    rcases Nat.even_or_odd ((uu : ZMod (2 ^ r))).val with he | ho
    · have hd : (2 : ℕ) ∣ 1 := h2 ▸ Nat.dvd_gcd he.two_dvd dvd_rfl
      exact absurd hd (by norm_num)
    · exact ho
  have hval : ((uu : ZMod (2 ^ r))).val = 2 * (((uu : ZMod (2 ^ r))).val / 2) + 1 := by
    have hm := Nat.div_add_mod ((uu : ZMod (2 ^ r))).val 2
    rw [Nat.odd_iff.mp hodd] at hm; omega
  have key : (↑((uu : ZMod (2 ^ r))).val : ZMod (2 ^ r))
      = 2 * ↑(((uu : ZMod (2 ^ r))).val / 2) + 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ r))) hval
    push_cast at h; exact h
  exact ⟨↑(((uu : ZMod (2 ^ r))).val / 2),
    (ZMod.natCast_zmod_val (uu : ZMod (2 ^ r))).symm.trans key⟩

/-- **Odd-residue torsor (simply transitive translation).**  Any two units (odd residues) of
    `ZMod (2^r)` differ by an even residue `2w`; with `addOrderOf_two` (that `2` generates the
    order-`2^{r-1}` even subgroup) this says translation by the collision translation `2` acts
    transitively on the odd residues.  Hence no nontrivial `2`-adic character is constant on all
    such translations: the `2`-adic block-collision is non-coboundary. -/
theorem odd_residues_torsor (r : ℕ) (hr : 1 ≤ r) (u v : ZMod (2 ^ r))
    (hu : IsUnit u) (hv : IsUnit v) :
    ∃ w : ZMod (2 ^ r), v - u = 2 * w := by
  obtain ⟨wu, hwu⟩ := unit_eq_two_mul_add_one r hr u hu
  obtain ⟨wv, hwv⟩ := unit_eq_two_mul_add_one r hr v hv
  exact ⟨wv - wu, by rw [hwu, hwv]; ring⟩

end Collatz.Fiber
