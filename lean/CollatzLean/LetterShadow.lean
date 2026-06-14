/-
  lem:lettershadow  --  "Letter characters are two-point shadows"
  Candidate Lean 4 / Mathlib formalization.

  Manuscript reference: finite_spectral_shadows.tex, lemma at line 2915,
  using the coboundary classification thm:class (Cob = <chi_2>, lines 359-398).

  STATUS NOTE (read this first):
    This file has NOT been compiled. Lemma names from Mathlib are written
    from memory and may differ in your Mathlib version. Treat every `:= by ...`
    as a candidate, not a checked proof. The mathematics of each STATEMENT is
    verified by hand; the Lean ELABORATION is not.

    Names most likely to need adjustment in your version:
      * ZMod.coe_unitOfCoprime   (coercion of unitOfCoprime to its value)
      * Units.val_pow_eq_pow_val (coercion of a unit power; if absent, drop it
                                  from the `simp only` and let `push_cast` work)
      * mul_inv                  (CommGroup: (a*b)⁻¹ = a⁻¹ * b⁻¹)
      * mul_inv_cancel           (a * a⁻¹ = 1; older Mathlib: mul_inv_self / mul_right_inv)
      * Nat.Coprime.pow_right    (argument order)
      * whether `omega` proves `¬ 3 ∣ (3*x+1)` (it should, via modular reasoning)

  Design (mirrors the decomposition in your note):
    1. letterShadow_group   -- pure CommGroup identity (the real heart)
    2. SyracuseEdge         -- the bundled edge object
    3. SyracuseEdge.ofStep  -- the arithmetic layer (was your `sorry`/`True`)
    4. letterShadow         -- specialization = (1) applied to (2/3)
    5. (separate) two_isPrimitiveRoot, eval/coboundary inputs -- the real burden
-/
import Mathlib

namespace Collatz.LetterShadow

/-! ## 1. Pure group identity (the heart of the lemma)

No `ZMod`, no Collatz, no primitive roots. If `y = next * two ^ b` in a
COMMUTATIVE group, every multiplicative character `chi` satisfies

    chi next * (chi y)⁻¹ = (chi two ^ b)⁻¹.

Commutativity of the TARGET `H` is used: in a noncommutative `H` the identity
is false, because `a * (a * c)⁻¹ = a * c⁻¹ * a⁻¹` is a conjugate of `c⁻¹`,
not `c⁻¹` itself. -/
section Abstract

variable {G H : Type*} [CommGroup G] [CommGroup H]

theorem letterShadow_group
    (χ : G →* H) (y next two : G) (b : ℕ)
    (hstep : y = next * two ^ b) :
    χ next * (χ y)⁻¹ = (χ two ^ b)⁻¹ := by
  subst hstep
  rw [map_mul, map_pow]
  -- goal: χ next * (χ next * (χ two)^b)⁻¹ = ((χ two)^b)⁻¹
  rw [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  -- Robust fallback if any name above is off in your Mathlib:
  --   subst hstep
  --   simp only [map_mul, map_pow, mul_inv_rev, mul_comm, mul_left_comm,
  --              mul_assoc, mul_inv_cancel, inv_mul_cancel, one_mul, mul_one]

end Abstract

/-! Bridge to the manuscript's conjugate form (PROSE, not implemented here):
    The paper writes F with a complex conjugate. For circle-valued `χ'`,
    `conj = inverse`, so the conjugate form is the inverse form above plus the
    single fact `conj z = z⁻¹` for `|z| = 1` (likely `Circle.coe_inv_eq_conj`).
    This thin corollary is the only piece relating §1 to `\overline{χ'}`. -/

/-! ## 2. The bundled Syracuse edge object -/
section Edge

variable (r : ℕ)

/-- One accelerated Syracuse step, packaged with its residues mod `3^r`
    as units and the multiplicative relation between them. -/
structure SyracuseEdge where
  x           : ℕ
  xnext       : ℕ
  b           : ℕ
  hstep       : 3 * x + 1 = 2 ^ b * xnext
  y           : (ZMod (3 ^ r))ˣ
  next        : (ZMod (3 ^ r))ˣ
  two         : (ZMod (3 ^ r))ˣ
  hy          : (y : ZMod (3 ^ r)) = ((3 * x + 1 : ℕ) : ZMod (3 ^ r))
  hnext       : (next : ZMod (3 ^ r)) = (xnext : ZMod (3 ^ r))
  htwo        : (two : ZMod (3 ^ r)) = 2
  hstep_units : y = next * two ^ b

/-! ## 3. Arithmetic layer: integers -> units mod 3^r  (this was the `sorry`)

Transport `3*x + 1 = 2^b * xnext` into `(ZMod (3^r))ˣ`. This is the real
formalization work; §1 is trivial by comparison.

Facts used (all hold for every `x`, since `3*x+1 ≡ 1 (mod 3)`):
  * `3*x+1` coprime to `3^r`   (it is `≡ 1` mod 3, so `3 ∤ it`),
  * `2` coprime to `3^r`,
  * `xnext` coprime to `3^r`   (it divides `3*x+1`). -/
def SyracuseEdge.ofStep (x xnext b : ℕ) (hstep : 3 * x + 1 = 2 ^ b * xnext) :
    SyracuseEdge r :=
  have h3 : ¬ (3 ∣ (3 * x + 1)) := by omega
  have hcop : Nat.Coprime (3 * x + 1) (3 ^ r) :=
    (((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm).pow_right r
  have hcop2 : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
  have hdvd : xnext ∣ (3 * x + 1) := by
    rw [hstep]; exact dvd_mul_left xnext (2 ^ b)
  have hcopn : Nat.Coprime xnext (3 ^ r) :=
    Nat.Coprime.coprime_dvd_left hdvd hcop
  { x := x, xnext := xnext, b := b, hstep := hstep
    y := ZMod.unitOfCoprime (3 * x + 1) hcop
    next := ZMod.unitOfCoprime xnext hcopn
    two := ZMod.unitOfCoprime 2 hcop2
    hy := by simp [ZMod.coe_unitOfCoprime]
    hnext := by simp [ZMod.coe_unitOfCoprime]
    htwo := by simp [ZMod.coe_unitOfCoprime]
    hstep_units := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      -- goal: ((3*x+1:ℕ):ZMod) = (xnext:ZMod) * (2:ZMod)^b
      have h := congrArg (fun k : ℕ => (k : ZMod (3 ^ r))) hstep
      push_cast at h
      -- h : 3 * (x:ZMod) + 1 = (2:ZMod)^b * (xnext:ZMod)
      push_cast
      rw [h, mul_comm] }

end Edge

/-! ## 4. Syracuse specialization = §1 applied to the edge.

This is the manuscript lemma `lem:lettershadow`, in inverse form. Compare your
note's final `letterShadow`: identical shape, but `SyracuseEdge` now actually
carries the arithmetic (via `ofStep`), rather than restating §1 under a new name. -/
theorem letterShadow {H : Type*} [CommGroup H] (r : ℕ)
    (χ : (ZMod (3 ^ r))ˣ →* H) (edge : SyracuseEdge r) :
    χ edge.next * (χ edge.y)⁻¹ = (χ edge.two ^ edge.b)⁻¹ :=
  letterShadow_group χ edge.y edge.next edge.two edge.b edge.hstep_units

/-! ## 5. Separate structural inputs (NOT part of lettershadow)

These are the substantive facts. They are intentionally OUTSIDE the lemma. -/

/-- `2` is a primitive root mod `3^r`: it generates `(ZMod (3^r))ˣ`, equivalently
    its order is `φ(3^r) = 2·3^(r-1)`. THIS is the main number-theoretic burden.
    [Unverified] whether current Mathlib has prime-power unit cyclicity under a
    direct name; if not, prove `2` primitive mod 9 and lift. Proof omitted. -/
theorem two_isPrimitiveRoot (r : ℕ) (hr : 1 ≤ r) :
    orderOf (ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right r))
      = 2 * 3 ^ (r - 1) := by
  sorry

/-! Two further inputs, stated in prose to avoid premature instance commitments:

  (a) `orderOf_eval_two`: because `2` generates the units, evaluation `χ ↦ χ(2)`
      identifies a character with its value, so `ord(χ(2)) = ord(χ)`. Needs (5).

  (b) `coboundaries_eq_span_chi2`: `Cob = ⟨χ₂⟩`. This is `thm:class`, ALREADY
      PROVED in finite_spectral_shadows.tex (lines 359-398). Import that proof;
      do not reprove it inside the lettershadow file. -/

end Collatz.LetterShadow
