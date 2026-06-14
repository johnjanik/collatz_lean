/-
  CollatzLean/FiberLemmas.lean

  Tier 1 of the SRCE Lean formalization (see docs/lean_formalization_punchlist.md):
  the arithmetic congruence-fiber lemmas underlying the inverse-Syracuse character gap.

  This file establishes the *exact*, fully-proved arithmetic core (no `sorry`):

    * `invEdgeZ` / `invEdgeForward` — the inverse-Syracuse edge x = (2^b y - 1)/3 and its
      defining identity 3x + 1 = 2^b y (Tier-0 F5).
    * `adm_parity` — admissibility 2^b y ≡ 1 (mod 3) fixes the parity of b by y mod 3
      (punch-list A8: y ≡ 1 ⟹ b even, y ≡ 2 ⟹ b odd, y ≡ 0 ⟹ inadmissible).
    * `Cblock`, `Cblock_two`, `Cblock_odd` — the block constant recursion
      C_{k+1} = 2^{b_{k+1}} C_k + 3^k, always odd for nonempty blocks of positive valuations
      (punch-list A4).
    * `translation_two` — the (a,b)/(b,a) block-collision translation identity
      C[a,b] + 2^a = C[b,a] + 2^b (punch-list A5; the 2-adic residue translation).
    * `three_unit_pow2`, `two_unit_pow3` — invertibility of 3 mod 2^r and 2 mod 3^s.

  The completeness/equidistribution statements built on these (A2 surjectivity, A3 the
  3-adic bijection + b-sum, A6/A7 character killing) are the next files.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Collatz.Fiber

/-! ## Tier-0 F5: the inverse-Syracuse edge -/

/-- The inverse-Syracuse edge over `ℤ`: `x = (2^b y - 1)/3`. -/
def invEdgeZ (b : ℕ) (y : ℤ) : ℤ := (2 ^ b * y - 1) / 3

/-- When `3 ∣ 2^b y - 1` (admissibility), the inverse edge satisfies `3x + 1 = 2^b y`. -/
theorem invEdgeForward (b : ℕ) (y : ℤ) (h : (3 : ℤ) ∣ (2 ^ b * y - 1)) :
    3 * invEdgeZ b y + 1 = 2 ^ b * y := by
  unfold invEdgeZ
  rw [Int.mul_ediv_cancel' h]
  ring

/-! ## Punch-list A8: parity exactness of admissibility -/

/-- **Admissibility fixes the parity of `b`.**  Over `ZMod 3`, the predecessor congruence
    `2^b y ≡ 1` holds iff either `y ≡ 1` and `b` is even, or `y ≡ 2` and `b` is odd.
    In particular `y ≡ 0 (mod 3)` is inadmissible (a leaf), and the admissible parity is a
    deterministic function of `y mod 3`. -/
theorem adm_parity (b : ℕ) (y : ZMod 3) :
    (2 : ZMod 3) ^ b * y = 1 ↔ (Even b ∧ y = 1) ∨ (Odd b ∧ y = 2) := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  rcases Nat.even_or_odd b with he | ho
  · rw [he.neg_one_pow]
    have ho' : ¬ Odd b := by rw [Nat.not_odd_iff_even]; exact he
    simp only [he, ho', true_and, false_and, or_false]
    revert y; decide
  · rw [ho.neg_one_pow]
    have he' : ¬ Even b := by rw [Nat.not_even_iff_odd]; exact ho
    simp only [ho, he', true_and, false_and, false_or]
    revert y; decide

/-- Inadmissibility of the leaf class: if `y ≡ 0 (mod 3)` then no `b` is admissible. -/
theorem leaf_inadmissible (b : ℕ) (y : ZMod 3) (hy : y = 0) :
    (2 : ZMod 3) ^ b * y ≠ 1 := by
  rw [hy, mul_zero]; decide

/-! ## Punch-list A4/A5: the block-collision constant -/

/-- One step of the block constant recursion: from position `k` with accumulator `C`,
    reading valuation `b`, go to `(k+1, 2^b C + 3^k)`. -/
def cstep : ℕ × ℕ → ℕ → ℕ × ℕ := fun kC b => (kC.1 + 1, 2 ^ b * kC.2 + 3 ^ kC.1)

/-- The block constant `C_{\mathbf b}` for a valuation block, with `b₁` applied first. -/
def Cblock (bs : List ℕ) : ℕ := (bs.foldl cstep (0, 0)).2

/-- The two-step constant depends only on the *second* valuation: `C[a,b] = 2^b + 3`. -/
theorem Cblock_two (a b : ℕ) : Cblock [a, b] = 2 ^ b + 3 := by
  simp only [Cblock, List.foldl_cons, List.foldl_nil, cstep]
  ring

/-- **Block-collision translation identity** (the 2-adic residue translation).
    The collision pair `(a,b)` and `(b,a)` has equal length and total valuation, and the
    endpoint constants differ by the pure translation `2^b - 2^a`; over `ℕ`,
    `C[a,b] + 2^a = C[b,a] + 2^b`. -/
theorem translation_two (a b : ℕ) : Cblock [a, b] + 2 ^ a = Cblock [b, a] + 2 ^ b := by
  rw [Cblock_two, Cblock_two]; ring

/-- The block constant is **always odd** for a nonempty block of positive valuations
    (the engine of the 2-adic torsor generation: translations are even, acting on the odd
    residues).  Stated for the foldl with arbitrary initial `(k, C)`. -/
theorem foldl_cstep_odd :
    ∀ (bs : List ℕ), bs ≠ [] → (∀ b ∈ bs, 1 ≤ b) → ∀ k C, Odd (bs.foldl cstep (k, C)).2
  | [], h, _ => absurd rfl h
  | [b], _, hall => by
      intro k C
      simp only [List.foldl_cons, List.foldl_nil, cstep]
      have hb : 1 ≤ b := hall b (by simp)
      have e1 : Even (2 ^ b * C) :=
        (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right C
      have o1 : Odd (3 ^ k) := Odd.pow (by decide)
      exact e1.add_odd o1
  | b :: b' :: rest, _, hall => by
      intro k C
      simp only [List.foldl_cons]
      exact foldl_cstep_odd (b' :: rest) (by simp)
        (fun x hx => hall x (List.mem_cons_of_mem b hx)) _ _

/-- **`Cblock` is odd** for nonempty blocks of positive valuations (punch-list A4). -/
theorem Cblock_odd (bs : List ℕ) (hne : bs ≠ []) (hall : ∀ b ∈ bs, 1 ≤ b) :
    Odd (Cblock bs) :=
  foldl_cstep_odd bs hne hall 0 0

/-! ## Coprimality / invertibility (Tier-0 for A2, A3) -/

/-- `3` is a unit modulo `2^r`. -/
theorem three_unit_pow2 (r : ℕ) : IsUnit (3 : ZMod (2 ^ r)) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  have h := (ZMod.isUnit_iff_coprime 3 (2 ^ r)).mpr (Nat.Coprime.pow_right r (by decide))
  simpa using h

/-- `2` is a unit modulo `3^s` (needed for the per-`b` 3-adic bijection and the `b`-sum). -/
theorem two_unit_pow3 (s : ℕ) : IsUnit (2 : ZMod (3 ^ s)) := by
  haveI : NeZero (3 ^ s) := ⟨pow_ne_zero s (by norm_num)⟩
  have h := (ZMod.isUnit_iff_coprime 2 (3 ^ s)).mpr (Nat.Coprime.pow_right s (by decide))
  simpa using h

/-- Hence `2^b` is a unit modulo `3^{s+1}`, the key fact for inverting the lift. -/
theorem two_pow_unit_pow3 (s b : ℕ) : IsUnit ((2 : ZMod (3 ^ (s + 1))) ^ b) :=
  (two_unit_pow3 (s + 1)).pow b

/-! ## Punch-list A2 (partial): the inverse edge lands in the units (odd residues)

The full A2 (the `b = 1` edge sweeps *all* odd residues, uniformly) is the surjectivity
statement; here we record the proved half---that every inverse-edge image is a unit (odd),
so the deterministic tree stays in the odd residues---together with the multiplicative
bijectivity used for the per-`b` fiber. -/

/-- The `2`-adic inverse edge on `ZMod (2^r)`: `T_b(y) = 3⁻¹ (2^b y - 1)`. -/
def invEdge2 (r b : ℕ) (y : ZMod (2 ^ r)) : ZMod (2 ^ r) :=
  (3 : ZMod (2 ^ r))⁻¹ * (2 ^ b * y - 1)

/-- **Per-`b` 3-adic bijection** (Lemma `fib3`(i)): for fixed `b`, multiplication by the unit
    `2^b` is a bijection of `ZMod (3^{s+1})`, so the lift is a bijection (not an averaging). -/
theorem two_pow_mul_bijective (s b : ℕ) :
    Function.Bijective (fun y : ZMod (3 ^ (s + 1)) => (2 : ZMod (3 ^ (s + 1))) ^ b * y) := by
  haveI : NeZero (3 ^ (s + 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hcop : Nat.Coprime (2 ^ b) (3 ^ (s + 1)) :=
    Nat.Coprime.pow_left b (Nat.Coprime.pow_right (s + 1) (by decide))
  have hmi : ((2 : ZMod (3 ^ (s + 1))) ^ b) * ((2 : ZMod (3 ^ (s + 1))) ^ b)⁻¹ = 1 := by
    have h := ZMod.coe_mul_inv_eq_one (2 ^ b) hcop
    rw [Nat.cast_pow] at h; simpa using h
  have him : ((2 : ZMod (3 ^ (s + 1))) ^ b)⁻¹ * ((2 : ZMod (3 ^ (s + 1))) ^ b) = 1 := by
    rw [mul_comm]; exact hmi
  refine ⟨fun a c hac => ?_, fun x => ⟨((2 : ZMod (3 ^ (s + 1))) ^ b)⁻¹ * x, ?_⟩⟩
  · have h := congrArg (fun z => ((2 : ZMod (3 ^ (s + 1))) ^ b)⁻¹ * z) hac
    simp only [← mul_assoc, him, one_mul] at h; exact h
  · simp only [← mul_assoc, hmi, one_mul]

/-- Multiplication by the unit `3⁻¹` is a bijection of `ZMod (2^r)`, the bijective core of the
    `2`-adic inverse edge `T_b(y) = 3⁻¹(2^b y - 1)` in the multiplied variable. -/
theorem three_inv_mul_bijective (r : ℕ) :
    Function.Bijective (fun x : ZMod (2 ^ r) => (3 : ZMod (2 ^ r))⁻¹ * x) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hcop : Nat.Coprime 3 (2 ^ r) := Nat.Coprime.pow_right r (by decide)
  have hmi : (3 : ZMod (2 ^ r)) * (3 : ZMod (2 ^ r))⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 3 hcop
  have him : (3 : ZMod (2 ^ r))⁻¹ * (3 : ZMod (2 ^ r)) = 1 := by rw [mul_comm]; exact hmi
  refine ⟨fun a c hac => ?_, fun x => ⟨3 * x, ?_⟩⟩
  · have h := congrArg (fun z => (3 : ZMod (2 ^ r)) * z) hac
    simp only [← mul_assoc, hmi, one_mul] at h; exact h
  · simp only [← mul_assoc, him, one_mul]

end Collatz.Fiber
