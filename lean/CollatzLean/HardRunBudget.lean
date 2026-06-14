/-
  CollatzLean/HardRunBudget.lean

  Toy theorem (research notes_9 #5): the trailing-ones budget bounds hard ascent.

  A maximal run of compressed odd steps  T(x) = (3x+1)/2  — the "hard danger"
  b = v₂(3x+1) = 1 run — multiplies the value by EXACTLY (3/2)^d, where d is the
  run length.  By Hensel attrition the run requires  x ≡ -1 (mod 2^{d+1}), i.e.
  x has at least d+1 trailing ones, so the run length is bounded by the
  trailing-ones budget:  d + 1 ≤ log₂(x+1).  Combining the two, a pure hard run
  keeps the value strictly below the critical line (x+1)²:

        T^d(x) + 1  <  (x+1)² ,

  i.e. hard (b=1) danger ALONE cannot reach a peak ~ n².  This is the rigorous,
  real-free core of the notes_7/8/9 finding that critical excursions are b=1
  dominated yet the b=1 portion is budget-limited.

  Everything here is elementary (Nat arithmetic), built on HenselAttrition; no
  axioms, no `sorry`.  The remaining (un-formalized) step toward full
  nonrecurrence is that the Hensel EXIT (forced valuation ≥ 2, see
  `dangerous_exit_forced`) resets the trailing-ones budget to fresh higher-order
  bits — the 2-adic independence that is the project's standing honest gap.
-/
import CollatzLean.HenselAttrition
import Mathlib.Tactic

namespace Collatz

/-- **Exact multiplicative gain of a length-`d` hard run.**
    Under the Hensel condition `2^(d+1) ∣ (x+1)` (with `x` odd), the `d`-fold
    compressed odd iterate satisfies `2^d · (T^d(x) + 1) = 3^d · (x+1)`.
    Equivalently the value grows by exactly the factor `(3/2)^d`. -/
theorem runValue_closed_form (x d : ℕ) (hx : x % 2 = 1) (h : 2 ^ (d + 1) ∣ x + 1) :
    2 ^ d * (oddCollatzIter x d + 1) = 3 ^ d * (x + 1) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have hTdvd : 2 ^ (d + 1) ∣ oddCollatzStep x + 1 := forward_step x (d + 1) hx h
    have hTodd : oddCollatzStep x % 2 = 1 := by
      obtain ⟨m, hm⟩ := hTdvd
      have : oddCollatzStep x + 1 = 2 * (2 ^ d * m) := by rw [hm, pow_succ]; ring
      omega
    have ih' := ih (oddCollatzStep x) hTodd hTdvd
    have key := oddCollatzStep_key x hx
    rw [oddCollatzIter_shift]
    calc 2 ^ (d + 1) * (oddCollatzIter (oddCollatzStep x) d + 1)
        = 2 * (2 ^ d * (oddCollatzIter (oddCollatzStep x) d + 1)) := by rw [pow_succ]; ring
      _ = 2 * (3 ^ d * (oddCollatzStep x + 1)) := by rw [ih']
      _ = 3 ^ d * (2 * (oddCollatzStep x + 1)) := by ring
      _ = 3 ^ d * (3 * (x + 1)) := by rw [key]
      _ = 3 ^ (d + 1) * (x + 1) := by rw [pow_succ]; ring

/-- **Trailing-ones budget.** A hard run of length `d` needs `x ≡ -1 (mod 2^{d+1})`,
    so `2^{d+1} ≤ x+1`: the run length obeys `d + 1 ≤ log₂(x+1)`. -/
theorem hard_run_length_bound (x d : ℕ) (hx0 : 1 ≤ x) (h : 2 ^ (d + 1) ∣ x + 1) :
    2 ^ (d + 1) ≤ x + 1 :=
  Nat.le_of_dvd (by omega) h

/-- Auxiliary: `2 · 3^d ≤ 2^d · (x+1)` when `2^{d+1} ≤ x+1`.
    (The hard-run gain `2·3^d` is dominated by the trailing-ones budget.) -/
theorem two_pow_three_le (x d : ℕ) (hxge : 2 ^ (d + 1) ≤ x + 1) :
    2 * 3 ^ d ≤ 2 ^ d * (x + 1) := by
  have h3 : (3 : ℕ) ^ d ≤ 2 ^ d * 2 ^ d := by
    calc (3 : ℕ) ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
      _ = (2 * 2) ^ d := by norm_num
      _ = 2 ^ d * 2 ^ d := mul_pow 2 2 d
  calc 2 * 3 ^ d ≤ 2 * (2 ^ d * 2 ^ d) := by nlinarith [h3]
    _ = 2 ^ d * (2 ^ d * 2) := by ring
    _ = 2 ^ d * 2 ^ (d + 1) := by rw [pow_succ]
    _ ≤ 2 ^ d * (x + 1) := by gcongr

/-- **Hard runs are strictly subcritical.**
    Under the Hensel condition, the value after a length-`d` hard run stays below
    the critical line `(x+1)²`:  `2 · (T^d(x) + 1) ≤ (x+1)²`, hence
    `T^d(x) + 1 < (x+1)²`.  Pure `b=1` danger cannot reach a peak `~ n²`. -/
theorem hard_run_subcritical (x d : ℕ) (hx : x % 2 = 1) (hx0 : 1 ≤ x)
    (h : 2 ^ (d + 1) ∣ x + 1) :
    2 * (oddCollatzIter x d + 1) ≤ (x + 1) ^ 2 := by
  have hcf := runValue_closed_form x d hx h
  have hxge : 2 ^ (d + 1) ≤ x + 1 := hard_run_length_bound x d hx0 h
  have hstep : 2 * 3 ^ d ≤ 2 ^ d * (x + 1) := two_pow_three_le x d hxge
  set y := oddCollatzIter x d with hy
  have hbig : 2 ^ d * (2 * (y + 1)) ≤ 2 ^ d * (x + 1) ^ 2 := by
    calc 2 ^ d * (2 * (y + 1))
        = 2 * (2 ^ d * (y + 1)) := by ring
      _ = 2 * (3 ^ d * (x + 1)) := by rw [hcf]
      _ = (2 * 3 ^ d) * (x + 1) := by ring
      _ ≤ (2 ^ d * (x + 1)) * (x + 1) := by gcongr
      _ = 2 ^ d * (x + 1) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hbig (pow_pos (by norm_num) d)

/-- **Strict form.** A pure hard run lands strictly below the critical line. -/
theorem hard_run_below_critical (x d : ℕ) (hx : x % 2 = 1) (hx0 : 1 ≤ x)
    (h : 2 ^ (d + 1) ∣ x + 1) :
    oddCollatzIter x d + 1 < (x + 1) ^ 2 := by
  have := hard_run_subcritical x d hx hx0 h
  -- 2 * (y+1) ≤ (x+1)^2 and y+1 ≥ 1 give y+1 < (x+1)^2
  have hypos : 1 ≤ oddCollatzIter x d + 1 := by omega
  omega

end Collatz
