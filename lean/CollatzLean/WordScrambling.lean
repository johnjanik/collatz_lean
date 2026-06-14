/-
  CollatzLean/WordScrambling.lean

  Mixed-word post-exit scrambling (research notes_11).

  `ExitScrambling.lean` proved that after a maximal hard (b=1) run the free
  parameter is relabelled by the 2-adic unit 3^d.  notes_11 asks for the analogue
  for ARBITRARY valuation words w = (b₁,…,b_m): on the cylinder realizing w, the
  accelerated word map is affine with multiplier 2·3^m,

        S_w(r_w + 2^{D_w+1}·u) = S_w(r_w) + 2·3^m·u ,   D_w = ∑ bᵢ,  m = |w|,

  and 3^m is again a 2-adic unit.  This closes the bit-independence question for
  EVERY low-valuation word, not only hard runs: realizing a word w consumes its
  D_w+1 low bits and re-exposes the free parameter u through the unit 3^m.  The
  residual obstruction is therefore purely height-conditioned (the non-chaining of
  full critical excursions), not 2-adic.

  Self-contained over `accelStep`/`accelWord` with explicit valuations; the core
  is a difference identity proved by induction on the word.  Sorry-free; the unit
  bijection is reused from `ExitScrambling.lean`.
-/
import CollatzLean.ExitScrambling
import Mathlib.Tactic

namespace Collatz

/-- One accelerated Syracuse step with an explicit valuation `b`:
    `accelStep b x = (3x+1)/2^b`.  Exact iff `2^b ∣ 3x+1`. -/
def accelStep (b x : ℕ) : ℕ := (3 * x + 1) / 2 ^ b

/-- Iterate a list of accelerated steps with prescribed valuations. -/
def accelWord : List ℕ → ℕ → ℕ
  | [],     x => x
  | b :: w, x => accelWord w (accelStep b x)

/-- `x` realizes the word `w`: every step's division by `2^{bᵢ}` is exact. -/
def realizes : List ℕ → ℕ → Prop
  | [],     _ => True
  | b :: w, x => 2 ^ b ∣ (3 * x + 1) ∧ realizes w (accelStep b x)

@[simp] lemma accelWord_nil (x : ℕ) : accelWord [] x = x := rfl
@[simp] lemma accelWord_cons (b : ℕ) (w : List ℕ) (x : ℕ) :
    accelWord (b :: w) x = accelWord w (accelStep b x) := rfl

/-- The exact-division identity for one realized step: `2^b · accelStep b x = 3x+1`. -/
theorem accelStep_exact (b x : ℕ) (h : 2 ^ b ∣ (3 * x + 1)) :
    2 ^ b * accelStep b x = 3 * x + 1 := by
  unfold accelStep; exact Nat.mul_div_cancel' h

/-- **Cylinder affine-difference identity.**  If `x` and `x'` both realize the word
    `w`, the accelerated word map has slope `3^{|w|}/2^{D_w}` between them:
    `2^{D_w} · (S_w(x') − S_w(x)) = 3^{|w|} · (x' − x)`  (in ℤ).
    This is the algebraic heart of mixed-word scrambling. -/
theorem accelWord_affine_diff (w : List ℕ) (x x' : ℕ)
    (h : realizes w x) (h' : realizes w x') :
    (2 : ℤ) ^ w.sum * ((accelWord w x' : ℤ) - (accelWord w x : ℤ))
      = (3 : ℤ) ^ w.length * ((x' : ℤ) - (x : ℤ)) := by
  induction w generalizing x x' with
  | nil => simp
  | cons b w ih =>
    obtain ⟨hb, hrest⟩ := h
    obtain ⟨hb', hrest'⟩ := h'
    have ihw := ih (accelStep b x) (accelStep b x') hrest hrest'
    -- per-step exact identities cast to ℤ
    have ex : (2 : ℤ) ^ b * (accelStep b x : ℤ) = 3 * (x : ℤ) + 1 := by
      have := accelStep_exact b x hb; exact_mod_cast this
    have ex' : (2 : ℤ) ^ b * (accelStep b x' : ℤ) = 3 * (x' : ℤ) + 1 := by
      have := accelStep_exact b x' hb'; exact_mod_cast this
    have hstep : (2 : ℤ) ^ b * ((accelStep b x' : ℤ) - (accelStep b x : ℤ))
        = 3 * ((x' : ℤ) - (x : ℤ)) := by
      have : (2 : ℤ) ^ b * (accelStep b x' : ℤ) - (2 : ℤ) ^ b * (accelStep b x : ℤ)
           = (3 * (x' : ℤ) + 1) - (3 * (x : ℤ) + 1) := by rw [ex, ex']
      ring_nf; ring_nf at this; linarith [this]
    -- assemble: 2^(b+w.sum) * Δ(S_{b::w}) = 2^b * (2^w.sum * Δ S_w) = 2^b * 3^w.length * Δa
    --          = 3^w.length * (2^b * Δa) = 3^w.length * 3 * Δx = 3^(w.length+1) * Δx
    simp only [accelWord_cons, List.sum_cons, List.length_cons]
    calc (2 : ℤ) ^ (b + w.sum) * ((accelWord w (accelStep b x') : ℤ) - (accelWord w (accelStep b x) : ℤ))
        = (2 : ℤ) ^ b * ((2 : ℤ) ^ w.sum * ((accelWord w (accelStep b x') : ℤ) - (accelWord w (accelStep b x) : ℤ))) := by
          rw [pow_add]; ring
      _ = (2 : ℤ) ^ b * ((3 : ℤ) ^ w.length * ((accelStep b x' : ℤ) - (accelStep b x : ℤ))) := by rw [ihw]
      _ = (3 : ℤ) ^ w.length * ((2 : ℤ) ^ b * ((accelStep b x' : ℤ) - (accelStep b x : ℤ))) := by ring
      _ = (3 : ℤ) ^ w.length * (3 * ((x' : ℤ) - (x : ℤ))) := by rw [hstep]
      _ = (3 : ℤ) ^ (w.length + 1) * ((x' : ℤ) - (x : ℤ)) := by rw [pow_succ]; ring

/-- **Mixed-word reparametrization.**  On the cylinder realizing `w`, shifting the
    start by `2^{D_w+1}·u` shifts the output by exactly `2·3^{|w|}·u`: the free
    parameter `u` is carried to the result by the 2-adic unit `3^{|w|}`.  Generalizes
    `hardRun_exit_value` from hard runs to every valuation word. -/
theorem accelWord_reparam (w : List ℕ) (x u : ℕ)
    (h : realizes w x) (h' : realizes w (x + 2 ^ (w.sum + 1) * u)) :
    (accelWord w (x + 2 ^ (w.sum + 1) * u) : ℤ)
      = (accelWord w x : ℤ) + 2 * 3 ^ w.length * u := by
  have hdiff := accelWord_affine_diff w x (x + 2 ^ (w.sum + 1) * u) h h'
  -- RHS of hdiff: 3^len * (2^(sum+1) u) = 2^sum * (2 * 3^len * u)
  have hx : ((x + 2 ^ (w.sum + 1) * u : ℕ) : ℤ) - (x : ℤ) = 2 ^ (w.sum + 1) * u := by
    push_cast; ring
  rw [hx] at hdiff
  have hpos : (0 : ℤ) < 2 ^ w.sum := by positivity
  have hkey : (2 : ℤ) ^ w.sum * ((accelWord w (x + 2 ^ (w.sum + 1) * u) : ℤ) - (accelWord w x : ℤ))
            = (2 : ℤ) ^ w.sum * (2 * 3 ^ w.length * u) := by
    rw [hdiff, pow_succ]; ring
  have := mul_left_cancel₀ (ne_of_gt hpos) hkey
  linarith [this]

/-- The mixed-word multiplier `3^{|w|}` is a 2-adic unit, for every word `w`:
    realizing any valuation word relabels the free parameter by a unit of
    `ZMod (2^k)` (reusing `three_pow_isUnit_zmod`). -/
theorem word_mul_isUnit (w : List ℕ) (k : ℕ) [NeZero (2 ^ k)] :
    IsUnit ((3 : ZMod (2 ^ k)) ^ w.length) :=
  three_pow_isUnit_zmod k w.length

end Collatz
