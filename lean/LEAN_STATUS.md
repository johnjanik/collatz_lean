# Lean 4 formalization — verification status

Toolchain: **Lean v4.27.0 / mathlib v4.27.0** (`lean-toolchain`, `lakefile.toml`).
Build: `lake build`. The cited core modules below were rebuilt this session and compile
(only style-linter warnings). This file is an honest map of what is machine-checked, what is an
imported standard axiom, and what is an open `sorry`. **No module proves the Collatz conjecture.**

## Scope note — a separate project shares this directory
`RiemannHypothesis.lean`, `Lehmer.lean`, and `E8Lattice.lean` belong to an **unrelated** RH/E₈
effort, not the Collatz program (cf. the manuscript revert "Lehmer/E₁₀ content belongs in RH paper").
Their axioms (Salem/Bochner/E₈ spectral, Lehmer–Mahler, etc.) are **not** part of the Collatz
verification and should be ignored when auditing this program.

## Tier 1 — proved core (sorry-free, only the 3 standard axioms)
These build sorry-free; `#print axioms` shows only `[propext, Classical.choice, Quot.sound]`
(verified this session on `accelWord_reparam`). They are the *arithmetic* heart of H23a and the
post-exit scrambling:
- `BlockCollision.lean` — `addOrderOf_two` (translation $2$ has additive order $2^{r-1}$ on odd
  residues mod $2^r$), `odd_residues_torsor`. The 2-adic non-coboundary mechanism.
- `FiberLemmas.lean` — `adm_parity`, `Cblock`, `two_pow_mul_bijective`, `three_inv_mul_bijective`.
- `WordScrambling.lean` / `ExitScrambling.lean` — `accelWord_affine_diff`, `accelWord_reparam`
  ($S_w(r_w+2^{D_w+1}t)=S_w(r_w)+2\cdot3^m t$), `hardRun_mul_bijective`. **Post-exit 2-adic
  budget reset, axiom-free** — the proved half of Exit-2.
- `HardRunBudget.lean` — pure $b{=}1$ run obeys $T^d(x){+}1<(x{+}1)^2$ (the pure-run height bound).

## Tier 2 — imported classical theorems (axiomatized, standard, external)
Stated as `axiom` because they are established mathematics not re-proved in Lean:
- `Baker.lean` `baker_two_three`, `LinearFormThree/General.lean` `matveev_*` — Baker/Matveev linear
  forms in logarithms (cycle elimination, Route B).
- `IrrationalityMeasure.lean` `rhin_irrationality_measure` — Rhin's measure for $\log_2 3$.
- `SteinerCycle.lean` `hercher_no_small_cycle`, `no_large_cycle` — Steiner/Hercher cycle bounds.
- `DenjoyKoksma.lean` `denjoy_koksma_sublinear_birkhoff` — Denjoy–Koksma.
- `WeylEquidistribution.lean` `weyl_equidistribution_of_irrational_rotation` — Weyl's theorem.
These are legitimate imports; a referee verifies them against the literature, not the kernel.

## Tier 3 — open `sorry` (the genuine gaps; several Collatz-equivalent)
This is where the program's real obstruction lives. The headline ones:
- **`WeylEquidistribution.lean`** — `equidistribution_implies_deficit_bounded` and supporting lemmas.
  **This is the Lean incarnation of the Unified Sparse-Target Equidistribution Conjecture**
  (`docs/master_dependencies.tex`, Conj. "unified"): the deterministic valuation/post-exit sequence
  must equidistribute against a sparse target. It is the central open theorem, not a routine gap.
- `Drift.lean` `nu3_linear_bound`, `DiophantineRepeller.lean` `finite_deficit_bound` — each
  **equivalent to Collatz** (the bounded-deficit statement); honestly labelled as such.
- `SolenoidMixing.lean`, `SkewProduct.lean`, `UniqueErgodicity.lean` — the ergodic/solenoid bridge
  (irrational-rotation → actual cell visits); an ergodic-theoretic input, not Collatz-equivalent by
  itself, feeding the equidistribution step above.
- `CycleElimination.lean`, `Conclusion.lean` — the conditional assembly; complete only modulo the
  cycle axioms (Tier 2) and the deficit bound (Tier 3).

## Honest bottom line
The Lean development **machine-checks the local arithmetic** (Tier 1: the 2-adic non-coboundary and
post-exit scrambling that underpin H23a and Exit's proved half) and **cleanly isolates the global
gap** (Tier 3: `WeylEquidistribution`), which coincides with the single Unified Sparse-Target
obstruction the manuscripts reduce Collatz to. It does **not** discharge that gap. Re-audit with
`lake build` + `#print axioms <thm>`; the Tier-3 `sorry`s and Tier-2 axioms are the exact, declared
boundary of what is and is not formalized.
