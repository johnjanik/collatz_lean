# collatz_lean

Consolidated home for the Collatz / Syracuse-confinement work: the Lean 4
formalization, the C experiments, and the manuscripts. This repo supersedes and
unifies three previously-separate repositories that had drifted out of sync and
were causing confusion through duplicated files:

| Source repo | What it contributed |
|---|---|
| `syracuse-confinement` | `lean4/CollatzLean`, `c_scripts`, the `deterministic_equidistribution_theory` C-suite + manuscripts, `shadow_frontier` notes/figures |
| `collatz_notes`        | the most complete pre-export `CollatzLean` library (incl. `word_congr`, `repetition_rigidity`, `orbit_periodic_of_eq`), `docs` manuscripts |
| `thisisnotaproof`      | the June 2026 bulk Lean export (largest snapshot), the 102-file `code/` C corpus, certificates, manuscripts |

## Layout

```
lean/          merged CollatzLean Lean 4 project (lakefile.toml + toolchain + manifest; buildable with `lake build`)
c/             C / OpenCL sources (c_scripts ∪ thisisnotaproof code, deduped by name)
c/c_suite/     the defect-cocycle C suite (FAST128 / GMP / DEBUG), kept as a coherent unit
manuscripts/   .tex / .bib / .pdf manuscripts (source + compiled)
figures/       figures (PNG) referenced by manuscripts/notes
certificates/  numerical certificates from thisisnotaproof
archive/       older variants displaced during dedup (nothing deleted)
PROVENANCE.md  generated: every file's origin + every conflict resolution
```

## How it was merged

- **Identical files** (same content across repos) were collapsed to one copy.
- **Conflicts** (same path, differing content) were resolved *newest-wins* by git
  commit time; the displaced older variants live under `archive/` so nothing is lost.
  The only Lean conflicts were `CollatzLean.lean`, `SpectralGap.lean`,
  `SteinerCycle.lean` — all resolved to the June `thisisnotaproof` export.
- **Manuscript version-families** with explicit dated suffixes (the
  `diophantine_confinement_v*` drafts) were collapsed to the latest; older drafts
  are in `archive/manuscript_versions/`.

Downloaded third-party reference papers (Tao, Wirsching, Gelfond–Schneider,
Hercher, Baanen et al.) are **deliberately excluded** to avoid redistributing
copyrighted work — see the exclusions list in `PROVENANCE.md`.

See `PROVENANCE.md` for the complete file-by-file map.

## Building the Lean project

```
cd lean
lake exe cache get   # if using a Mathlib cache
lake build
```
