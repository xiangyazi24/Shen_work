# Refactor and Prove2Me upload of the chemotaxis trilogy

Branch `refactor` (worktree `~/repos/Shen_work_refactor`), based on `26bc8cb2` (origin/main, 2026-12-02).
Procedure: the `refactor` skill (steps 1-7), then the `prove2me` project import
(`~/repos/prove2me_workspace/references/upload_full_project.md`).

## Charter and scope

- Roots: every stated result of the three papers in `papers/` (Shen, traveling waves; Chen-Ruau-Shen I and II),
  in corrected form where ERRATA records a correction; the errata evidence ERRATA cites; the two beyond-paper results
  of `research_notes/` (far-left threshold chi = 4; general-m stability and the m = 3 counterexample); the slow
  chemotaxis results under `Chemotaxis/SlowChemotaxis` for 0 < m < 1: finite-time vanishing on the interval,
  and on smooth bounded domains in every dimension `n ≥ 1` (headline
  `Chemotaxis.HigherDim.Existence.exists_datum_finite_time_vanishing`, with local existence of a maximal solution and
  the continuation alternative). The `Chemotaxis.lean` umbrella now includes
  `Chemotaxis/HigherDim/Existence`.
- `ShiftingHabitat` (shifting-habitat competition) is a different paper. It stays in the repository as its own root
  group and is not uploaded.
- Platform environment: on 2026-12-12 the live list offers only Mathlib `0df444a` / Lean `v4.33.1`; the project (pinned at c5ea003 / v4.30.0) is ported after step 6 (records in `port/PORT.md`). c5ea003 was still listed
  when the plan was written.
- Visibility: private uploads first; public after readback.

## Steps and gates (records in this directory)

| Step | Gate file |
|---|---|
| 1 roots | `ROOTS.md`, `roots.txt` |
| 2 baseline, declaration graph, reachability | `BASELINE.md`, `reach/` |
| 3 archive tag, prune unreached modules | `PRUNE.md` |
| 4 remove raised budgets (`maxHeartbeats`, `synthInstance`) in the reached set | `BUDGETS.md` |
| 5 names (process words), `private` removal where a later file needs it, layout | `NAMING.md` |
| 6 final build and report | `REPORT.md` |
| upload | `~/repos/p2m/shen-p2m/` (state, manifests, receipts) |

## Platform constraints the source must meet (lean skill, Prove2Me section)

No metaprogramming commands, no raised options, no `private` on anything a later file needs, files under 1 MiB with
lines under 512 bytes for data, modules under about 100 s single-core, declarations under about 60 s, minimal direct
imports, definitions apart from lemmas, no theorem-definition import cycles.
Measured at `26bc8cb2`: 220 `maxHeartbeats` lines, 16 `synthInstance` lines, 1538 `private` declarations, 0
metaprogramming commands, 0 `sorry`/`admit`/`native_decide` in code; largest files 788 KB (`Paper1/Statements.lean`)
and 547 KB (`Paper3/Statements.lean`).
