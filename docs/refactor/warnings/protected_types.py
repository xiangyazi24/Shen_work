"""Emit the standalone type checks used for the protected-module comparison.

Run in a scratch directory with the repository's docs tree available. Compile
Gate.lean against the original and final environments. Compile Helpers.lean
against the two default-budget modules on original imports and on final imports.
Compare each pair of outputs byte for byte after checking both exit codes.
"""
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = [path.removesuffix('.lean').replace('/', '.') for path in
           (ROOT / 'prune/protected_files.txt').read_text().splitlines()]
with gzip.open(ROOT / 'reach/decl_graph.jsonl.gz', 'rt') as graph:
    NAMES = sorted(d['name'] for d in map(json.loads, graph) if d['module'] in MODULES)
assert len(MODULES) == 127 and len(set(NAMES)) == len(NAMES) == 4294

PRINTER = r"""
open Lean Elab Command

private partial def canonical : Expr → Expr
  | .forallE _ t b i => .forallE `x (canonical t) (canonical b) i
  | .lam _ t b i => .lam `x (canonical t) (canonical b) i
  | .letE _ t v b d => .letE `x (canonical t) (canonical v) (canonical b) d
  | .app f a => .app (canonical f) (canonical a)
  | .proj n i a => .proj n i (canonical a)
  | .mdata _ a => canonical a
  | e => e

elab "#compare_type " key:str : command => do
  let n := (key.getString.splitOn ".").foldl (fun a s =>
    match s.toNat? with
    | some i => Name.num a i
    | none => Name.str a s) Name.anonymous
  let ci ← getConstInfo n
  let fmt ← liftTermElabM <| withOptions (fun o => o.setBool `pp.all true) (Meta.ppExpr (canonical ci.type))
  IO.println s!"CONST {n} {ci.levelParams}\nTYPE {fmt}"

"""
HELPERS = [
    "_private.ShenWork.Paper1.WholeLineChiPosWeightedEntropyDissipation.0.ShenWork.Paper1.ChiOneWeightedEntropySlice.weighted_chemotaxis_cross_le",
    "_private.ShenWork.Paper1.WholeLineChiPosWeightedEntropyDissipation.0.ShenWork.Paper1.ChiOneWeightedEntropySlice.weighted_product_integral_abs_le",
    "_private.ShenWork.Paper1.WholeLineChiPosWeightedEntropyDissipation.0.ShenWork.Paper1.ChiOneWeightedEntropySlice.entropy_production_le_of_integral_bounds",
    "_private.ShenWork.Paper3.MinimalSteadyWADirection.0.ShenWork.M3Counterexample.minimalSensitivitySecondJet_relation",
]


def emit(path, names):
    imports = 'import Lean\n' + ''.join(f'import {m}\n' for m in MODULES)
    checks = ''.join(f'#compare_type "{name}"\n' for name in names)
    Path(path).write_text(imports + PRINTER + checks)


if __name__ == '__main__':
    emit('Gate.lean', NAMES)
    emit('Helpers.lean', HELPERS)
