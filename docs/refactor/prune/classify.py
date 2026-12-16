#!/usr/bin/env python3
"""Generate classes.tsv from the baseline source tree and the reachability table."""

import csv
import gzip
import json
import re
from collections import Counter
from pathlib import Path

DOCS = Path(__file__).resolve().parents[1]
ROOT = DOCS.parent.parent
REACH = DOCS / "reach"
ATTEMPT = re.compile(r"(?:Scratch|Probe|Check|Final|Attempt|Candidate|Experiment)(?![a-z])|V\d+(?![a-z0-9])")

# Source review of all dead modules with no project imports outside the ROOTS.md
# library list. Keys are relative to the ShenWork module prefix.
REVIEWED_LIBRARY = {
    "PDE.ConditionalBoundedDomain": "arbitrary interval skeletons and nonnegative integrands; kept where library status is uncertain",
    "PDE.IntervalNeumannEllipticGreenGradient": "gradient L¹ bounds for the interval Neumann Green kernel",
    "PDE.IntervalParabolicDuhamelSecondDerivBoundedWeight": "per-mode spectral integration by parts for arbitrary forcing",
    "PDE.WholeLineHeatSemigroup": "whole-line heat semigroup on arbitrary input functions",
    "Paper1.PlateauRpowGap": "power-gap inequality for arbitrary bounded scalar values",
    "Paper1.SchauderFixedPoint": "fixed points of continuous self-maps on compact convex real sets",
    "Paper1.WholeLineChiPosBandViability": "scalar band-viability inequalities in free real parameters",
    "Paper1.WholeLineChiPosCeilingRatio": "power-ratio inequalities for arbitrary scalar exponents",
    "Paper1.WholeLineCoMovingDriftFluxObstruction": "interval drift-flux identities and sharpness for arbitrary profiles and parameters",
    "Paper1.WholeLineExpBarrierConsistency": "symmetric exponential barrier inequalities in free real parameters",
    "Paper1.WholeLineGreenConvolutionDeriv": "moving-endpoint differentiation of arbitrary bounded continuous inputs",
    "Paper1.WholeLineGreenKernelMass": "unit-mass identity for the whole-line elliptic Green kernel",
    "Paper1.WholeLineResolverOscillationBound": "oscillation bound for arbitrary inputs and nonnegative unit-mass kernels",
    "Paper1.WholeLineResolverTestingIdentities": "interval integration-by-parts and smoothing for arbitrary resolvent inputs",
    "Paper1.WholeLineScalarComparison": "scalar Gronwall comparison for arbitrary trajectories",
    "Paper1.WholeLineScalarFirstTouch": "first-touch comparison for arbitrary differentiable scalar trajectories",
    "Paper2.IntervalChemFluxCosineDivergence": "coefficient identities and decay estimates for arbitrary sufficiently regular fluxes",
    "Paper2.IntervalEllipticMultiplierBound": "elliptic multiplier inequalities in free spectral and operator parameters",
    "Paper2.IntervalEvenDerivParity": "derivative parity for arbitrary even functions",
    "Paper2.IntervalFractionalSubordinationScalar": "abstract scalar and Banach-space fractional subordination estimates",
    "Paper2.IntervalLogisticNemytskiiC2": "derivative bounds for the logistic reaction on arbitrary profiles",
    "Paper2.IntervalSpectralMultiplierBound": "scalar heat multiplier bounds for arbitrary spectral parameters",
    "Paper3.CompactMinDini": "lower Dini derivative and liminf slope estimates for arbitrary real-valued functions",
    "Paper3.IntervalDomainRelativeEntropy": "relative-entropy inequalities for arbitrary positive scalar data",
    "Paper3.IntervalDomainSpectralGapThreshold": "algebraic spectral-gap threshold in free model and spectral parameters",
    "Paper3.IntervalDomainWeightedYoung": "weighted Young inequality for arbitrary scalar data",
    "Paper3.WeightedTailDuhamelContraction": "fixed-point bounds in arbitrary Banach spaces under quantitative map estimates",
    "PaperOne.LocalUniformCompactness": "local uniform compactness of arbitrary equicontinuous bounded families",
    "PaperOne.WaveSpeedExponent": "quadratic-root and interval inequalities for arbitrary admissible speeds",
    "PaperOne.WeakRegularity1D": "regularity for arbitrary continuous weak second derivatives on the line",
    "Wiener.EWA.BinomialCoeffBound": "generalized-binomial majorants for arbitrary admissible exponents",
    "Wiener.EWA.DivergenceDuhamelGain": "per-mode Duhamel gain for arbitrary bounded coefficient functions",
    "Wiener.GWA.Basic": "weighted ℓ¹ Banach space over an arbitrary complete coefficient algebra",
}
RETIRED_MARKERS = {
    "Paper2.IntervalConjugateBFormSourceTower",
    "Paper2.IntervalConjugateLevel0BFormSourceOn",
    "Paper2.IntervalLevel0HeatMixedRepr",
    "Paper2.IntervalResolverLevel0SpectralC2Coeff",
}


def main():
    imports = json.loads((REACH / "module_imports.json").read_text())
    with (REACH / "module_reach.tsv").open() as stream:
        reach = {row["module"]: row for row in csv.DictReader(stream, delimiter="\t")}
    whole_roots = set((REACH / "roots_modules.txt").read_text().splitlines())
    live = {module for module, row in reach.items() if int(row["reached"])} | whole_roots
    dead = set(reach) - live - {"ShenWork"}

    library_section = (DOCS / "ROOTS.md").read_text().split("## Library API", 1)[1]
    library_section = library_section.split("## Counts", 1)[0]
    library_roots = set(re.findall(r"^\| `(ShenWork\.[\w.]+)` \|", library_section, re.M))
    failed = set((REACH / "failed_modules.txt").read_text().splitlines())
    blocked_line = next(line for line in (DOCS / "BASELINE.md").read_text().splitlines()
                        if line.startswith("Blocked:"))
    blocked = {"ShenWork." + name for name in re.findall(r"`((?:Paper1|Paper2)\.[\w.]+)`", blocked_line)}

    with gzip.open(REACH / "decl_graph.jsonl.gz", "rt") as stream:
        declarations = [json.loads(line) for line in stream]
    survivors = live | {"ShenWork." + name for name in REVIEWED_LIBRARY}
    owners = {}
    for declaration in declarations:
        if declaration["module"] in survivors:
            owners.setdefault(declaration["name"], set()).add(declaration["module"])
    conflicts = {}
    for declaration in declarations:
        module = declaration["module"]
        other_owners = owners.get(declaration["name"], set()) - {module}
        if module in dead and other_owners:
            conflicts.setdefault(module, set()).update(other_owners)

    output = []
    for module in sorted(dead):
        name = module.removeprefix("ShenWork.")
        marker = ATTEMPT.search(name)
        status = "attempt" if marker else "superseded route"
        if module in failed:
            rule = "failed in the baseline build (BASELINE.md)"
        elif module in blocked:
            rule = "blocked by a failed import in the baseline build (BASELINE.md)"
        elif module in conflicts:
            rule = "duplicate declarations conflict with " + ", ".join(sorted(conflicts[module]))
        elif marker:
            rule = f"attempt marker {marker.group()} in module name"
        elif set(imports[module]) <= library_roots:
            if name in REVIEWED_LIBRARY:
                status = "library"
                rule = "only Mathlib or ROOTS.md library imports; " + REVIEWED_LIBRARY[name]
            elif name in RETIRED_MARKERS:
                rule = "source marks this file as a retired scaffold; sole declaration is retired_marker"
            else:
                # Preserve an eligible module if there is no source review yet.
                status = "library"
                rule = "only Mathlib or ROOTS.md library imports; kept pending source review"
        else:
            rule = "no reached declarations; imports outside the ROOTS.md library list"

        source = ROOT / (module.replace(".", "/") + ".lean")
        with source.open(encoding="utf-8") as stream:
            lines = sum(1 for _ in stream)
        output.append((module, lines, reach[module]["decls"], status, rule))

    with (DOCS / "prune/classes.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("module", "lines", "decls", "class", "rule"))
        writer.writerows(output)
    counts = Counter(row[3] for row in output)
    lines_by_class = Counter()
    for _, lines, _, status, _ in output:
        lines_by_class[status] += lines
    print(len(output), dict(counts), dict(lines_by_class))


if __name__ == "__main__":
    main()
