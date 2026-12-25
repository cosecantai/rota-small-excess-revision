"""Build the library, enforce the axiom allowlist, and replay local declarations."""

import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "RotaSmallExcess"
REQUIRED = {
    "RotaSmallExcess.Crossing.pot_step",
    "RotaSmallExcess.Crossing.score_line",
    "RotaSmallExcess.Crossing.descent",
    "RotaSmallExcess.Crossing.roundTests",
    "RotaSmallExcess.Crossing.energy_step",
    "RotaSmallExcess.Crossing.controlled_zero",
    "RotaSmallExcess.Crossing.Controlled.small",
    "RotaSmallExcess.Crossing.Controlled.next",
    "RotaSmallExcess.Crossing.Regime.params",
    "RotaSmallExcess.Crossing.Regime.limits",
    "RotaSmallExcess.Crossing.Regime.survive",
    "RotaSmallExcess.Crossing.Regime.quota",
    "RotaSmallExcess.Crossing.interpolate",
    "RotaSmallExcess.Crossing.cast_num",
    "RotaSmallExcess.Crossing.Regime.interpolate",
    "RotaSmallExcess.Crossing.Schedule.box",
    "RotaSmallExcess.Crossing.Schedule.off",
    "RotaSmallExcess.Crossing.Schedule.subset",
    "RotaSmallExcess.Crossing.Schedule.tests",
    "RotaSmallExcess.Crossing.requests",
    "RotaSmallExcess.Crossing.blocked",
    "RotaSmallExcess.Crossing.combine",
    "RotaSmallExcess.Crossing.staySize",
    "RotaSmallExcess.Crossing.splitNum",
    "RotaSmallExcess.Crossing.Side.start",
    "RotaSmallExcess.Crossing.Tracks.advance",
    "RotaSmallExcess.Crossing.Tracks.bounds",
    "RotaSmallExcess.Crossing.Tracks.finish",
    "RotaSmallExcess.Crossing.Tracks.select",
    "RotaSmallExcess.Crossing.Regime.margin",
    "RotaSmallExcess.Crossing.triple",
    "RotaSmallExcess.Crossing.addBlock",
    "RotaSmallExcess.Crossing.census",
    "RotaSmallExcess.Crossing.Census.bounds",
    "RotaSmallExcess.Crossing.Census.loads",
    "RotaSmallExcess.Crossing.rowCounts",
    "RotaSmallExcess.Crossing.colCounts",
    "RotaSmallExcess.Crossing.limits",
    "RotaSmallExcess.Crossing.extend",
    "RotaSmallExcess.Crossing.Census.run",
    "RotaSmallExcess.Crossing.Census.sample",
    "RotaSmallExcess.Crossing.Census.start",
    "RotaSmallExcess.Crossing.Census.finish",
    "RotaSmallExcess.crossingPlacement",
    "RotaSmallExcess.sixPercent",
    "RotaSmallExcess.rareMatching",
    "RotaSmallExcess.Preplaced.restore",
    "RotaSmallExcess.Preplaced.saving",
    "RotaSmallExcess.Preplaced.reduce",
    "RotaSmallExcess.commonFrequency",
    "RotaSmallExcess.encodeSelection",
    "RotaSmallExcess.applyPacking",
    "RotaSmallExcess.GoodSplit.solve",
    "RotaSmallExcess.controlledSplit",
    "RotaSmallExcess.ordinarySplit",
    "RotaSmallExcess.crossingNecessary",
    "RotaSmallExcess.packedGrid",
    "RotaSmallExcess.packedExcess",
    "RotaSmallExcess.sixOfCrossings",
    "RotaSmallExcess.OrdinaryBudget.ordinaryTotal",
    "RotaSmallExcess.OrdinaryBudget.specialTotal",
    "RotaSmallExcess.OrdinaryBudget.profile",
    "RotaSmallExcess.OrdinaryBudget.cutoffPacking",
    "RotaSmallExcess.Packing.memCell",
    "RotaSmallExcess.Packing.memRow",
    "RotaSmallExcess.Packing.memCol",
    "RotaSmallExcess.Packing.memToken",
    "RotaSmallExcess.Packing.edgeInj",
    "RotaSmallExcess.Packing.edgeSize",
    "RotaSmallExcess.Packing.decodeEdge",
    "RotaSmallExcess.Packing.mass",
    "RotaSmallExcess.Packing.total",
    "RotaSmallExcess.Packing.loads",
    "RotaSmallExcess.Packing.pairs",
    "RotaSmallExcess.Packing.tokenCount",
    "RotaSmallExcess.Packing.quotaMatching",
    "RotaSmallExcess.Packing.project",
    "RotaSmallExcess.Packing.memCells",
    "RotaSmallExcess.Packing.provision",
    "RotaSmallExcess.Packing.deletedPacking",
    "RotaSmallExcess.Packing.realPacking",
    "RotaSmallExcess.Quota.thin",
    "RotaSmallExcess.Quota.optionsOfThin",
    "RotaSmallExcess.Quota.factorOfCuts",
    "RotaSmallExcess.Quota.regularFactor",
    "RotaSmallExcess.Quota.tokenBound",
    "RotaSmallExcess.Quota.discard",
    "RotaSmallExcess.Quota.nearSimultaneous",
    "RotaSmallExcess.Quota.repair",
    "RotaSmallExcess.Quota.simultaneous",
    "RotaSmallExcess.Quota.cellSample",
    "RotaSmallExcess.Quota.reserveOptions",
    "RotaSmallExcess.keepRows",
    "RotaSmallExcess.directedReduction",
    "RotaSmallExcess.deletionSample",
    "RotaSmallExcess.sampledReduction",
    "RotaSmallExcess.Placed.sampleComplete",
    "RotaSmallExcess.sampledCutoff",
    "RotaSmallExcess.sampledGrid",
    "RotaSmallExcess.sampledExcess",
    "RotaSmallExcess.sampledProfile",
    "RotaSmallExcess.Crossing.hall_margin",
    "RotaSmallExcess.Crossing.ordinary_budget",
    "RotaSmallExcess.Crossing.special_budget",
    "RotaSmallExcess.ordinaryExcess",
    "RotaSmallExcess.ordinaryPlacement",
    "RotaSmallExcess.activeExcess",
    "RotaSmallExcess.rotaSmallExcess",
    "RotaSmallExcess.onePercent",
    "RotaSmallExcess.eightBasisPoints",
    "RotaSmallExcess.frequencyCriterion",
    "BKLOT.cor16_ablp",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(output):
    source = Path("Audit.lean").read_text()
    expected = re.findall(r"^#print axioms (\S+)", source, re.M)
    if not REQUIRED.issubset(expected):
        raise ValueError(f"Missing required audit(s) {REQUIRED.difference(expected)}")
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        output, re.M,
    )
    if sorted(expected) != sorted(name for name, _ in reports):
        raise ValueError("Missing or unexpected axiom reports")
    for name, axioms in reports:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses additional axioms {sorted(extra)}")
    print(f"Axiom check passed for {len(reports)} declarations.", flush=True)


def module_order():
    """Visit every local Lean source in dependency order, including vendored proofs."""
    sources = {LIBRARY: Path(LIBRARY + ".lean")}
    for root in (Path(LIBRARY), Path("vendor")):
        for path in root.rglob("*.lean"):
            rel = path.relative_to(root) if root.name == "vendor" else path
            sources[".".join(rel.with_suffix("").parts)] = path
    order = []

    def visit(name):
        if name in order:
            return
        for dep in re.findall(r"^(?:public |private |meta )*import (?:all )?(\S+)",
                              sources[name].read_text(), re.M):
            if dep in sources:
                visit(dep)
        order.append(name)

    visit(LIBRARY)
    unused = set(sources) - set(order)
    if unused:
        raise ValueError(f"Unreachable modules {sorted(unused)}")
    return order


if __name__ == "__main__":
    os.chdir(ROOT)
    subprocess.run(["lake", "build"], check=True)
    audit = subprocess.run(["lake", "env", "lean", "Audit.lean"],
                           stdout=subprocess.PIPE, text=True)
    sys.stdout.write(audit.stdout)
    audit.check_returncode()
    check_axioms(audit.stdout)
    subprocess.run(["lake", "env", "lean", "--run", "scripts/Replay.lean", *module_order()],
                   check=True)
