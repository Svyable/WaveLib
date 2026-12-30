# SPDX-License-Identifier: 0BSD
"""Compare compiled Lean samples and final registers with exact Python arithmetic.

Run from the repository root after building WaveLib.Seed.GraphCompiler.
Use --emit to inspect the generated checks without a Lean installation.
"""

import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path


def reference(step, inputs, state):
    samples = []
    for x in inputs:
        output, state = step(x, state)
        samples.append(output)
    return samples, state


def cases():
    for pole, gain in [(Q(-1, 2), Q(3, 2)), (Q(4, 5), 2), (0, -3), (1, 1)]:
        graph = f"(feedback ({pole}) ({gain}))"
        def step(x, z):
            return gain * z, pole * z + x
        for inputs, z in [([], Q(2, 7)), ([2, 1, -1, 0], 0),
                          ([Q(1, 10)] * 8, 0), ([Q(-3, 7), 0, Q(2, 9)], Q(-1, 5))]:
            yield graph, inputs, z, reference(step, inputs, z)
    # Shared sum squared, then nested wire references compute x + 2*x.
    xs = [2, Q(-1, 3), 0, Q(2, 5)]
    yield "sharedDemo", xs, 3, reference(lambda x, z: ((x + z)**2, 3*x), xs, 3)


def vector(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def main():
    lines = ["import WaveLib.Seed.GraphCompiler", "open WaveLib.GraphCompiler"]
    for graph, xs, z, (ys, end) in cases():
        lines.append(f"#eval decide (render (tick (compile {graph})) {vector(xs)} ({z})"
                     f" = ({vector(ys)}, {end}))")
    source = "\n".join(lines) + "\n"
    if sys.argv[1:] == ["--emit"]:
        print(source, end="")
        return
    if sys.argv[1:]:
        raise SystemExit("usage: python3 docs/research/check-compiler.py [--emit]")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "CheckCompiled.lean"
        path.write_text(source, encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                             text=True, stdout=subprocess.PIPE)
    checks = lines[2:]
    results = run.stdout.splitlines()
    if run.returncode or len(results) != len(checks):
        raise SystemExit(f"Expected {len(checks)} Lean results, got:\n{run.stdout}")
    for test, result in zip(checks, results):
        if result != "true":
            raise SystemExit(f"Graph compiler mismatch ({result}): {test}")
    print(f"Graph compiler: {len(checks)} exact block and final-register comparisons passed.")


if __name__ == "__main__":
    main()
