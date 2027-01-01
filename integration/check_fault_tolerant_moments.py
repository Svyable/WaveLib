# SPDX-License-Identifier: 0BSD
"""Compile, replay, remove one declaration per dependency, then restore and replay.

Run from the project root under lake env after building the native imports.
Use an isolated directory so no previously compiled bridge can mask a failure.
"""

import os
from pathlib import Path
import re
import subprocess
import tempfile


MODULES = [
    "MathEconLib.Econometrics.Identification"
]
CLIENT = "integration.RobustMeasurement"
NAMESPACE = "WaveLib.SparseRecovery"
DECLARATIONS = [
    "faultModels",
    "FaultIdentifies",
    "faultIdentifies_iff",
    "support_measurement_lower_bound",
    "fault_measurement_lower_bound",
    "evalReadings",
    "evalReadings_sparse",
    "evalReadings_separates",
    "coded_moments_identify",
    "fault_measurement_count_iff",
    "six_readings",
    "erasedRows",
    "JointIdentifies",
    "jointIdentifies_iff"
]
BUDGET = "integration.DropoutBudget"
BUDGET_NAMES = [
    "two_erasures_iff_one_error",
    "coded_moments_joint",
    "joint_measurement_count_iff",
    "seven_readings",
    "known_location_matters"
]
REMOVE = "not_isPointIdentified_of_ne"
MEL = Path("vendor/mel")


def path(module):
    return Path(*module.split("."))


def check(work, donor, client_module, declarations, remove):
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    root = MEL if donor.startswith("MathEconLib.") else Path(".")
    original = (root / path(donor).with_suffix(".lean")).read_text()
    client = path(client_module).with_suffix(".lean").read_bytes()
    if re.search(rb"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b|^\s*(axiom|constant)\s", client, re.M):
        raise RuntimeError("Unsupported declaration or proof escape")

    def compile_module(module, source, missing=None):
        target = work / path(module)
        target.parent.mkdir(parents=True, exist_ok=True)
        src = target.with_suffix(".lean")
        src.write_bytes(source)
        out = target.with_suffix(".olean")
        out.unlink(missing_ok=True)
        result = subprocess.run(
            ["lean", "-R", str(work), "-DautoImplicit=false", "-DwarningAsError=true",
             "-o", str(out), str(src)], env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(module, "exit", result.returncode, flush=True)
        if result.stdout:
            print(result.stdout, flush=True)
        if missing:
            lines = [s for s in result.stdout.splitlines() if "error" in s.lower()]
            use = next(i for i, line in enumerate(client.decode().splitlines(), 1) if missing in line)
            if (result.returncode != 1 or not lines or missing not in lines[0]
                    or f"{src.name}:{use}:" not in lines[0]
                    or not re.search("unknown|invalid field", lines[0], re.I)):
                raise RuntimeError("Expected a missing declaration at the consumer call")
        else:
            result.check_returncode()

    def replay(module, fresh=False):
        cmd = ["leanchecker"]
        if fresh:
            cmd.append("--fresh")
        else:
            cmd.append("--verbose")
        subprocess.run(cmd + [module], env=env, check=True)

    for module in MODULES[:-1]:
        compile_module(module, (MEL / path(module).with_suffix(".lean")).read_bytes())
    compile_module(donor, original.encode())
    compile_module(client_module, client)
    audit = work / "Audit.lean"
    names = [NAMESPACE + "." + n for n in declarations]
    audit.write_text(f"import {client_module}\n" + "".join(f"#print axioms {n}\n" for n in names))
    result = subprocess.run(["lean", "-DwarningAsError=true", str(audit)], env=env,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result.stdout)
    if not names or sorted(n for n, _ in rows) != sorted(names):
        raise RuntimeError("Incomplete axiom audit")
    for n, axioms in rows:
        if set(axioms.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError((n, axioms))
    replay(client_module)

    marker = "theorem " + remove + " "
    if original.count(marker) != 1:
        raise RuntimeError("Unexpected donor declaration")
    start = original.rindex("/--", 0, original.index(marker))
    stop = re.search(r"^(?:/--|end )", original[start + 3:], re.M)
    if not stop:
        raise RuntimeError("Unknown declaration boundary")
    end = start + 3 + stop.start()
    if original[start:end].count("theorem ") != 1:
        raise RuntimeError("Unexpected removal span")
    print("Removing", remove, flush=True)
    compile_module(donor, (original[:start] + original[end:]).encode())
    replay(donor)
    compile_module(client_module, client, remove)
    print("Restoring", remove, flush=True)
    compile_module(donor, original.encode())
    compile_module(client_module, client)
    replay(client_module, fresh=(client_module == BUDGET))
    print("PASS", remove, "required by", client_module, "with", len(names), "named audits")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        # Reuse only the freshly restored donor and its imports. The final
        # --fresh replay includes the entire transitive dependency chain.
        check(Path(tmp), MODULES[-1], CLIENT, DECLARATIONS, REMOVE)
        check(Path(tmp), CLIENT, BUDGET, BUDGET_NAMES, "jointIdentifies_iff")
