#!/usr/bin/env python3
"""Exhaustive static and kernel-level Lean 4.35.0 axiom auditor for HJBounds.

Reads every module imported by ``lean/HJBounds.lean`` (Tier 1) and checks:
  1. Static source lint (after stripping nested comments and string literals):
     zero ``sorry``, ``admit``, ``native_decide``, ``@[extern]``, ``@[csimp]``,
     ``unsafe``, or custom ``axiom`` declarations in Tier 1.
  2. Kernel ``Lean.collectAxioms`` audit over every `.thmInfo` constant under
     ``HJBounds.*`` and ``_private.HJBounds.*`` via ``lake env lean --stdin``:
     every theorem must depend exclusively on a subset of
     ``[propext, Classical.choice, Quot.sound]`` (zero ``sorryAx``, zero
     ``Lean.ofReduceBool``, zero ``Lean.trustCompiler``).
  3. Separate Tier-2 source lint for ``HJBounds.AlgebraicCertificates``
     (``native_decide`` allowed; zero ``sorry``, ``admit``, ``@[extern]``,
     ``@[csimp]``, ``unsafe``, or custom ``axiom``).
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"

TIER1_FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[csimp]", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("axiom", re.compile(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom\b")),
]

TIER2_FORBIDDEN = [p for p in TIER1_FORBIDDEN if p[0] != "native_decide"]

THM_DECL_RE = re.compile(
    r"(?m)^(?:(?:private|protected|noncomputable|unsafe)\s+)*(theorem|lemma)\s+([^\s:(]+)"
)


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments (`--`, nested `/- ... -/`) and string/char literals with spaces."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def discover_tier1_modules() -> list[str]:
    """Read module imports from `lean/HJBounds.lean` in declared order."""
    root_lean = (LEAN_DIR / "HJBounds.lean").read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(root_lean)
    mods = re.findall(r"(?m)^\s*import\s+(HJBounds\.[A-Za-z0-9_.']+)\s*$", stripped)
    if not mods:
        raise RuntimeError("No HJBounds.* imports found in lean/HJBounds.lean")
    return mods


def audit_static_sources() -> dict[str, int]:
    """Check cheat-free static hygiene across Tier-1 modules and Tier-2 AlgebraicCertificates."""
    mods = discover_tier1_modules()
    public_cnt = 0
    private_cnt = 0

    for mod in mods:
        rel_path = Path(*mod.split(".")).with_suffix(".lean")
        full_path = LEAN_DIR / rel_path
        if not full_path.is_file():
            raise FileNotFoundError(f"Imported Tier-1 module missing: {full_path}")
        raw = full_path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)

        for label, pat in TIER1_FORBIDDEN:
            m = pat.search(cleaned)
            if m:
                line_no = cleaned[: m.start()].count("\n") + 1
                raise AssertionError(
                    f"Forbidden Tier-1 token `{label}` in {rel_path.as_posix()}:{line_no}"
                )

        for m in THM_DECL_RE.finditer(cleaned):
            line_start = cleaned.rfind("\n", 0, m.start()) + 1
            prefix = cleaned[line_start : m.start() + len(m.group(0))]
            if re.search(r"\bprivate\b", prefix):
                private_cnt += 1
            else:
                public_cnt += 1

    tier2_path = LEAN_DIR / "HJBounds" / "AlgebraicCertificates.lean"
    if not tier2_path.is_file():
        raise FileNotFoundError(f"Tier-2 module missing: {tier2_path}")
    tier2_cleaned = strip_lean_comments_and_strings(tier2_path.read_text(encoding="utf-8"))
    for label, pat in TIER2_FORBIDDEN:
        m = pat.search(tier2_cleaned)
        if m:
            line_no = tier2_cleaned[: m.start()].count("\n") + 1
            raise AssertionError(
                f"Forbidden Tier-2 token `{label}` in AlgebraicCertificates.lean:{line_no}"
            )
    tier2_thms = len(THM_DECL_RE.findall(tier2_cleaned))

    return {
        "tier1_modules": len(mods),
        "tier1_public": public_cnt,
        "tier1_private": private_cnt,
        "tier1_source_total": public_cnt + private_cnt,
        "tier2_source_total": tier2_thms,
    }


def audit_kernel_collect_axioms(skip_build: bool = False) -> dict[str, int]:
    """Run Lean 4 `Lean.collectAxioms` across all `.thmInfo` constants in `HJBounds`."""
    if shutil.which("lake") is None:
        raise RuntimeError("`lake` executable not found on PATH.")

    if not skip_build:
        subprocess.run(["lake", "build", "HJBounds"], cwd=LEAN_DIR, check=True)
        subprocess.run(
            ["lake", "build", "HJBounds.AlgebraicCertificates"], cwd=LEAN_DIR, check=True
        )

    lean_metaprog = """import Lean
import HJBounds

open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut totalThms : Nat := 0
  let mut constructive : Nat := 0
  let mut nonEmptyValid : Nat := 0
  let mut bad : List String := []
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    let inCore := s.startsWith "HJBounds." || s.startsWith "_private.HJBounds." || s.startsWith "HJ42."
    let inTier2 :=
      s.startsWith "HJBounds.AlgebraicCertificates." ||
      s.startsWith "_private.HJBounds.AlgebraicCertificates."
    if inCore && !inTier2 && !cinfo.isUnsafe then
      match cinfo with
      | .thmInfo _ =>
        if !(name.isInternal && !s.startsWith "_private.HJBounds.") then
          totalThms := totalThms + 1
          let axs ← collectAxioms name
          if axs.isEmpty then
            constructive := constructive + 1
          else
            nonEmptyValid := nonEmptyValid + 1
          for ax in axs do
            if !allowed.contains ax then
              bad := s!"{name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
      | _ => pure ()
  IO.println s!"COLLECT_AXIOMS_SUMMARY total={totalThms} constructive={constructive} classical_or_propext={nonEmptyValid} bad={bad.length}"
  if !bad.isEmpty then
    for msg in bad do
      IO.eprintln s!"FORBIDDEN_AXIOM {msg}"
    throwError "One or more Tier-1 HJBounds theorems depend on non-standard axioms."
"""

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_metaprog,
        text=True,
        capture_output=True,
        cwd=LEAN_DIR,
        check=True,
    )
    out = proc.stdout + "\n" + proc.stderr
    m = re.search(
        r"COLLECT_AXIOMS_SUMMARY\s+total=(\d+)\s+constructive=(\d+)\s+classical_or_propext=(\d+)\s+bad=(\d+)",
        out,
    )
    if not m:
        raise RuntimeError(f"Did not receive COLLECT_AXIOMS_SUMMARY from Lean:\n{out}")
    res = {
        "kernel_thmInfo_total": int(m.group(1)),
        "kernel_constructive": int(m.group(2)),
        "kernel_classical_or_propext": int(m.group(3)),
        "kernel_bad": int(m.group(4)),
    }
    assert res["kernel_bad"] == 0, f"Forbidden axioms reported:\n{out}"
    assert res["kernel_thmInfo_total"] > 0
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description="Exhaustive Lean 4.35.0 axiom auditor for HJBounds.")
    parser.add_argument(
        "--skip-build",
        action="store_true",
        help="Assume `lake build HJBounds` has already completed in lean/.",
    )
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run comment/string-stripped source lint without invoking `lake`.",
    )
    args = parser.parse_args()

    static_stats = audit_static_sources()
    print(
        f"[OK] Static Lean lint: {static_stats['tier1_modules']} Tier-1 modules, "
        f"{static_stats['tier1_source_total']} theorems "
        f"({static_stats['tier1_public']} public, {static_stats['tier1_private']} helper) "
        f"— ZERO sorry/admit/native_decide/extern/csimp/unsafe/axiom; "
        f"Tier-2 AlgebraicCertificates ({static_stats['tier2_source_total']} decls) clean.",
        flush=True,
    )

    if args.static_only:
        return

    if shutil.which("lake") is None:
        print("  [SKIP] `lake` not found on PATH; skipping Lean kernel collectAxioms check.")
        return

    kernel_stats = audit_kernel_collect_axioms(skip_build=args.skip_build)
    print(
        f"[OK] Kernel Lean.collectAxioms audit: {kernel_stats['kernel_thmInfo_total']} total "
        f"HJBounds `.thmInfo` declarations verified "
        f"({kernel_stats['kernel_constructive']} constructive `[]`, "
        f"{kernel_stats['kernel_classical_or_propext']} within `[propext, Classical.choice, Quot.sound]`, "
        f"0 forbidden).",
        flush=True,
    )


if __name__ == "__main__":
    main()
