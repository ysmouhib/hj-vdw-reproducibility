# AGENTS.md — Automated Verification & Contribution Guide

## Repository Overview

`hj-vdw-reproducibility` contains pure-kernel Lean 4.35.0 formalizations (`lean/`), machine-checked certificate files (`certificates/`), standalone verification/audit scripts (`code/`, `src/`), and reproducible search code for Hales–Jewett, van der Waerden, off-diagonal Hales–Jewett, and Number-On-Forehead bounds.

## Canonical Checks

Run these commands from the repository root (`python` >= 3.10 with `numpy` and `scipy`):

```bash
# 1. Exhaustive Lean 4 build + source lint + kernel Lean.collectAxioms audit
python code/audit_lean_axioms.py

# 2. Zero-float pure integer/rational 3D S_4-block audit for HJ_sym(4, 2) <= 38 + self-test
python code/independent_audit_hjsym42_zerotv3d.py --self-test certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n38.json

# 3. Master verification suite (manifest + Lean + exact SOS/Fejer + all lower/offdiag/NOF/collapse suites)
python code/verify_all.py --skip-upper

# 4. Full master suite including dense SDP/Cholesky upper-bound audits (requires ~1.5 GB RAM)
python code/verify_all.py

# 5. Backward-compatible arXiv:2611.22205 suite
python src/verify_all.py
```

## Non-Negotiable Standards

1. **Zero Cheat Tokens in Tier 1 (`lean/HJBounds/*.lean` except `AlgebraicCertificates.lean`):**
   - Never add `sorry`, `admit`, `native_decide`, `@[extern]`, `@[csimp]`, `unsafe`, or custom `axiom`.
   - Every Tier-1 theorem is audited dynamically by `code/audit_lean_axioms.py` using `Lean.collectAxioms`.
   - Tier-2 (`HJBounds.AlgebraicCertificates`) permits `native_decide` strictly for large-prime finite evaluations also independently verified in Python/C.
2. **Line Endings & `certificates/manifest.json`:**
   - `.gitattributes` enforces LF (`\n`) on all text and JSON files.
   - Any script generating or modifying JSON files under `certificates/` must write LF (`\n`) bytes and update `certificates/manifest.json` (`file_count`, `total_bytes`, `sha256`).
3. **Zero Personal Paths or Secrets:**
   - Never commit absolute user home-directory paths (Windows or Unix), local `file`-URI links, or credential files.
4. **Honesty in Claims:**
   - Preserve exact distinctions between **Lean kernel**, **Exact (`Fraction`/integer)**, **2WL RUP**, **Numerical (float64)**, and **SAT solver** checks.
   - Never modify certificate JSON/NPZ/DRUP files without re-running their independent auditors and updating `certificates/manifest.json`.
