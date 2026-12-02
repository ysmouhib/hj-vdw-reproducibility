# Contributing to `hj-vdw-reproducibility`

Contributions (new certificates, tighter bounds, independent auditors, and Lean 4 formalizations) are welcome, subject to strict reproducibility and mathematical exactness standards.

## Workflow

1. **Keep the main branch green:** Every push and pull request runs `.github/workflows/verify.yml` (Lean 4.35.0 kernel build & exhaustive `Lean.collectAxioms` check, `certificates/manifest.json` SHA-256 verification, zero-float rational/integer audits, C99/2WL RUP checks, and independent cross-checkers).
2. **Audit before proposing changes:**
   - For Lean 4 additions: place pure-kernel proofs in `lean/HJBounds/` with zero `sorry`, `admit`, `native_decide`, `@[extern]`, `@[csimp]`, `unsafe`, or custom `axiom`, and verify via:
     ```bash
     python code/audit_lean_axioms.py
     ```
   - For new certificate files under `certificates/`: update `certificates/manifest.json` (LF line endings, exact byte length and SHA-256) and include a standalone zero-shared-code verifier plus a soundness/negative-control check against known tight witnesses.
   - Keep `CITATION.cff`, `.zenodo.json`, `docs/BLUEPRINT.md`, `docs/RESULTS_AND_TABLES.md`, and `README.md` synchronized with exact verified bounds and counts.
3. **Attribution & Citations:** Clearly credit prior literature (`arXiv:1504.02753`, `arXiv:1810.09767`, `arXiv:2606.22155`, `arXiv:2607.02226`, `arXiv:2607.18111`, `arXiv:2609.31798`, `arXiv:2610.32000`, `arXiv:2611.22205`, `arXiv:2612.00469`) and external contributors.
