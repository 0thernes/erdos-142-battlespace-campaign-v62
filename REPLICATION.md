# Independent Replication Instructions — Campaign v62.0

## Prerequisites
- Lean 4 toolchain `leanprover/lean4:v4.36.0` (installed automatically via `elan` from `lean-toolchain`; **zero Mathlib download required!**)
- Python 3.10+ (standard library only — zero third-party packages required for `scripts/verify_v62.py`)
- The [archived PDF](dist/Donahue_2026_erdos142_battlespace_campaign_v62.pdf) is in `dist/`. To produce a local `paper/main.pdf`, run `tectonic paper/main.tex` from the repository root.

## Step-by-Step Verification

```bash
# 1. Build all 7 standalone zero-Mathlib Lean 4 modules + axiom audit
lake build CampaignV62 VerifyAxioms

# 2. Independent kernel re-verification from scratch
lake env leanchecker --fresh CampaignV62

# 3. Verify zero sorry / admit / native_decide / custom axioms in source
! grep -rnE '\b(sorry|admit|native_decide)\b|^axiom\b' CampaignV62/ CampaignV62.lean VerifyAxioms.lean

# 4. Run zero-float AST-audited Python oracle + VerifyAxioms check + live sorry tamper test
python3 scripts/verify_v62.py --check-lean

# 5. Optional: rebuild AMS-LaTeX monograph PDF
cd paper && tectonic main.tex
```

## Expected Runtime
- Lean 4 full build (`lake build CampaignV62 VerifyAxioms`): ~3–4 minutes on a modern desktop / Ubuntu CI runner.
- `lake env leanchecker --fresh CampaignV62`: ~1–2 minutes.
- `python3 scripts/verify_v62.py --check-lean`: ~3 seconds.
