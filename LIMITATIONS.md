# Limitations & Honest Verification Boundaries — Campaign v62.0

1. **Open Asymptotic Conjectures Remain Open:**
   Nothing in this repository proves Erdős Problem #142 ($\sum_{a\in A} 1/a < \infty \implies A$ contains arbitrarily long APs, $10{,}000), improves Kelley–Meka / Bloom–Sisask (`M01`), improves Green–Tao / Leng–Sah–Sawhney (`M03`, `M04`), improves Green–Sawhney (`M06`), resolves exact $r_3(\mathbb{F}_3^n)$ exponent beyond Ellenberg–Gijswijt (`M29`), or resolves $W(k)$ / DHJ / Sárközy asymptotic walls (`M35`, `M40`, `S1–S5`).

2. **Scope of the `C_4c` Reclamation Certificate:**
   - The Lean 4 kernel proves the exact zero-float `atanh` reduction `MU = 5805185281049/10^13 > 580518528100/10^12 => C_4c < 2.505331884318 < ZachL111 2.505331884336507`.
   - The full 65,536-bin `check_vector`, `marked_checks`, and `coefficient_checks` verification of `MU = 5805185281049/10^13` is an exact zero-float Python `Fraction` certificate (`data/c4c_v62_cert.json.gz`) verified against the pinned upstream `two-regime-tower` (`SHA-256: 84c664f2...`) and `cached_profile.json` (`SHA-256: 911e5b8f...`) analytic reduction of Zach Lewis (`ZachL111/tower-interpolation`). Full end-to-end formalization of the underlying analytic tower reduction in Lean 4 remains future work.

3. **Scope of Tier-4, Tier-5, and Tier-6 Rankin Lifts:**
   - Every finite certificate for $k = 14..21, 26, 27$ (`D2_P5`, `D4_M3`, `D8_MIXED`, `k=26/27` octic) and $k = 62$ (Tier-6 Stage 2) is **100% verified inside the Lean 4 kernel** (`decide +kernel`), along with all 40 exact `log2Hi 5` Rankin constant derivations (`k = 14..32` and `k = 44..64`).
   - The four large $m = 7$ Tier-6 Stage-2 certificates (`k = 44, 48, 52, 56`, 14,406 words each) were verified verbatim by unmodified `tier-six-lifts/verify.py::verify_s2_lift()` in exact zero-float `Fraction` arithmetic; their exact `(U, L, rho)` vectors are archived in `data/v62_master_verified_bundle.json`, and their downstream `C_44..C_61` constant derivations are verified in Lean 4 (`tier6_all21_v62_records_beat_lewis`).
   - Lengths $k = 8, 9, 10, 11, 12, 13$ remain held by Zach Lewis (`ZachL111/paired-quadratic-lifts`, `ZachL111/higher-k-lifts`); our independent search confirmed Lewis's exact optima on Stage 1 ($m \le 10$), Stage 2 ($m \le 12$), and Stage 3 ($m \in \{8, 16\}$) for $k = 9..13$.

4. **Finite Extremals vs. Asymptotics:**
   - Our universal Lean 4 proofs for Paley independence $r_{\mathrm{sq}}(\mathbb{Z}/p\mathbb{Z}) = \alpha(P_p)$ (`p = 97..257`) and exact 2D corners $c_2(\mathbb{Z}/6\mathbb{Z}) = 15$ (`c_2(\mathbb{Z}/7\mathbb{Z}) \ge 20`) are finite exact extremals; they do not yield asymptotic improvements to Furstenberg–Sárközy or Shkredov/Jaber–Liu–Lovett–Ostuni–Sawhney corners bounds.

5. **AI-Assistance Disclosure:**
   This repository (certificate searches, Lean 4 formalizations, Python verification scripts, and LaTeX exposition) was produced with AI-assisted research tooling under the author's direction, with every formal claim independently checked by the Lean 4.36.0 kernel, `leanchecker --fresh`, and zero-float AST-audited Python oracles.
