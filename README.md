# Multi-Scale Affine Rough-Jump Option Pricing and Minimum-Variance Hedging

Lean 4 + Mathlib formalization packaged for the Palomar Registry. `Challenge.lean` is the specification containing 65 intentional `sorry` placeholders checked against `Solution.lean` by Comparator per `comparator.json`; `Solution.lean` and the supporting `OptionPricingMSARJ` proof library (`226` declarations explicitly listed in `OptionPricingMSARJ/Verify.lean`) prove all 65 compared theorems with zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only (Palomar submission is pending).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion destination (prior to release):** https://mathdiscoveries.org/results/option-pricing-beyond-bs
- **Verification package:** standalone Palomar Lean 4 package (supplied directly prior to public repository publication)
- **License:** Apache-2.0

## Build and Check

Default Lake targets (`lakefile.toml`) build `OptionPricingMSARJ`, `Challenge`, and `Solution` only; `OptionPricingMSARJ.Sanity` and `OptionPricingMSARJ.Verify` are not imported by the default targets and must be built explicitly. A fresh clean elaboration from this standalone package requires network access (or a pre-populated `.lake/packages` cache) to fetch the pinned Mathlib dependency (`leanprover-community/mathlib4`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, `v4.35.0` in `lake-manifest.json`), whereas offline source and transcript inspection does not. Run the complete standalone verification sequence from the package root:

```bash
# 1. Build default library and comparator targets (OptionPricingMSARJ, Challenge, Solution)
lake build

# 2. Elaborate all 191 sanity/witness theorems and audit all 226 declarations
lake build OptionPricingMSARJ.Sanity OptionPricingMSARJ.Verify

# 3. Reproduce the #check and #print axioms transcript matching OptionPricingMSARJ/axioms.out
lake env lean OptionPricingMSARJ/Verify.lean

# 4a. Trigger the pinned Palomar preflight workflow (.github/workflows/palomar-preflight.yml)
gh workflow run palomar-preflight.yml

# 4b. Or inspect Solution axioms locally for all 65 theorems listed in comparator.json
python3 -c 'import json; c=json.load(open("comparator.json")); print("import Solution\n" + "\n".join(f"#print axioms {t}" for t in c["theorem_names"]))' | lake env lean --stdin
```

Full Palomar Comparator theorem-signature and transitive-definition comparison between `Challenge.lean` and `Solution.lean` against `comparator.json` (65/65 compared theorems, permitted axioms `{propext, Classical.choice, Quot.sound}`) is pinned in [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) (`PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@14aa8d6b3c2f14a8540605e37144560b9a00e7e7`, `comparator_config_path: "comparator.json"`).

## Domain-Modeling Conventions

- **`OptionPricingMSARJ.exactKernel`:** Pointwise identification with the singular fractional rough-volatility kernel $t^{H - 1/2} / \Gamma(H + 1/2)$ holds on positive lags $t > 0$ for $0 < H < 1/2$. At the singular endpoint $t = 0$, Lean's totalized real power `Real.rpow` assigns the value `0`, which serves as an almost-everywhere representative and does not change the $L^1$ integral in C15.
- **`OptionPricingMSARJ.expJumpDensity`:** Encodes the positive-half-line exponential jump-mark density expression $\frac{1}{\mu} e^{-x/\mu}$ (parameterized by positive mean jump magnitude $\mu > 0$, `Real.exp (-x / μ) / μ`) without a separate indicator $\mathbf{1}_{x > 0}$ on $x \le 0$. All five jump-mark integral theorems (C46–C50) integrate strictly over the positive half-line $x \in (0, \infty)$ (`Set.Ioi 0`), where `expJumpDensity` agrees identically with the positive-support density $\frac{1}{\mu} e^{-x/\mu} \mathbf{1}_{x > 0}$.
- **`OptionPricingMSARJ.ssviTotalVarDeriv` / `ssviTotalVarSecondDeriv`:** Smooth-slice log-moneyness derivatives are evaluated on $|\rho| < 1$ where the radical divisor `ssviRad` is strictly positive (at $|\rho| = 1$ with $\theta\varphi \ne 0$, there is a boundary kink at $k = -\rho/\varphi$ where the radical vanishes and the divided formula does not supply classical differentiability).

## Prior Work and Antecedents

- **William McLean**, *"Exponential Sum Approximations for t^(-beta)"* (`https://arxiv.org/abs/1606.00123`) — Inherited method antecedent: bilateral-Laplace trapezoidal exponential-sum quadrature and one-node moment compression for power-law kernels $t^{-\beta}$. This formalization specializes McLean's one-node compression to the infinite geometric left tail $(c_0, \lambda_0)$ and proves its structural properties (positivity, complete monotonicity, uniform Heston limit, Euler reflection cancellation, and closed-head three-way $L^1$ split) in Lean 4; explicit finite-grid bounds are reported as external Python computations in the companion materials (absent from this standalone package).
- **Gregory Beylkin and Lucas Monzón**, *"Approximation by Exponential Sums Revisited"* (`https://doi.org/10.1016/j.acha.2009.08.011`) — Inherited method antecedent: exponential-sum quadrature framework for power-law kernels underlying the Markovian kernel lift. This formalization proves the structural properties of the geometric-tail specialization in Lean 4; explicit finite-grid $K = 3, 4, 5$ bounds are reported as external Python computations in the companion materials (absent from this standalone package).
- **Jim Gatheral and Antoine Jacquier**, *"Arbitrage-Free SVI Volatility Surfaces"* (`https://doi.org/10.1080/14697688.2013.819986`) — This formalization independently proves in Lean 4 the pointwise $\theta$-derivative non-negativity component of Gatheral and Jacquier's (2014) Theorem 4.1 (full surface-level calendar monotonicity over maturity additionally requires $\theta(T)$ non-decreasing in maturity $T$), the uniform wing-slope bound $|w'(k)| < 2$ under $\theta > 0, \varphi > 0, |\rho| < 1$ and $\theta \varphi (1 + |\rho|) < 4$ (`ssvi_wing_slope_bound`), and pointwise Durrleman density positivity $g(k) > 0$ under Theorem 4.2's weak parameter inequalities (`ssvi_thm42_durrleman_pos`; full absence of butterfly arbitrage additionally requires the separate option-price right-tail limit $d_+ \to -\infty$, for which Gatheral and Jacquier's Theorem 4.2 assumes the sufficient strict condition $\theta \varphi (1 + |\rho|) < 4$).
- **Steven L. Heston** (Heston (1993)), *"A Closed-Form Solution for Options with Stochastic Volatility with Applications to Bond and Currency Options"* (`https://doi.org/10.1093/rfs/6.2.327`) — Classical single-factor stochastic-volatility Riccati ODE recovered as an exact nested limit.
- **Fischer Black and Myron Scholes** (Black–Scholes–Merton (1973)), *"The Pricing of Options and Corporate Liabilities"* (`https://doi.org/10.1086/260062`) — Constant-volatility benchmark: its characteristic exponent solves the constant-term phi-ODE in the specialization $\nu = 0, \lambda_v = 0$ with $\kappa = 0 \lor \theta = v_0$ (an algebraic component identity, not recovery of the complete affine characteristic function).
- **Robert C. Merton** (1973), *"Theory of Rational Option Pricing"* (`https://doi.org/10.2307/3003143`) — Rational option pricing foundations for the Black–Scholes–Merton (1973) limit.
- **Roger W. Lee**, *"The Moment Formula for Implied Volatility at Extreme Strikes"* (`https://doi.org/10.1111/j.0960-1627.2004.00200.x`) — Contextual contrast only: Lee's moment formula bounds the asymptotic wing slope limsup w(k)/|k| <= 2 of every arbitrage-free implied-variance smile. The SSVI-specific uniform derivative bound ssvi_wing_slope_bound is a different, model-specific statement and is not Lee's result.
- **David S. Bates**, *"Jumps and Stochastic Volatility: Exchange Rate Processes Implicit in Deutsche Mark Options"* (`https://doi.org/10.1093/rfs/9.1.69`) — Classical constant-intensity Gaussian-jump stochastic-volatility benchmark cited as background (priced separately in Table 4); Lemma 2.18 (`bates_vp_riccati_exact_limit`) instead recovers the variance-proportional exponential-mark (Bates-SVJ-VP) Riccati ODEs as an exact nested limit, which differs from Bates (1996) in both state-dependent intensity and jump-mark law.
- **Eduardo Abi Jaber and Omar El Euch**, *"Multifactor Approximation of Rough Volatility Models"* (`https://doi.org/10.1137/18M1170236`) — Markovian multifactor approximation and lifted Volterra SDE existence cited for outside-Lean Proposition 2.6.
- **Christian Bayer and Simon Breneis**, *"Weak Markovian Approximations of Rough Heston"* (`https://arxiv.org/abs/2309.07023`) — Weak European option pricing error bounds controlled by the $L^1([0, T])$ kernel error and super-polynomial convergence of weak Markovian quadrature lifts for rough Heston, motivating the 3-way $L^1([0, 1])$ kernel-error split.
- **A. E. Whalley and P. Wilmott**, *"An Asymptotic Analysis of an Optimal Hedging Model for Option Pricing with Transaction Costs"* (`https://doi.org/10.1111/1467-9965.00034`) — Asymptotic kappa_tc^(1/3) no-trade-band width motivation cited for outside-Lean Proposition 3.42.
- **Jan Kallsen and Johannes Muhle-Karbe**, *"Option Pricing and Hedging with Small Transaction Costs"* (`https://doi.org/10.1111/mafi.12035`) — Small-transaction-cost singular-control asymptotics cited for outside-Lean Proposition 3.42.
- **Jan Kallsen and Arnd Pauwels**, *"Variance-Optimal Hedging in General Affine Stochastic Volatility Models"* (`https://doi.org/10.1017/S000186780000392X`, abstract/metadata-level) — Direct Markovian affine stochastic-volatility precedent deriving semi-explicit martingale-stock variance-optimal hedges and hedging errors via integral transforms with correlated stock and activity jumps; contrasted in Section 5 against `MS-ARJ`'s certified rough lift, two-scale rough/fast-CIR variance-share decomposition, and IET-COS/Lean package.
- **Yingli Wang and Xiaoyu Wang**, *"Variance-Optimal Hedging in the Rough Hawkes-Heston Model"* (`https://arxiv.org/abs/2609.08541`, full text) — Direct rough-jump hedging precedent deriving Lewis-contour $\mathbb{Q}$-GKW call hedges and proving $L^2(S)$ convergence of predictable $L^1$-regularized-kernel strategies (via shifted fractional kernels) on fixed rough Hawkes-Heston markets with single-scale common self-exciting price-variance jumps; contrasted in Section 5 against `MS-ARJ`'s explicit finite-$K$ geometric-tail lift with outward 2D bounds, two-scale variance-share decomposition, variance-proportional price-only jumps, single-solve IET-COS Greeks, $\kappa_{\mathrm{tc}}^{1/3}$ discrete-rebalancing bands, empirical Deribit/stress benchmarks, and Lean 4 formalization.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel build, `OptionPricingMSARJ/Verify.lean` axiom checks, and local specification comparison recorded in `OptionPricingMSARJ/receipt.json` succeeded; submission to the Palomar Registry and Palomar Comparator workflow execution in the submission pipeline are pending.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
