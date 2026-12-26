# What to read

This guide explains what the Lean files prove about *Light Doping Makes the Strongly Repulsive Hubbard Model Ferromagnetic on the Scale of the Holes* and where to look.

## The short version

1. The five statements in `RegistryChallenge.lean` cover the two main theorems. Theorem 1.1 gives the uniform spin correlation limit at finite or infinite repulsion. Theorem 1.2 gives the limiting hole process and two spin bounds in windows. The comparison includes the remark after Theorem 1.1 for finite repulsion. Its infinite-repulsion counterpart is a separate result in the library.
2. Everything is proved from Lean's three axioms alone (`propext`, `Classical.choice`, `Quot.sound`). No outside result is assumed. This includes the positivity bounds for the continuum pair functions in $d = 2$ and $d = 3$, which Lean's kernel verifies via rational interval certificates (`decide +kernel`, without `native_decide`).
3. To trust the result you need to read the statements in `RegistryChallenge.lean`, with the definitions at its beginning. `HubbardFerro/Model.lean` has the same definitions. Lean checks the rest.

The comments above the compared theorems summarize the hypotheses explained below. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment. In the imported libraries `HubbardCoexistence/`, `HubbardDoping/`, `HubbardTexture/`, and `HubbardPlane/`, theorem and section numbers refer to the four earlier papers in the series.

## The compared statements

`RegistryChallenge.lean` has the definitions and five theorems with open proofs. It imports Mathlib only. `RegistrySolution.lean` imports `HubbardFerro` and proves the five statements under the same names. The two window proofs combine the assembly results with the existence and uniqueness theorem in `Holes/CARAndDPP.lean`.

| Paper | Lean |
| --- | --- |
| Theorem 1.1, finite $U$, $c \in [\rho_*, \infty]$ | `HubbardFerro.theorem_1_1_finiteU` |
| Theorem 1.1, $U = \infty$ | `HubbardFerro.theorem_1_1_infU` |
| Remark after Theorem 1.1 (thermodynamic limit first, finite $U$) | `HubbardFerro.theorem_1_1_iterated` |
| Theorem 1.2 ($0 < c < \infty$), parts (i)–(ii), $H$ and $H_{tJ}$ / near-ground states, with unique $\mu_{\mathrm{dpp}}$ | `HubbardFerro.theorem_1_2` |
| Theorem 1.2 ($U = \infty$ or $\delta R^d \to \infty$), parts (i)–(ii), with unique $\mu_{\mathrm{dpp}}$ | `HubbardFerro.theorem_1_2_inf` |

Here is how the five statements fit together.

- **The limiting law.** In each version of Theorem 1.2, exactly one probability law has the specified determinantal correlations and satisfies the stated limits. To see that the correlations alone determine the law, read `HubbardFerro.Holes.dpp_exists_unique_proved` in `Holes/CARAndDPP.lean`. It proves existence and uniqueness for every positive energy and window size, independently of any convergent sequence.
- **Near-ground states in Theorem 1.2.** For every $ℓ>0$ in `theorem_1_2`, take $R → ∞$, $L/R → ∞$ and $δR^d → c$ with $0<c<∞$. The state hypothesis allows either Hubbard ground states (`IsHubbardGround`) or projected states with energy at most $F_h + \eta_n$ (`IsNearTJGround`) where $\eta_n / (NJ) \to 0$; exact $H_{tJ}$ ground states are the special case $\eta_n = 0$. With $δ → 0$, $Lδ^{1/d} → ∞$ and length $δ^{-1/d}$, `theorem_1_2_inf` covers exact $U = \infty$ ground states as well as finite-$U$ Hubbard ground states and projected states with energy excess $o(\delta^{1+2/d} N)$ when $\delta R^d \to \infty$.
- **Thermodynamic limit first (`theorem_1_1_iterated`).** For every $ℓ,ζ>0$ there is a $δ_0>0$. For every $0<δ≤δ_0$ and finite $U≥4(1+ζ)(ρ_*/δ)^{(d+2)/d}$, there are $r>0$ and $L_0$ such that all even $L≥\max(4,L_0)$ and $h≤N$ with $|h/N-δ|≤rδ$ satisfy the lower bound $1/4-ζ$ for every Hubbard ground state. The distance cutoff is $ℓδ^{-1/d}$ at the target density, even when the actual density differs slightly.
- **Supporting results.** The bounds in Lemmas 2.1 and 2.2 are in `Excess.lemma_2_1_proved` and `Excess.lemma_2_2_proved`. For the last two nonnegativity assertions of (2.5), see `Excess.lemma_2_1_nonnegative_traces`. The mean count limits are `Hubbard.theorem_1_2_mean_holes_proved` and `Hubbard.theorem_1_2_mean_holes_inf_proved`. The examples in `Hubbard.consistency_sequences_exist_proved` cover every positive finite scaled density and infinite repulsion.

**Values that Lean fills in.** Lean assigns default values to division by zero, `sInf` of an empty set, and a real `liminf` whose eventual lower bounds are empty or unbounded above. None of these affects the theorems: $L \ge 4$ implies $N = L^d > 0$; $1 \le h \le N$ implies $\delta = h/N > 0$ and the electron sector $N - h$ is nonempty; $U > 0$ implies $R > 0$; for $L/R \to \infty$ (or $L\delta^{1/d} \to \infty$), $|W_\ell(x)| > 0$ eventually; `avgBoxSpinNorm` is bounded in $[0, 1 + 2/|W|]$ eventually; and in `theorem_1_1_iterated`, $\delta > 0$ and $a = \text{exchangeDensity } d > 0$ (proved in `HubbardCoexistence`) imply $\rho_* > 0$.

For projected states, `Total.lemma_3_1_proved` and `Total.lemma_3_1_inf_proved` give a finite-weight retained excess bound as in Lemma 3.1(c), for a diagonal choice of cutoff parameters tending to zero. The finite-density theorem also proves parts (a) and (b). The coupled estimates with the label law and localized matrices of equation (3.2) enter separately through `Typical/Section41Mid.lean`, `Typical/Section41Ens.lean` and `Typical/Section41.lean`. For the thermodynamic limit first at infinite repulsion, see `Assembly.theorem_1_1_iterated_infU_proved` in `Typical/InfiniteLimit.lean`.

## The kernel-verified certificates for Lemma 2.1

The proof of Lemma 2.1 uses a strictly positive lower bound for $K≠0$ on the continuum pair function $\Xi_0(K)$ at a slightly larger turning weight $\theta' > \theta$: $\theta' = 0.535 > 0.534$ in $d = 2$ (`HubbardFerro/Cert2D/`) and $\theta' = 0.348 > 0.347$ in $d = 3$ (`HubbardFerro/Cert3D/`).

- **Two dimensions (`Cert2D`).** Reuses the polar-coordinate decomposition and soundness proof of `HubbardPlane.Pair`, with a new rational cell grid checked by `decide +kernel` at $\theta' = 0.535$, combined with analytic small-$|K|$ and large-$|K|$ bounds (`HubbardFerro.Cert2D.prop_5_6`).
- **Three dimensions (`Cert3D`).** The 35 data files `D01`–`D35` cover the interval $[327/65536,100]$ at $θ'=0.348$. The proof uses that calculation for $0.01≤|K|<100$ and analytic estimates for $0<|K|≤0.01$ and $|K|≥100$ (`HubbardFerro.Cert3D.prop_5_5`).

Because `decide +kernel` runs reduction inside Lean's kernel, no external compiler or `native_decide` is trusted.

## How the proofs are organized

`HubbardCoexistence`, `HubbardDoping`, `HubbardTexture`, and `HubbardPlane` are the libraries of the four earlier papers on the same model. `HubbardFerro` adds:

| Paper section | Files in `HubbardFerro/` |
| --- | --- |
| Model, window, point-process, and excess definitions | `Model.lean`, `Defs.lean` |
| Kernel certificates for $\Xi_0(K) > 0$ ($d = 2$ and $d = 3$) | `Cert2D/`, `Cert3D/` |
| Section 2: Lemma 2.1 and Lemma 2.2 (multiscale excess, Fermi shell, lattice pair bound) | `Excess/FermiShell.lean`, `Excess/Lemma21Core.lean`, `Excess/LatticeJ2D.lean`, `Excess/LatticeJ3D.lean`, `Excess/Lemma22.lean`, `Excess/LatticeJ.lean` |
| Section 3: Lemma 3.1 (cutoff boundary fraction, pure torus measurement, retained excess) | `Total/Section3.lean`, `Total/RetainedExcess.lean` |
| Section 4.1. Typical windows and assembly of Theorems 1.1 and 1.2 | `Typical/Section41Front.lean`, `Typical/Section41Mid.lean`, `Typical/Section41Back.lean`, `Typical/Section41Spin.lean`, `Typical/Section41Ens.lean`, `Typical/Section41.lean`, `Typical/InfiniteLimit.lean` |
| Section 4.2: Trace-norm bounds, CAR quasi-free states, Wick formula, DPP existence/uniqueness | `Holes/TraceNorm.lean`, `Holes/CARAndDPP.lean` |
| Section 4.3: Cell spin lower bounds and $\mathbf{S}_W^2$ estimates | `Spins/Section43.lean` |
| Section 4.4: Schrieffer–Wolff and dephasing transfer from Hubbard to projected $t$-$J$ | `Hubbard/Section44.lean` |
| Section 4.5: Uniform ferromagnetism at every distance up to $\ell \delta^{-1/d}$ | `Sec45/EveryDistance.lean` |
| Modular proof interfaces | `Hooks.lean` |

## Reading the hypotheses

Each sequence uses even tori of side at least four. The limit statements take between one and $N$ holes at each index. A sequence satisfying the paper's positive-density scaling has at least one hole eventually, so one can discard a finite initial segment. The ground-state and projected-state definitions already require a positive operator of trace one. Lean repeats these two facts as `hpos` and `htr` to construct the probability law. The positive length follows from positive $U$ or positive hole density. The bounds on the mixing weight follow from its definition and positivity of the critical density.

The definition of `exchangeDensity` uses a limit superior. The theorem `HubbardCoexistence.Phys.exchange_density_tendsto` proves convergence along even tori and positivity. Each theorem treats one choice of model along the sequence. If the model alternates, apply the corresponding statements on the infinite subsequences of each kind. They give the same limiting conclusions.

## Proof differences from the paper

None of these changes any theorem statement.

1. **Determinantal point process convergence.** The proof of `Holes.dpp_exists` uses discrete Fermi modes and a weak limit on the space of finite configurations. In `Holes.dpp_unique`, bounds on the factorial moments justify a generating function expansion. Comparing its coefficients identifies the laws for every possible point count. The theorem `Holes.tendsto_pointConfig_of_factorialMoments` gives convergence in law from factorial moment convergence and a uniform growth bound.
2. **Continuum pair-function positivity.** The paper reports new calculations at the shifted turning weights. Lean independently proves sufficient bounds for nonzero momenta at those same weights using rational interval certificates evaluated by the kernel.

## How to check the scope

Run `./scripts/check.sh` in this folder to build the proofs and check the kernel axioms of the five mapped results. Run `lake env lean PrintAxioms.lean` to see the same information for the supporting results and intermediate interfaces. The comparison command `lake comparator` checks the five proved statements against the independent statement file. The second kernel, nanoda, checks the exported proof terms.

Only the imported parts of the four earlier libraries are included. References in their comments to `pinned_integrand_integrable` and `section_1_1_exchange_density` refer to the original `HubbardCoexistence/Paper/Satisfiable.lean`. The names `section_1_3_minimal_energy` and `section_1_3_undoped_energy` refer to the original `HubbardDoping/Paper/Reference.lean`. These four results are outside the import chain of this proof.

## What is not formalized

- The remarks on uniform integrability and the fraction of holes in nearly ferromagnetic regions, as separate conclusions.
- The physical commentary in the abstract and Section 1.3 excluding polarons, bounded-hole droplets, and bounded-width stripes (qualitative consequences of Theorem 1.2).
- The discussion of numerical studies and earlier literature in Section 1.2.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
