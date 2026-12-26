<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ferromagnetism-scale-of-holes-hubbard-model/
<!-- LIVE-LINKS-END -->

# Light Doping Makes the Strongly Repulsive Hubbard Model Ferromagnetic on the Scale of the Holes

Theorem numbers as in version 1 of the paper.

Here $h$ is the electron deficit. At finite $U$, double occupation can make the number of empty sites larger than $h$. The proof treats the square and simple cubic lattices on even tori of side $L ≥ 4$ with $N = L^d$ sites and $N-h$ electrons. Write $δ=h/N$, $J=4/U$ and $R=(U/4)^{1/(d+2)}$ for finite $U>0$. The joint limits take $1 ≤ h ≤ N$. The observables are averaged over translations, and the states can be pure or mixed.

The constant $ρ_*$ is the critical scaled density defined in `rhoStarConst` from the undoped exchange density and the free-fermion density. In each theorem the choice of state family applies along the whole sequence.

## Main results

**Theorem 1.1.** As $δ → 0$ and $Lδ^{1/d} → ∞$, the translation-averaged spin dot product with spin components $σ^a/2$ tends to $1/4$ uniformly at every nonzero distance up to $ℓδ^{-1/d}$, for every fixed $ℓ>0$. This holds for Hubbard ground states when $δR^d$ tends to a value in $[ρ_*,∞]$ (`theorem_1_1_finiteU`) and for exact projected ground states at infinite repulsion (`theorem_1_1_infU`). The remark taking the thermodynamic limit first is compared for finite $U$ (`theorem_1_1_iterated`). The infinite-repulsion version is proved separately in the library (`Assembly.theorem_1_1_iterated_infU_proved`).

**Theorem 1.2.** For a uniform random window of side $ℓR$, the rescaled empty-site positions converge in law to a mixture of the empty configuration and a determinantal process. The theorem also gives a lower bound on the normalized mean squared spin and an asymptotic identity for windows containing a hole. There are two scaling regimes.

- For $R → ∞$, $L/R → ∞$ and $δR^d → c$ with $0<c<∞$, `theorem_1_2` covers Hubbard ground states and projected states with energy at most $F_h+o(NJ)$, including projected ground states. Here $F_h$ is the minimum projected energy and the determinantal weight is $p=\min(1,c/ρ_*)$.
- For $δ → 0$ and $Lδ^{1/d} → ∞$, `theorem_1_2_inf` uses length $δ^{-1/d}$ and weight one. It covers exact projected ground states at infinite repulsion. For finite $U$ with $δR^d → ∞$ it covers Hubbard ground states and projected states with energy at most $F_h+o(δ^{1+2/d}N)$.

Both compared statements conclude that exactly one law has the specified determinantal correlations and satisfies the limits. The library also proves uniqueness from the correlations alone (`Holes.dpp_exists_unique_proved`).

## Supporting results

- Lemma 2.1 bounds the excess energy. Lean checks rational interval certificates for intermediate momenta with `decide +kernel`. Analytic estimates cover small and large nonzero momenta.
- Lemma 2.2 bounds changes under translations of the spin direction field extended by zero outside $Ω$. It also bounds the number of sites in $Ω$ where the one-particle density matrix vanishes.
- For projected states near the minimum energy, the library proves Lemma 3.1(a)–(b) and a finite-weight form of (c). The exported bounds give suitable matrices for a diagonal choice of cutoffs. The window proof separately derives the coupled estimates with the original label law and the matrices of equation (3.2).
- The library proves convergence of the mean number of empty sites per window. It constructs examples of the scaling sequences for every positive finite $c$ and at infinite repulsion.

The remarks on uniform integrability and the fraction of holes in nearly ferromagnetic regions are not formalized separately. The physical interpretations concerning polarons, droplets and stripes, the literature discussion and the numerical studies in the introduction are outside the formalization. The correlation bounds concern the scale of the hole spacing. They leave long-range order open.

The one file with open proofs is `RegistryChallenge.lean`. It states the five compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv`.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the libraries and `RegistrySolution`, and verifies via `#print axioms` that every declaration in `CLAIM_MAP.tsv` uses only Lean's three standard axioms. Run `lake comparator` separately to compare the proofs with the five statements in `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
