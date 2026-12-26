# Light Doping Makes the Strongly Repulsive Hubbard Model Ferromagnetic on the Scale of the Holes

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25586833](https://doi.org/10.5281/zenodo.25586833)).

The Hubbard model describes electrons that hop between nearest neighbors on a lattice and repel each other when two occupy the same site. The theorems concern ground states on the square lattice ($`d = 2`$) and the simple cubic lattice ($`d = 3`$) at strong repulsion $`U`$ (including $`U = \infty`$) and low hole density $`\delta = h/N`$. The statements on spin correlations and hole positions are about the actual Hubbard and projected $`t`$–$`J`$ Hamiltonians on the fermionic Fock space of the even torus $`\Lambda = (\mathbb{Z}/L\mathbb{Z})^d`$.

Both main theorems are proved using only Lean's three standard axioms. The proof includes the positivity bounds for the continuum pair functions in both dimensions. Lean's kernel checks rational interval certificates for intermediate momenta. Analytic estimates handle small and large nonzero momenta. The library also proves that the determinantal correlations alone determine the determinantal component of the limiting mixture.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and five compared theorems. It imports Mathlib only. The library in `lean/HubbardFerro/` (building on `lean/HubbardPlane/`, `lean/HubbardTexture/`, `lean/HubbardDoping/`, and `lean/HubbardCoexistence/`) proves the theorems, and `lean/RegistrySolution.lean` collects them.

The sector has $`N-h`$ electrons. Double occupation can make the number of empty sites greater than the electron deficit $`h`$. The parameters are $`d \in \{2, 3\}`$, $`\Lambda = (\mathbb{Z}/L\mathbb{Z})^d`$ with $`L \ge 4`$ even and $`N = L^d`$ sites, $`1 \le h \le N`$ holes, $`\delta = h/N`$. The hopping amplitude is $`1`$, the Hubbard Hamiltonian is $`H = -\sum_{\langle x,y\rangle, \sigma} (c^*_{x\sigma} c_{y\sigma} + c^*_{y\sigma} c_{x\sigma}) + U \sum_x n_{x\uparrow} n_{x\downarrow}`$ for $`U > 0`$, and the projected $`t`$–$`J`$ Hamiltonian is $`H_{tJ} = \Pi V_{\mathrm{hop}} \Pi - J \sum_{\langle x,y\rangle} P_{xy}`$ with $`J = 4/U`$ (and $`J = 0`$ at $`U = \infty`$). Further, $`R = J^{-1/(d+2)} = (U/4)^{1/(d+2)}`$, $`a`$ is the exchange density of the undoped Heisenberg antiferromagnet, $`\tau_2 = \pi`$, $`\tau_3 = 4\pi/3`$, $`L_{1,d} = (1 + d/2)^{-1} \tau_d / (2\pi)^d`$, $`\varrho(m) = (\tau_d / (2\pi)^d) m^{d/2}`$, $`\kappa_d = (a / L_{1,d})^{2/(d+2)}`$, $`\rho_* = \varrho(\kappa_d)`$, $`p = \min(1, c/\rho_*)`$, $`m_c = \kappa_d`$ for $`c \le \rho_*`$ and $`\varrho(m_c) = c`$ for $`c \ge \rho_*`$, and $`\varrho(m_\infty) = 1`$.

1. **Ferromagnetism on the scale of the holes** (Theorem 1.1): `theorem_1_1_finiteU`, `theorem_1_1_infU`. Along sequences of even tori $`L \ge 4`$ with $`1 \le h \le N`$, $`\delta \to 0`$, $`L \delta^{1/d} \to \infty`$, and either $`U > 0`$ with $`\delta R^d \to c \in [\rho_*, \infty]`$ (ground states of $`H`$, pure or mixed) or $`U = \infty`$ (ground states of $`H_{tJ}`$ at $`J = 0`$, pure or mixed), for every $`\ell > 0`$ the translation-averaged spin correlation $`\frac{1}{N} \sum_{x \in \Lambda} \langle \mathbf{S}_x \cdot \mathbf{S}_{x+y} \rangle`$ converges to $`\frac{1}{4}`$ uniformly over all $`0 < |y| \le \ell \delta^{-1/d}`$.
2. **Thermodynamic limit first** (Remark after Theorem 1.1): `theorem_1_1_iterated`. For every $`\ell > 0`$ and $`\zeta > 0`$ there is $`\delta_0 > 0`$ such that for every $`0 < \delta \le \delta_0`$ and finite $`U \ge 4 (1 + \zeta) (\rho_* / \delta)^{(d+2)/d}`$, there exist $`r > 0`$ and $`L_0`$ such that on every even torus $`L \ge \max(4,L_0)`$ with $`h \le N`$ and $`|h/N - \delta| \le r \delta`$, every Hubbard ground state satisfies $`\frac{1}{N} \sum_{x \in \Lambda} \langle \mathbf{S}_x \cdot \mathbf{S}_{x+y} \rangle \ge \frac{1}{4} - \zeta`$ for all $`0 < |y| \le \ell \delta^{-1/d}`$.
3. **Windows on the scale of the holes** (Theorem 1.2, $`0 < c < \infty`$): `theorem_1_2`. Along even tori $`L \ge 4`$ with $`U > 0`$, $`1 \le h \le N`$, $`R \to \infty`$, $`L/R \to \infty`$, and $`\delta R^d \to c`$, for ground states of $`H`$, ground states of $`H_{tJ}`$, or projected states with $`h`$ holes whose $`H_{tJ}`$ energy is at most $`F_h + \eta_n`$ with $`\eta_n / (NJ) \to 0`$, and for every $`\ell > 0`$, there is a unique determinantal point process $`\mu_{\mathrm{dpp}}`$ of $`\mathbf{1}(-\Delta < m_c)`$ on $`[-\ell/2, \ell/2]^d`$ such that (i) the rescaled empty-site positions in a window $`W_\ell(x)`$ of side $`\ell R`$ with uniform center $`x`$, measured from that center and divided by $`R`$, converge in law to $`(1 - p) \delta_\emptyset + p \mu_{\mathrm{dpp}}`$, and (ii) $`\liminf \mathbb{E}\langle \mathbf{S}_W^2 \rangle (\frac{1}{2}|W|)^{-2} \ge p`$ and $`\mathbb{E}\langle \mathbf{1}_A \mathbf{S}_W^2 \rangle (\frac{1}{2}|W|)^{-2} - \mathbb{E}\langle \mathbf{1}_A \rangle \to 0`$, where $`A`$ is the event that $`W = W_\ell(x)`$ contains at least one empty site.
4. **Large scaled density and infinite repulsion** (Theorem 1.2, `theorem_1_2_inf`). Assume $`\delta \to 0`$ and $`L\delta^{1/d}\to\infty`$ in both cases. At $`U=\infty`$ take exact projected ground states. For finite $`U>0`$, assume also $`\delta R^d\to\infty`$ and take Hubbard ground states or projected states of energy at most $`F_h+o(\delta^{1+2/d}N)`$. The conclusions of item 3 hold with length $`R'=\delta^{-1/d}`$, weight $`p=1`$ and Fermi energy $`m_\infty`$.

The library also proves the thermodynamic-limit-first bound at infinite repulsion. The questions of long-range order and connectivity of the hole-rich region remain open.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs, and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
