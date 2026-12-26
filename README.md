# Gevrey data and finite-time blow-up for the unforced classical Kirchhoff string

**Jianuo Xu** · Hexagon submission **2612.08078** · [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source ZIP](paper/source.zip) · [Lean statements](Challenge.lean) · [Proof imports](Solution.lean)

Consider the Dirichlet string on $(0,\pi)$ with no external force,

$$
u_{tt}-\left(1+\int_0^\pi |u_x|^2\,dx\right)u_{xx}=0.
$$

One pair of real data gives a unique smooth solution of finite maximal lifespan $T$ and satisfies

$$
\sum_{n\ge 1} e^{2r n^{1/s}}\left(n^2|\langle u_0,e_n\rangle|^2+|\langle u_1,e_n\rangle|^2\right)<\infty
\qquad \text{for every }s>1\text{ and every }r>0.
$$

Here $e_n=\sqrt{2/\pi}\sin(nx)$ and integration uses Lebesgue measure. Lean starts its index at zero, so the frequency there is $n+1$.

For each $p>1$ one can choose the data with positive, finite spectral radius for $n/\log^p(\mathrm e+n)$. The data can depend on $p$. For every $\sigma>0$ the squared higher energy
$Z_\sigma=\|A^{1/2+\sigma}u\|_2^2+\|A^\sigma u_t\|_2^2$ tends to infinity with $\log Z_\sigma$ comparable to $(T-t)^{-1/(p-1)}$. The doubled energy stays at $2\,002\,000$. The weak terminal state is smooth and loses at least $1\,001\,000$ units of doubled energy. No subsequence converges strongly in the energy space.

## What to check

The links below use the namespace `Kirchhoff`. The [comparison configuration](comparator.json) lists all 18 targets.

| Paper | Lean theorem | Content |
| --- | --- | --- |
| Theorem 1 and Corollary 2 | [`gevrey_string`](Kirchhoff/Gevrey/Headline.lean) | One solution for each $p$, with all radii, rates, terminal state and energy bounds together |
| §1, (1.4) | [`gevrey_classical`, `gevrey_common_data`, `gevrey_G2`, `gevrey_G1`](Kirchhoff/Gevrey/Main.lean) | Explicit PDE and quantifiers, including one datum for all orders |
| §8 | [`Gevrey.Scale.weighted_iff`](Challenge.lean) | Preservation of membership for each nonnegative weight before $T$ |
| §9, (9.3) | [`Necessary.two_time_sine`](Kirchhoff/Gevrey/TwoTimeSine.lean) | Mode estimate from the initial sine coefficients |
| Theorem 9 and Corollary 10 | [`Necessary.growth`](Kirchhoff/Gevrey/Necessary.lean), [`Necessary.log_growth`](Kirchhoff/Gevrey/NecessaryLog.lean) | Necessary lower bounds and endpoint obstructions |
| Corollary 11 | [`gevrey_breakdown_iff`, `log_breakdown_iff`](Kirchhoff/Gevrey/Main.lean) | Sharp existence thresholds within the two specified scales |
| §10.1 | [`gevrey_power_clock`](Kirchhoff/Gevrey/PowerHeadline.lean) | A separate solution for $s\ge 3$ with $Z_\sigma$ comparable to $(T-t)^{-6\sigma}$ |

The comparison describes weak convergence through all sine coordinates together with a uniform energy bound. The proof also gives [weak convergence in the Hilbert energy space](Kirchhoff/Gevrey/FixedTerminal.lean). For $s\ge 1$ the spatial criterion in (8.7) requires odd periodic extensions of both components of order $s$. That equivalence is proved in the paper only. The constructed data exclude $s=1$. The statements concern smooth lifespans and leave continuation in weaker classes open.

## Reproduction

Use Elan with the checked-in Lean 4.37.1 toolchain and the locked Mathlib revision. From the repository root run

```sh
lake exe cache get
lake build Kirchhoff Challenge Solution
lake env lean -j1 Verify.lean
```

`Verify.lean` prints axiom dependencies for 29 declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean` imports only Mathlib and uses 18 deliberate `sorry` bodies for the independent comparison questions. `Solution.lean` and the proof library contain no such holes and do not import the questions. The expanded statement file keeps the equation and both sets of quantifiers available for inspection in one place.

Run the sandboxed comparison on a compatible Linux host with user namespaces and Bubblewrap available.

```sh
lake comparator --config comparator.json
```

For additional checks on a trusted local build, `python3 scripts/replay.py tmp/replay` exports the declarations and runs checkers serially. It requires a new output directory. This local replay disables sandboxing and cannot establish source isolation.

To rebuild the paper with pdfLaTeX and latexmk run

```sh
cd paper
latexmk -pdf -no-shell-escape -halt-on-error main.tex
```

## Provenance and license

The project adapts Jianuo Xu's [earlier paper](https://hexagonmath.org/pdf/2612.07938v1) and [Lean development at 4b330a2d82b80b1d2d35148af923ff28271aed96](https://github.com/x-jn/kirchhoff-blowup/tree/4b330a2d82b80b1d2d35148af923ff28271aed96), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It reuses the certified transverse connections. Changes include the waiting schedules, estimates for long returns and slow modes, phase selection across truncations, spectral order and terminal bounds, and converse estimates. In the long elliptic intervals the phases in §6 come from the corrected matrices $W_{i,s}$. See the [license](LICENSE), [metadata](formalization.yaml) and [references](paper/gevrey/references.tex).

Jianuo Xu posed the problem and suggested approaches. OpenAI Codex (GPT-6) developed the arguments, drafted the manuscript, wrote the Lean proofs and performed automated checks and reviews. No human checking of the new proofs is claimed.
