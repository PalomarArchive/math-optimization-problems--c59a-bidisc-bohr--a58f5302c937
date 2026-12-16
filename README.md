# A Lower Bound for the Bidisc Bohr Radius

We prove in Lean 4.36.0 (`Mathlib v4.36.0`) that the Bohr radius $K_2$ of the open unit bidisc $\mathbb{D}^2$ (entry `59a`, denoted $C_{59}$ in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/59a.html)) satisfies

$$K_2 \ge \frac{2101}{6938} > 0.302825021620063.$$

Kirschenman reported $K_2 \ge 4192/13843$ via an unrefereed degree-10 matrix-cube relaxation. Our degree-12 certificate increases this value by $47 / 96042734 \approx 4.89 \times 10^{-7}$ (and improves the unstarred catalog baseline $0.3024$ of Abi-Farah by $\approx 4.25 \times 10^{-4}$). The `59a` catalog also lists stronger unrefereed candidate lower bounds of $7471/24671 \approx 0.302825179^*$ (Kawane, 2026-12-15) and $0.302825198405^*$ (Wright, 2026-12-16). The Lean statement takes a local Taylor expansion (`HasBidiscCoefficients`) as explicit input, and this repository has not undergone independent review. See the [proof overview](lower-bound-lean/README.md) and [formalization metadata](lower-bound-lean/formalization.yaml).

- Main theorem: `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound` (`lower-bound-lean/Solution.lean`)
- Comparator config: [`lower-bound-lean/comparator.json`](lower-bound-lean/comparator.json)
- Axiom listing: `lower-bound-lean/AxiomAudit.lean`

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build Solution AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Portions copyright Shivam Patel (Apache-2.0).

This repository is licensed under the [Apache License, Version 2.0](LICENSE); see [`NOTICE`](NOTICE) for attribution of the six shared `Optim.BohrRadius` interface definitions from `Shivamshaiv/bidisc-bohr-certificate@27464dce`.
