# A Lower Bound for the Bidisc Bohr Radius

We prove in Lean 4.36.0 (`Mathlib v4.36.0`) that the Bohr radius $K_2$ of the open unit bidisc $\mathbb{D}^2$ (denoted $C_{59}$ in [`teorth/optimizationproblems` entry `59a`](https://teorth.github.io/optimizationproblems/constants/59a.html)) satisfies

$$K_2 \ge \frac{2101}{6938} > 0.302825021620063.$$

Extending the degree-10 matrix-cube relaxation of Kirschenman (`4192/13843*`) to degree 12 improves that bound by $47 / 96042734 \approx 4.89 \times 10^{-7}$ (and Abi-Farah's `0.3024` by $\approx 4.25 \times 10^{-4}$). The Lean formalization takes a local Taylor expansion (`HasBidiscCoefficients`) as explicit input; see [`lower-bound-lean/README.md`](lower-bound-lean/README.md) and [`lower-bound-lean/formalization.yaml`](lower-bound-lean/formalization.yaml) for the proof overview, prior bounds, modeling scope, and verification instructions.

- Main theorem: `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound` (`lower-bound-lean/Solution.lean`)
- Comparator config: [`lower-bound-lean/comparator.json`](lower-bound-lean/comparator.json)
- Axiom check: `lower-bound-lean/AxiomAudit.lean`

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

Copyright (c) 2026 G. Du.

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
