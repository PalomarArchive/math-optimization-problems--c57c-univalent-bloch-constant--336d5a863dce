# A Lower Bound for the Univalent Bloch Constant (`C_57c`)

This repository formalizes the lower bound $B_u \ge 1531 / 2500 = 0.6124$ on the univalent Bloch constant ([`teorth/optimizationproblems` entry `57c`](https://teorth.github.io/optimizationproblems/constants/57c.html)) in Lean 4.36.0 with Mathlib v4.36.0. This bound is below the best known Arb-assisted lower bound $0.619$ (Wikström 2026); the contribution here is the Lean-checked formal proof.

- Proof overview, prior bounds, and verification instructions: [`lower-bound-lean/README.md`](lower-bound-lean/README.md)
- Main theorem: `C57c.c57c_univalent_bloch_lower_bound` (`lower-bound-lean/Solution.lean`)
- Comparator config: [`lower-bound-lean/comparator.json`](lower-bound-lean/comparator.json)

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
