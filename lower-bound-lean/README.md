# A Lean Proof of a Lower Bound for the Univalent Bloch Constant

We prove in Lean that the univalent Bloch constant $B_u$ ([`teorth/optimizationproblems` entry `57c`](https://teorth.github.io/optimizationproblems/constants/57c.html)) satisfies

$$B_u \ge \frac{1531}{2500} = 0.6124.$$

For every holomorphic injective function $F : \mathbb{D} \to \mathbb{C}$ on the unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ with $F'(0) = 1$, the image $F(\mathbb{D})$ contains an open disk of every radius $0 < R < 1531 / 2500$. As an algebraic corollary (`(1531/2500)^2 - 3/8 = 211/6250000 > 0`), the main theorem `C57c.c57c_univalent_bloch_lower_bound` also records $B_u > \sqrt{3/8} \approx 0.6123724$.

## Background and Prior Bounds

For such a function $F$, its Bloch radius $\beta(F)$ is the supremum of radii $R > 0$ for which $F(\mathbb{D})$ contains an open disk of radius $R$, and $B_u = \inf_F \beta(F)$.

- **F. Wikström (`[W2026v1]`, `[W2026v2]`)**: proves $B_u \ge 306121 / 500000 = 0.612242$ in v1 Theorem 1.2 (v2 Theorem 1.2(a)) via $2 \times 2$ Grunsky inequalities, and proves the stronger computer-assisted Arb lower bound $B_u \ge 0.619$ in v2 Theorem 1.2(b).
  - *Related formalization*: Wikström also provides a supplementary Lean 4 formalization of $B_u \ge 0.592$ (Theorem 1.1, `doi:10.5281/zenodo.23981385`) taking Grunsky and Fekete–Szegő inequalities as explicit hypotheses.
- **`[P2026]`** (R. Pinho, research direction): reports an unrefereed candidate certificate for $6123 / 10000 = 0.6123$ (`0.61230*` on `teorth/optimizationproblems`, where `*` indicates limited independent verification).

This Lean formalization is unreviewed and lies below Wikström's computer-assisted Arb bound `0.619`; its contribution is a Lean-checked proof exceeding `0.612242` (Wikström Theorem 1.2(a)).

## Sliding Disks Near the Obstruction to Wikström's Center Formula

Wikström (`[W2026v2]`, §7.1) identifies an obstruction near $0.61224277217$ for the center formula (9) in the $2 \times 2$ Grunsky relaxation. We retain this center away from the extremal corner $(s, a_4) = (1/3, 0)$ and allow a real translation near it:

1. Away from the extremal corner, a single omitted value inside the candidate disk contradicts the bounded-image $P^{(2)} \ge 0$ inequality.
2. In the extremal corner, consider disks with centers $c + d$, where $d \in [-\Delta, \Delta]$ ($\Delta = 1/4096$). If none of the open disks is contained in $F(\mathbb{D})$, each corresponding closed disk contains an omitted value.
3. The sets of shifts $d \in [-\Delta, \Delta]$ admitting an omitted value in the left or right closed half-plane are closed and cover $[-\Delta, \Delta]$; endpoint certificates at $d = \pm\Delta$ show both sets are nonempty, so connectedness supplies a common shift $d$ with a witness in each closed half-plane. The auxiliary 5D interval certificates (`Aux5D`) and geometric bounds then confine the two witnesses to opposite angular caps, ensuring that the two omitted values are distinct.
4. A two-point bounded-image Bieberbach–Eilenberg inequality and interval certificates exclude two such omitted values.

## Proof Overview

The proof consists of five stages (62 `.lean` files total; `Solution.lean` imports `UnivalentBloch.MainProof`, transitively covering 59 proof modules without importing `Challenge.lean`):

1. **Normalization and growth estimates (`UnivalentBloch.Normalization`)**:
   For any target radius $0 < r < R = 1531/2500$, chooses a dilation factor $\rho$ with $r/R < \rho < 1$, forms $F_\rho(z) = F(\rho z)/\rho$, maximizes $(1 - |z|^2)|F_\rho'(z)|$ on the closed unit disk, and transfers the resulting disk back to $F(\mathbb{D})$ with radius exceeding $r$. Recentering at an interior maximizer gives the normalized univalent Bloch class $\mathcal{S}_B$, for which $a_2 = 0$ and $|a_3| \le 1/3$; rotation and conjugation then allow us to assume $a_3 = -s$ with $s \in [0, 1/3]$ and $\operatorname{Re}(a_4), \operatorname{Im}(a_4) \ge 0$. Also derives $|f(z)| \le \frac{1}{2}\log\frac{1+|z|}{1-|z|}$ and partial-sum enclosures for $M = \frac{1}{2}\log 49151$.
2. **Area theorems, Grunsky, and Bieberbach–Eilenberg inequalities (`UnivalentBloch.AreaCore`, `UnivalentBloch.AreaTheorems`, `UnivalentBloch.GrunskyBE`)**:
   Constructs holomorphic square roots on $\mathbb{D}$ and proves the exterior and Bieberbach–Eilenberg area theorems via cutoff and divergence integration. Derives the $2 \times 2$ odd-square-root Grunsky contraction, $|a_4| \le \frac{2}{3} - \frac{s^2}{2}$, the single-point $P^{(2)} \ge 0$ inequality, and the two-point Bieberbach–Eilenberg coefficient inequality.
3. **Interval arithmetic and derivative enclosures (`UnivalentBloch.IntervalCore`, `UnivalentBloch.IntervalSound`, `UnivalentBloch.JetSound`)**:
   `IntervalCore` implements Q28 (`2^28`-scaled) integer interval arithmetic, Baumann-style centered-form derivative enclosures, 4D/5D/6D derivative and forward-mode jet checkers, and a partition checker. `IntervalSound` and `JetSound` prove their soundness over $\mathbb{R}$ and $\mathbb{C}$.
4. **Sliding disks and interval certificates (`UnivalentBloch.SlidingDisk`, `UnivalentBloch.Shards.*`, `UnivalentBloch.Cover`)**:
   Proves the sliding-disk connectedness argument and discharges three covering hypotheses via 49 kernel-checked (`decide +kernel`) certificate modules totaling 171 root boxes and 9,301 leaves:
   - Exterior 4D (`Ext01`–`Ext24`): 24 modules, 38 root boxes, 5,266 leaves
   - Auxiliary 5D (`Aux5D`): 1 module, 8 root boxes, 80 leaves
   - Sliding 6D (`Slide01`–`Slide24`): 24 modules, 125 root boxes, 3,955 leaves (3,886 two-point, 33 first-direction, 36 second-direction)
5. **Main theorem assembly (`UnivalentBloch.MainProof`, `Solution.lean`, `AxiomAudit.lean`)**:
   Combines the three covers to prove `C57c.c57c_univalent_bloch_lower_bound`.

## Verification and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0.

- `Solution.lean` and its 59 transitively imported modules contain no `sorry` or `native_decide`; `Solution.lean` does not import `Challenge.lean`. The main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound` (checked by `#guard_msgs` in `AxiomAudit.lean`).
- Offline numerical search scripts that generated the 9,301 interval leaves are not included; Lean verifies all certificate leaves inside the kernel.
- `SHA256SUMS.txt` covers the 68 files in `lower-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Solution AxiomAudit
```

Running `lake build` also builds `Challenge.lean`, whose single intentional Comparator `sorry` placeholder emits one expected warning.

## References

- `[W2026v1]` / `[W2026v2]` F. Wikström, *Bounds for the univalent Bloch-Landau constant*, [`arXiv:2610.34580v1`](https://arxiv.org/abs/2610.34580v1) and [`arXiv:2610.34580v2`](https://arxiv.org/abs/2610.34580v2) (2026); supplementary Lean 4 material `doi:10.5281/zenodo.23981385`.
- `[P2026]` C57c verification packet (`6123/10000`, unrefereed candidate certificate; research direction by R. Pinho), [`rpinho/math-certificates` commit `5861cbde`](https://github.com/rpinho/math-certificates/tree/5861cbdef47c16500a856ad1f1cfb1b0149b608e/c57c/round1) (2026).
- C. Pommerenke, *Univalent Functions*, Vandenhoeck & Ruprecht, Göttingen (1975), ISBN `3-525-40133-7`.
- E. Baumann, *Optimal centered forms*, BIT Numerical Mathematics 28 (1988), no. 1, 80–87, `doi:10.1007/bf01934696`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
