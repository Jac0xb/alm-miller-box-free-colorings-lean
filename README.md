# Box-Free 2-Colorings of $11 \times 11 \times 11$ and $5 \times 7 \times 51$ Grids (`arXiv:2611.19635`)

Lean 4 (`v4.35.0` + Mathlib) formalization combining two original explicit 2-colorings with **zero** monochromatic axis-parallel $2 \times 2 \times 2$ boxes on $11 \times 11 \times 11$ ($0$ of $166{,}375$ boxes) and $5 \times 7 \times 51$ ($0$ of $267{,}750$ boxes) with a formalization of the double-counting upper bound showing no box-free 2-coloring exists for $5 \times 7 \times c$ with $c \ge 53$.

Relative to Jeremy F. Alm and Alex Miller ([arXiv:2611.19635](https://arxiv.org/abs/2611.19635), November 2026):
- **Problem 1:** improves upon Alm–Miller's $10 \times 10 \times 10$ box-free cube and their $8$-box coloring on $11^3$ ($0$ monochromatic boxes on $11^3$).
- **Problem 3:** improves upon Alm–Miller's $5 \times 7 \times 50$ construction, establishing $51 \le N(5, 7) \le 52$ alongside the formalized counting upper bound $c \le 52$.

*Priority and ancillary checks:* Improvements are stated relative to the cited constructions in Alm–Miller ([arXiv:2611.19635](https://arxiv.org/abs/2611.19635)); broader priority across the wider literature is left open. An elementary $2 \times 2 \times 2$ anti-vacuity check (`exists_boxFree_2_2_2`) is retained only as an ancillary check in `Solution` modules, not as a selected theorem in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

- `AlmMillerBoxColorings.exists_boxFree_11_11_11`
- `AlmMillerBoxColorings.exists_boxFree_5_7_51`
- `AlmMillerBoxColorings.not_exists_boxFree_5_7_53`
- `AlmMillerBoxColorings.not_exists_boxFree_5_7_of_ge`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- J. F. Alm and A. Miller, *Constructive and computational methods for extremal and near-extremal box colorings*, [arXiv:2611.19635](https://arxiv.org/abs/2611.19635) (2026), Problems 1 and 3.
- J. Cooper, S. Fenner, and S. Purewal, *Monochromatic Boxes in Colored Grids*, SIAM J. Discrete Math. **25**(3) (2011), 1054–1068, [arXiv:0810.3019](https://arxiv.org/abs/0810.3019).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
