# Box-Free 2-Colorings of $11 \times 11 \times 11$ and $5 \times 7 \times 51$ Grids (Disproof of Alm–Miller Problems 1 and 3)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization exhibiting explicit 2-colorings with **zero** monochromatic axis-parallel $2 \times 2 \times 2$ boxes on both $11 \times 11 \times 11$ ($0$ of $166{,}375$ boxes) and $5 \times 7 \times 51$ ($0$ of $267{,}750$ boxes), together with a proof that no box-free 2-coloring exists for $5 \times 7 \times c$ with $c \ge 53$. This disproves two open problems of Jeremy F. Alm and Alex Miller ([arXiv:2611.19635](https://arxiv.org/abs/2611.19635)):
- **Problem 1:** conjectured minimum of $8$ monochromatic boxes on $11^3$ — disproved ($0$ boxes).
- **Problem 3:** conjectured $N(5, 7) = 50$ — disproved ($51 \le N(5, 7) \le 52$).

## Exported Theorems (`Challenge.lean`)

- `AlmMillerBoxColorings.exists_boxFree_11_11_11`
- `AlmMillerBoxColorings.exists_boxFree_5_7_51`
- `AlmMillerBoxColorings.not_exists_boxFree_5_7_53`
- `AlmMillerBoxColorings.not_exists_boxFree_5_7_of_ge`
- `AlmMillerBoxColorings.exists_boxFree_2_2_2`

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

- J. F. Alm and A. Miller, *Box-free 2-colorings of 3D grids*, [arXiv:2611.19635](https://arxiv.org/abs/2611.19635) (2026), Problems 1 and 3.

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
