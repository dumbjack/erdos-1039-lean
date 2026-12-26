# Erdős Problem #1039 (Roots of Unity Variant) — Lean 4 Formalization

This repository contains a Lean 4.36.0 formalization of the Erdős–Herzog–Piranian (1958) upper bound on the largest open disc contained in the polynomial lemniscate of $f(z) = z^n - 1$:

$$\rho(z^n - 1) \le \frac{\pi}{2n} \qquad (n \ge 1),$$

corresponding to `Erdos1039.erdos_1039.variants.roots_of_unity` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1039.lean).

## Proof Overview

For any open disc $B(c, r) \subseteq \{w \in \mathbb{C} : |w^n - 1| < 1\}$ with $r > 0$:

1. **Factorization**: $\prod_{i=0}^{n-1} (w - e^{2\pi i \cdot i / n}) = w^n - 1$.
2. **Origin exclusion & outer radius**: Since $|0^n - 1| = 1$, we have $r \le |c|$. Approaching the radial boundary point along $c / |c|$ gives $(|c| + r)^n \le 2 \le (1 + 1/n)^n$, hence $|c| + r \le 1 + 1/n$.
3. **Angular bound**: Setting $\alpha = \pi / (2n)$ and $w_\pm = c \cos\alpha \cdot e^{\pm i\alpha}$, both points satisfy $|w_\pm - c| = |c| \sin\alpha$ and $w_+^n + w_-^n = 0$. Since $|w^n - 1| < 1 \implies \operatorname{Re}(w^n) > 0$, they cannot both lie in $B(c, r)$, forcing $r \le |c| \sin\alpha$.
4. **Conclusion**: Using $1/n \le \sin\alpha \le \alpha$ for $\alpha = \pi/(2n) \in (0, \pi/2]$,
   $$r\left(1 + \frac{1}{n}\right) \le r(1 + \sin\alpha) \le (|c| + r)\sin\alpha \le \left(1 + \frac{1}{n}\right)\alpha \implies r \le \frac{\pi}{2n}.$$

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only (`0` `sorry` in `Solution.lean`).

```bash
lake build Challenge Solution
```

## References

- P. Erdős, F. Herzog, and G. Piranian, *Metric properties of polynomials*, J. Analyse Math. 6 (1958), 125–148.
- [Erdős Problem #1039](https://www.erdosproblems.com/1039)

## Proof development

Hong Haomiao (洪浩淼) directed the project and maintains this repository. Gemini Neon generated and debugged the Lean proofs. Agents checked the target statements and ran the verification workflow.
