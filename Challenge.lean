module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Erdős Problem #1039 (Roots of Unity Variant) — Challenge

Formal statement of `Erdos1039.erdos_1039.variants.roots_of_unity` from
`FormalConjectures/ErdosProblems/1039.lean` (Erdős–Herzog–Piranian, 1958).
-/

@[expose] public section

namespace Erdos1039

/-- The radius `ρ` of the largest open disc contained in `{w : ‖∏ i, (w - z i)‖ < 1}`. -/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

/-- Erdős, Herzog and Piranian (1958): for `f(z) = z^n - 1`, `ρ(f) ≤ (π/2)/n`. -/
theorem erdos_1039.variants.roots_of_unity (n : ℕ) (hn : 1 ≤ n) :
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n := by
  sorry

end Erdos1039
