module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Erdős Problem #1039 (Roots of Unity Variant) — Solution

Elementary proof of `Erdos1039.erdos_1039.variants.roots_of_unity` (Erdős–Herzog–Piranian, 1958):
for the `n`-th roots of unity `z_i = exp(2πi · i / n)` (`n ≥ 1`), the largest open disc
contained in `{w : ‖w^n - 1‖ < 1}` has radius at most `π / (2n)`.
-/

@[expose] public section

namespace Erdos1039

/-- The radius `ρ` of the largest open disc contained in `{w : ‖∏ i, (w - z i)‖ < 1}`. -/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

private lemma prod_roots_of_unity_eq_pow_sub_one (n : ℕ) (hn : 1 ≤ n) (w : ℂ) :
    ∏ i : Fin n, (w - Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / n)) = w ^ n - 1 := by
  let z : Fin n → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / n)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_pow : ∀ i : Fin n, z i ^ n = 1 := by
    intro i
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * (2 * Real.pi * Complex.I * (i : ℂ) / n) =
        (i : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn0]
    rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hz_inj : Function.Injective z := by
    intro i j hij
    dsimp [z] at hij
    have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / n) = 1 := by
      have : 2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / n =
          2 * Real.pi * Complex.I * (i : ℂ) / n - 2 * Real.pi * Complex.I * (j : ℂ) / n := by
        ring
      rw [this, Complex.exp_sub, hij, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at hdiv
    rcases hdiv with ⟨k, hk⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ((i : ℂ) - (j : ℂ)) / n = k := by
      apply mul_left_cancel₀ hpi
      calc (2 * Real.pi * Complex.I) * (((i : ℂ) - (j : ℂ)) / n)
          = 2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / n := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
    have h2 : (i : ℤ) - (j : ℤ) = (k : ℤ) * (n : ℤ) := by
      have h3 : ((i : ℂ) - (j : ℂ)) = (k : ℂ) * (n : ℂ) := (div_eq_iff hn0).mp h1
      exact_mod_cast h3
    have hi : (i : ℤ) < n := Int.ofNat_lt.mpr i.isLt
    have hj : (j : ℤ) < n := Int.ofNat_lt.mpr j.isLt
    have hk0 : k = 0 := by nlinarith
    have hij_int : (i : ℤ) = (j : ℤ) := by rw [hk0, zero_mul] at h2; omega
    exact Fin.ext (Int.ofNat.inj hij_int)
  let p : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C 1
  let q : Polynomial ℂ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hp_deg : p.natDegree = n := Polynomial.natDegree_X_pow_sub_C 1
  have hq_deg : q.natDegree = n := by
    simp [q, Polynomial.natDegree_prod_of_monic, Polynomial.monic_X_sub_C]
  have hq_dvd_p : q ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hz_inj h))))
    · intro i _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [p, hz_pow i]
  have hqp : q = p := by
    rcases hq_dvd_p with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact hp_monic.ne_zero hr
    have hq_ne : q ≠ 0 := hq_monic.ne_zero
    have hr_deg : r.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hr
      rw [hp_deg, Polynomial.natDegree_mul hq_ne hr_ne, hq_deg] at hdeg
      omega
    have hr_monic : r.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hr
      rw [hp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hr_one : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_monic hr_deg
    rw [hr_one, mul_one] at hr
    exact hr.symm
  have heval := congrArg (Polynomial.eval w) hqp
  simpa [p, q, Polynomial.eval_prod] using heval

private lemma re_pos_of_norm_sub_one_lt_one {z : ℂ} (hz : ‖z - 1‖ < 1) : 0 < z.re := by
  have hsq : ‖z - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z - 1)]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hsq
  nlinarith [sq_nonneg z.im]

/-- Erdős, Herzog and Piranian (1958): for `f(z) = z^n - 1`, `ρ(f) ≤ (π/2)/n`. -/
theorem erdos_1039.variants.roots_of_unity (n : ℕ) (hn : 1 ≤ n) :
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n := by
  unfold ρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply Real.sSup_le
  · rintro r ⟨c, hball⟩
    by_cases hr : r ≤ 0
    · exact le_trans hr (by positivity)
    push Not at hr
    have hball' : ∀ w ∈ Metric.ball c r, ‖w ^ n - 1‖ < 1 := by
      intro w hw
      have h : ‖∏ i : Fin n, (w - Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / n))‖ < 1 :=
        hball hw
      rw [prod_roots_of_unity_eq_pow_sub_one n hn w] at h
      exact h
    -- Step 1: 0 ∉ B(c, r), hence 0 < r ≤ ‖c‖
    have hc_ge_r : r ≤ ‖c‖ := by
      by_contra hlt
      push Not at hlt
      have h0 : (0 : ℂ) ∈ Metric.ball c r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hlt
      have h1 := hball' 0 h0
      rw [zero_pow (by omega : n ≠ 0), zero_sub, norm_neg, norm_one] at h1
      linarith
    have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le hr hc_ge_r
    -- Step 2: ‖c‖ + r ≤ 1 + 1 / n
    have hsum_le : ‖c‖ + r ≤ 1 + 1 / (n : ℝ) := by
      have hpow_le : (‖c‖ + r) ^ n ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hcont : Continuous (fun t : ℝ => (‖c‖ + t) ^ n) := by fun_prop
        have hlt_ev : ∀ᶠ t in nhds r, 2 < (‖c‖ + t) ^ n :=
          hcont.continuousAt.eventually (lt_mem_nhds hgt)
        rcases Metric.eventually_nhds_iff.mp hlt_ev with ⟨δ, hδ_pos, hδ⟩
        let t := r - min (δ / 2) (r / 2)
        have ht_pos : 0 < t := by
          have : min (δ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
          linarith
        have ht_lt : t < r := by
          have : 0 < min (δ / 2) (r / 2) := lt_min (by linarith) (by linarith)
          linarith
        have hpow_gt : 2 < (‖c‖ + t) ^ n := by
          apply hδ
          rw [Real.dist_eq]
          have h1 : |t - r| = min (δ / 2) (r / 2) := by
            have : t - r = -min (δ / 2) (r / 2) := by ring
            rw [this, abs_neg, abs_of_pos (lt_min (by linarith) (by linarith))]
          rw [h1]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        let w : ℂ := ((1 + t / ‖c‖ : ℝ) : ℂ) * c
        have hw_ball : w ∈ Metric.ball c r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : w - c = ((t / ‖c‖ : ℝ) : ℂ) * c := by
            dsimp [w]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              div_mul_cancel₀ _ hc_pos.ne']
          exact ht_lt
        have hw_lt : ‖w ^ n - 1‖ < 1 := hball' w hw_ball
        have hw_norm : ‖w‖ = ‖c‖ + t := by
          dsimp [w]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          field_simp [hc_pos.ne']
        have hw_pow_lt : ‖w‖ ^ n < 2 := by
          have htri : ‖w ^ n‖ ≤ ‖w ^ n - 1‖ + ‖(1 : ℂ)‖ := by
            simpa using norm_add_le (w ^ n - 1) 1
          rw [norm_pow, norm_one] at htri
          linarith
        rw [hw_norm] at hw_pow_lt
        linarith
      have hbern : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
        have hinv_ge : (-2 : ℝ) ≤ 1 / (n : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith
        have h1 : (1 : ℝ) + (n : ℝ) * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ n :=
          one_add_mul_le_pow hinv_ge n
        have h2 : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
        linarith
      have hpow_le' : (‖c‖ + r) ^ n ≤ (1 + 1 / (n : ℝ)) ^ n := le_trans hpow_le hbern
      exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by positivity) hpow_le'
    -- Step 3: r ≤ ‖c‖ * sin(π / (2n))
    let α : ℝ := Real.pi / (2 * n)
    have hα_pos : 0 < α := by positivity
    have hα_le : α ≤ Real.pi / 2 := by
      dsimp [α]
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_nonneg : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (by linarith [Real.pi_pos])
    have hr_le_sin : r ≤ ‖c‖ * Real.sin α := by
      by_contra hgt
      push Not at hgt
      let w₁ : ℂ := c * (Real.cos α : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
      let w₂ : ℂ := c * (Real.cos α : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)
      have hw₁_dist : ‖w₁ - c‖ = ‖c‖ * Real.sin α := by
        have hfac : w₁ - c =
            c * (Complex.I * (Real.sin α : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
          dsimp [w₁]
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have hsc : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq α
          linear_combination c * hsc - c * (Real.sin α : ℂ) ^ 2 * Complex.I_sq
        rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hsin_nonneg,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw₂_dist : ‖w₂ - c‖ = ‖c‖ * Real.sin α := by
        have hfac : w₂ - c =
            c * (-(Complex.I * (Real.sin α : ℂ)) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) := by
          dsimp [w₂]
          rw [Complex.exp_mul_I]
          have hsc : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq α
          have hcos : Complex.cos ((-α : ℝ) : ℂ) = (Real.cos α : ℂ) := by
            rw [← Complex.ofReal_cos, Real.cos_neg]
          have hsin : Complex.sin ((-α : ℝ) : ℂ) = -(Real.sin α : ℂ) := by
            rw [← Complex.ofReal_sin, Real.sin_neg]; push_cast; ring
          rw [hcos, hsin]
          linear_combination c * hsc - c * (Real.sin α : ℂ) ^ 2 * Complex.I_sq
        rw [hfac, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hsin_nonneg,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw₁_ball : w₁ ∈ Metric.ball c r := by
        rw [Metric.mem_ball, dist_eq_norm, hw₁_dist]; exact hgt
      have hw₂_ball : w₂ ∈ Metric.ball c r := by
        rw [Metric.mem_ball, dist_eq_norm, hw₂_dist]; exact hgt
      have hre₁ : 0 < (w₁ ^ n).re := re_pos_of_norm_sub_one_lt_one (hball' w₁ hw₁_ball)
      have hre₂ : 0 < (w₂ ^ n).re := re_pos_of_norm_sub_one_lt_one (hball' w₂ hw₂_ball)
      have hsum_zero : w₁ ^ n + w₂ ^ n = 0 := by
        dsimp [w₁, w₂]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have h1 : (n : ℂ) * ((α : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I := by
          dsimp [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
        have h2 : (n : ℂ) * (((-α : ℝ) : ℂ) * Complex.I) = -((Real.pi / 2 : ℂ) * Complex.I) := by
          push_cast; rw [show (n : ℂ) * (-(α : ℂ) * Complex.I) = -((n : ℂ) * ((α : ℂ) * Complex.I)) by ring, h1]
        rw [h1, h2, Complex.exp_pi_div_two_mul_I, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
        simp [mul_neg]
      have hre_zero : (w₁ ^ n).re + (w₂ ^ n).re = 0 := by
        have := congrArg Complex.re hsum_zero
        simpa using this
      linarith
    -- Step 4: Combine with 1/n ≤ sin α ≤ α = π / (2n)
    have hsin_ge : 1 / (n : ℝ) ≤ Real.sin α := by
      have h := Real.mul_le_sin hα_pos.le hα_le
      have hsimp : 2 / Real.pi * α = 1 / (n : ℝ) := by
        dsimp [α]; field_simp [Real.pi_ne_zero, hn_pos.ne']
      linarith
    have hsin_le : Real.sin α ≤ α := Real.sin_le hα_pos.le
    have hfinal : r * (1 + 1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) * α := by
      calc r * (1 + 1 / (n : ℝ))
          ≤ r * (1 + Real.sin α) := by nlinarith
        _ = r + r * Real.sin α := by ring
        _ ≤ ‖c‖ * Real.sin α + r * Real.sin α := by linarith
        _ = (‖c‖ + r) * Real.sin α := by ring
        _ ≤ (1 + 1 / (n : ℝ)) * Real.sin α := by nlinarith
        _ ≤ (1 + 1 / (n : ℝ)) * α := by nlinarith
    have hpos_fac : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
    have hr_le_α : r ≤ α := by nlinarith
    have hα_eq : α = Real.pi / 2 / n := by dsimp [α]; ring
    linarith
  · positivity

end Erdos1039
