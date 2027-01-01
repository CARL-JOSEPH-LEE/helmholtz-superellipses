module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.PaperProblems.HelmholtzSuperellipse

@[expose] public section

/-! Direct versions of the conclusions used in the paper. -/
namespace Superellipse

open SuperellipseGrad

variable {a b k : ℝ} {n : ℕ} {u : ℂ → ℝ}

/-- The real oval has infinitely many points. The first coordinate of
the parametrization already separates all parameters in the unit interval. -/
theorem infinite_oval (ha : 0 < a) (hb : 0 < b) (hn : n ≠ 0) :
    {p : ℝ × ℝ | a * p.1 ^ n + b * p.2 ^ n = 1}.Infinite := by
  let A := a ^ ((n : ℝ)⁻¹)
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have hAn : A ^ n = a := Real.rpow_inv_natCast_pow ha.le hn
  let f : ℝ → ℝ × ℝ := fun t =>
    (t / A, ((1 - t ^ n) / b) ^ ((n : ℝ)⁻¹))
  have hi : Function.Injective f := by
    intro t s h
    exact (div_left_inj₀ hA.ne').mp (congrArg Prod.fst h)
  apply ((Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).image hi.injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  have ht' : 0 ≤ (1 - t ^ n) / b :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le)) hb.le
  change a * (t / A) ^ n + b * (((1 - t ^ n) / b) ^ ((n : ℝ)⁻¹)) ^ n = 1
  rw [div_pow, hAn, Real.rpow_inv_natCast_pow ht' hn, mul_div_cancel₀ _ ha.ne',
    mul_div_cancel₀ _ hb.ne']
  ring

/-- The finite-intersection formulation for a nonzero field. -/
theorem finite_trace (hk : 0 < k) (hu : helm k u) (hne : u ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hn : 4 ≤ n) (he : Even n) :
    {p : ℝ × ℝ | a * p.1 ^ n + b * p.2 ^ n = 1 ∧
      u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = 0}.Finite := by
  by_contra hz
  exact hne (SuperellipseFinish.rigidity hk hu ha hb hn he hz)

/-- Zero Dirichlet data on the oval force the global solution to vanish. -/
theorem vanishing (hk : 0 < k) (hu : helm k u)
    (ha : 0 < a) (hb : 0 < b) (hn : 4 ≤ n) (he : Even n)
    (hz : ∀ x y : ℝ, a * x ^ n + b * y ^ n = 1 →
      u ((x : ℂ) + (y : ℂ) * Complex.I) = 0) : u = 0 :=
  SuperellipseFinish.rigidity hk hu ha hb hn he
    ((infinite_oval ha hb (by omega : n ≠ 0)).mono fun p hp => ⟨hp, hz _ _ hp⟩)

/-- The specific quartic and frequency convention in Agranovsky and Quinto. -/
theorem quartic {w : ℝ} (hw : 0 < w) (hu : helm (w ^ 2) u)
    (ha : 0 < a) (hb : 0 < b)
    (hz : ∀ x y : ℝ, a * x ^ 4 + b * y ^ 4 = 1 →
      u ((x : ℂ) + (y : ℂ) * Complex.I) = 0) : u = 0 :=
  vanishing (by positivity : 0 < w ^ 2) hu ha hb le_rfl (by decide : Even 4) hz

end Superellipse
