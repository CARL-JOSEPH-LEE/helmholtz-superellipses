module

public import Mathlib
public import Conjectures.PaperProblems.HelmholtzSuperellipse

@[expose] public section

namespace Registry

/-- Infinitely many distinct zeros on an even superellipse force the entire planar
field to vanish. Here the positive parameter k is the squared frequency. -/
theorem superellipse_rigidity : ∀ (n : ℕ) (a b k : ℝ) (u : ℂ → ℝ),
    4 ≤ n → Even n → 0 < a → 0 < b → 0 < k →
    ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) u →
    let D := fun (v : ℂ) (f : ℂ → ℝ) (z : ℂ) => fderiv ℝ f z v
    (∀ z : ℂ, D 1 (D 1 u) z + D Complex.I (D Complex.I u) z = -k * u z) →
    {p : ℝ × ℝ | a * p.1 ^ n + b * p.2 ^ n = 1 ∧
      u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = 0}.Infinite →
    u = 0 := Conjectures.PaperProblems.HelmholtzSuperellipse

end Registry
