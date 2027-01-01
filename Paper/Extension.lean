module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.PaperProblems.HelmholtzSuperellipse

@[expose] public section

/-! The restriction calculation below adapts lines 695–721 and 738–749 of
HelmholtzSuperellipse.lean (see NOTICE). Here the equation is continued
to arbitrary pairs of complex coordinates, not just scalar multiples of a real pair. -/
noncomputable section
open scoped ContDiff

namespace SuperellipseExtension

def plane : ℂ →L[ℝ] ℂ × ℂ :=
  (Complex.ofRealCLM.comp Complex.reCLM).prod (Complex.ofRealCLM.comp Complex.imCLM)

def dir (v : ℂ × ℂ) (F : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := fderiv ℂ F z v

private theorem smooth_dir {F : ℂ × ℂ → ℂ} (hF : ContDiff ℂ ∞ F) (v : ℂ × ℂ) :
    ContDiff ℂ ∞ (dir v F) := by
  have hf : ContDiff ℂ ∞ (fderiv ℂ F) := hF.fderiv_right (by simp)
  exact hf.clm_apply (contDiff_const (c := v))

/-- Restriction of a complex directional derivative in a real direction. -/
private theorem restrict_dir {u : ℂ → ℝ} {F : ℂ × ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hF : ContDiff ℂ ∞ F)
    (he : ∀ z, F (plane z) = (u z : ℂ)) (v z : ℂ) :
    dir (plane v) F (plane z) = (SuperellipseGrad.dir v u z : ℂ) := by
  have hl := (((hF.differentiable (by simp) (plane z)).hasFDerivAt.restrictScalars ℝ).comp
    z plane.hasFDerivAt)
  have hr := Complex.ofRealCLM.hasFDerivAt.comp z (hu.differentiable (by simp) z).hasFDerivAt
  have heq : F ∘ plane = Complex.ofRealCLM ∘ u := funext he
  rw [heq] at hl
  exact DFunLike.congr_fun (hl.unique hr) v

private theorem restrict_twice {u : ℂ → ℝ} {F : ℂ × ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hF : ContDiff ℂ ∞ F)
    (he : ∀ z, F (plane z) = (u z : ℂ)) (v z : ℂ) :
    dir (plane v) (dir (plane v) F) (plane z) = (SuperellipseGrad.dir v (SuperellipseGrad.dir v u) z : ℂ) :=
  restrict_dir (SuperellipseGrad.contDiff_dir hu v) (smooth_dir hF (plane v)) (restrict_dir hu hF he v) v z

/-- Entire extension with its differential equation on all of ℂ². -/
theorem entire_solution {k : ℝ} {u : ℂ → ℝ} (hk : 0 < k) (hu : SuperellipseGrad.helm k u) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      (∀ z, F (plane z) = (u z : ℂ)) ∧
      ∀ z, dir (1,0) (dir (1,0) F) z + dir (0,1) (dir (0,1) F) z = -(k : ℂ) * F z := by
  obtain ⟨F, hA, he⟩ := SuperellipseExtend.extend hk (SuperellipseGrad.grad hk) hu
  change ∀ z, F (plane z) = (u z : ℂ) at he
  refine ⟨F, hA, he, ?_⟩
  have hF : ContDiff ℂ ∞ F := hA.contDiff
  let G (z : ℂ × ℂ) := dir (1,0) (dir (1,0) F) z + dir (0,1) (dir (0,1) F) z -
    -(k : ℂ) * F z
  have hG : Differentiable ℂ G := by
    have hd (v : ℂ × ℂ) : Differentiable ℂ (dir v (dir v F)) :=
      (smooth_dir (smooth_dir hF v) v).differentiable (by simp)
    exact ((hd (1,0)).add (hd (0,1))).sub ((hF.differentiable (by simp)).const_mul _)
  have hr (z : ℂ) : G (plane z) = 0 := by
    have hx : plane 1 = (1,0) := by simp [plane]
    have hy : plane Complex.I = (0,1) := by simp [plane]
    unfold G
    rw [← hx, ← hy, restrict_twice hu.1 hF he, restrict_twice hu.1 hF he, he,
      ← Complex.ofReal_add, hu.2 z, Complex.ofReal_mul, Complex.ofReal_neg, sub_self]
  have hzero : G = 0 := by
    apply SuperellipseMaximum.continue_zero G Set.univ 1 hG isOpen_univ
      (Set.mem_univ _) one_ne_zero
    intro p _
    rw [one_mul, one_mul]
    exact hr ⟨p.1, p.2⟩
  intro z
  exact sub_eq_zero.mp (congrFun hzero z)

end SuperellipseExtension
end
