module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.PaperProblems.HelmholtzSuperellipse

@[expose] public section

noncomputable section
open scoped ContDiff

namespace SuperellipseConsumer

open SuperellipseGrad

/-- Real points of the superellipse where the field vanishes. -/
def zeros (a b : ℝ) (n : ℕ) (u : ℂ → ℝ) : Set (ℝ × ℝ) :=
  {p | a * p.1 ^ n + b * p.2 ^ n = 1 ∧ u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = 0}

/-- The analytic input, discharged by the main theorem in selection. -/
def Rigidity (k : ℝ) : Prop :=
  0 < k → ∀ {u : ℂ → ℝ}, helm k u → ∀ {a b : ℝ}, 0 < a → 0 < b →
    ∀ {n : ℕ}, 4 ≤ n → Even n → (zeros a b n u).Infinite → u = 0

def phase (x y : ℝ) : ℂ →L[ℝ] ℝ := x • Complex.reCLM + y • Complex.imCLM

theorem phase_apply (x y : ℝ) (z : ℂ) : phase x y z = x * z.re + y * z.im := rfl

/-- A plane wave with both real quadratures. Its squared frequency is `x^2 + y^2`. -/
def wave (x y A B : ℝ) (z : ℂ) : ℝ :=
  A * Real.cos (phase x y z) + B * Real.sin (phase x y z)

theorem smooth_wave (x y A B : ℝ) : ContDiff ℝ ∞ (wave x y A B) :=
  (contDiff_const.mul (phase x y).contDiff.cos).add
    (contDiff_const.mul (phase x y).contDiff.sin)

theorem dir_wave (v : ℂ) (x y A B : ℝ) :
    dir v (wave x y A B) = wave x y (B * phase x y v) (-A * phase x y v) := by
  funext z
  have hd : HasFDerivAt (phase x y) (phase x y) z := (phase x y).hasFDerivAt
  have hw := (hd.cos.const_mul A).fun_add (hd.sin.const_mul B)
  unfold dir wave
  rw [hw.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

variable {ι : Type*}

/-- Sum over a finite set of wavevectors `(x i, y i)` with cosine and sine weights `A i, B i`. -/
def field (s : Finset ι) (x y A B : ι → ℝ) (z : ℂ) : ℝ :=
  ∑ i ∈ s, wave (x i) (y i) (A i) (B i) z

theorem field_eval (s : Finset ι) (x y A B : ι → ℝ) (u v : ℝ) :
    field s x y A B ((u : ℂ) + (v : ℂ) * Complex.I) =
      ∑ i ∈ s, (A i * Real.cos (x i * u + y i * v) +
        B i * Real.sin (x i * u + y i * v)) := by
  simp [field, wave, phase_apply]

theorem field_zero (s : Finset ι) (x y A B : ι → ℝ) :
    field s x y A B 0 = ∑ i ∈ s, A i := by simp [field, wave]

theorem dir_field (v : ℂ) (s : Finset ι) (x y A B : ι → ℝ) :
    dir v (field s x y A B) =
      field s x y (fun i => B i * phase (x i) (y i) v)
        (fun i => -A i * phase (x i) (y i) v) := by
  funext z
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (wave (x i) (y i) (A i) (B i)) z :=
    fun i _ => (smooth_wave _ _ _ _).differentiable (by simp) z
  unfold dir field
  rw [fderiv_fun_sum hd, sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (dir_wave v (x i) (y i) (A i) (B i)) z

theorem helm_field {k : ℝ} {s : Finset ι} {x y : ι → ℝ} (A B : ι → ℝ)
    (hf : ∀ i ∈ s, x i ^ 2 + y i ^ 2 = k) : helm k (field s x y A B) := by
  refine ⟨ContDiff.sum fun i _ => smooth_wave (x i) (y i) (A i) (B i), fun z => ?_⟩
  simp only [dir_field, field, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hf i hi]
  simp [wave, phase_apply]
  ring

/-- If a wavevector has no parallel competitor, a zero field forces both its coefficients
to vanish. Differentiating perpendicular to a competitor removes it without losing the
distinguished mode. No separation between the other wavevectors is required. -/
theorem recover {s : Finset ι} {x y A B : ι → ℝ} {i : ι}
    (hi : i ∈ s) (hp : x i ^ 2 + y i ^ 2 ≠ 0)
    (hsep : ∀ j ∈ s, i ≠ j → x i * y j ≠ y i * x j)
    (hz : field s x y A B = 0) : A i = 0 ∧ B i = 0 := by
  classical
  have hzero (v : ℂ) : dir v 0 = 0 := by funext z; simp [dir]
  induction s using Finset.strongInductionOn generalizing A B with
  | _ s ih =>
    by_cases h : ∃ j ∈ s, i ≠ j
    · obtain ⟨j, hj, hij⟩ := h
      let v := (y j : ℂ) - (x j : ℂ) * Complex.I
      have hj0 : phase (x j) (y j) v = 0 := by simp [v, phase_apply]; ring
      have hi0 : phase (x i) (y i) v ≠ 0 := by
        simpa [phase_apply, v, sub_eq_add_neg] using sub_ne_zero.mpr (hsep j hj hij)
      let C := fun l => B l * phase (x l) (y l) v
      let D := fun l => -A l * phase (x l) (y l) v
      have hd : field (s.erase j) x y C D = 0 := by
        have hdz := congrArg (dir v) hz
        rw [dir_field, hzero, ← Finset.insert_erase hj] at hdz
        funext z
        have hz' := congrFun hdz z
        simp only [field, Finset.sum_insert (Finset.notMem_erase j s)] at hz'
        simpa [field, C, D, hj0, wave] using hz'
      have hrec : C i = 0 ∧ D i = 0 :=
        ih (s.erase j) (Finset.erase_ssubset hj) (A := C) (B := D)
          (Finset.mem_erase.mpr ⟨hij, hi⟩)
          (fun l hl => hsep l (Finset.mem_of_mem_erase hl)) hd
      exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp hrec.2).resolve_right hi0),
        (mul_eq_zero.mp hrec.1).resolve_right hi0⟩
    · have hs : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j hj => Classical.byContradiction fun hji => h ⟨j, hj, Ne.symm hji⟩⟩
      subst s
      have hA := congrFun hz 0
      have hB := congrArg (dir ((x i : ℂ) + (y i : ℂ) * Complex.I)) hz
      rw [dir_field, hzero] at hB
      have hm := congrFun hB 0
      simp [field_zero] at hA
      simp [field_zero, phase_apply] at hm
      exact ⟨hA, hm.resolve_right (by simpa [pow_two] using hp)⟩

/-- A separating family of real linear measurements contains a square invertible subsystem.
The points may be chosen inside any supplied separating set `S`. -/
theorem select_samples {P V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {S : Set P} {d : ℕ} (g : P → Module.Dual ℝ V) (hd : Module.finrank ℝ V = d)
    (hsep : ∀ c : V, (∀ p ∈ S, g p c = 0) → c = 0) :
    ∃ t : Fin d → P, Function.Injective t ∧ (∀ i, t i ∈ S) ∧
      Function.Bijective (fun c : V => fun i => g (t i) c) := by
  classical
  have hbot : (Submodule.span ℝ (g '' S)).dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun c hc => ?_
    change c = 0
    exact hsep c fun p hp => (Submodule.mem_dualCoannihilator c).mp hc (g p)
      (Submodule.subset_span ⟨p, hp, rfl⟩)
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (g '' S))
  rw [hbot, finrank_bot, add_zero, hd] at hdim
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℝ (g '' S)
  rw [hdim] at hex
  obtain ⟨f, hf, hspan, hind⟩ := hex
  change ∀ i, ∃ p ∈ S, g p = f i at hf
  choose t ht htf using hf
  refine ⟨t, fun i j hij => hind.injective (by rw [← htf i, ← htf j, hij]), ht, ?_⟩
  let M : V →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi fun i => g (t i)
  have hinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).mpr fun c hc => hsep c ?_
    have hle : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (Module.Dual.eval ℝ V c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f i c = 0
      rw [← htf i]
      exact congrFun hc i
    rw [hspan] at hle
    exact fun p hp => LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨p, hp, rfl⟩))
  have heq : Module.finrank ℝ V = Module.finrank ℝ (Fin d → ℝ) := by
    rw [hd, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩

/-- Point evaluation as a linear measurement of all cosine and sine coefficients. -/
def measurement [Fintype ι] (x y : ι → ℝ) (p : ℝ × ℝ) :
    Module.Dual ℝ ((ι → ℝ) × (ι → ℝ)) where
  toFun c := field Finset.univ x y c.1 c.2 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  map_add' c d := by
    simp only [field, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wave
    ring
  map_smul' r c := by
    simp only [field, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wave
    ring

section Sampling

variable [Fintype ι] {k a b : ℝ} {n : ℕ} {x y A B : ι → ℝ}
  (hr : Rigidity k) (hk : 0 < k) (hf : ∀ i, x i ^ 2 + y i ^ 2 = k)
  (ha : 0 < a) (hb : 0 < b) (hn : 4 ≤ n) (he : Even n)

include hr hk hf ha hb hn he

/-- From *any* infinite subset of the superellipse one can choose twice as many distinct
points as modes so that arbitrary real sample values have unique wave coefficients. -/
theorem interpolate (hsep : ∀ i j, i ≠ j → x i * y j ≠ y i * x j)
    {S : Set (ℝ × ℝ)} (hs : S.Infinite)
    (hcurve : ∀ p ∈ S, a * p.1 ^ n + b * p.2 ^ n = 1) :
    ∃ t : Fin (2 * Fintype.card ι) → ℝ × ℝ, Function.Injective t ∧ (∀ i, t i ∈ S) ∧
      Function.Bijective (fun c : (ι → ℝ) × (ι → ℝ) => fun j =>
        field Finset.univ x y c.1 c.2 (((t j).1 : ℂ) + ((t j).2 : ℂ) * Complex.I)) := by
  apply select_samples (measurement x y)
  · rw [Module.finrank_prod, Module.finrank_pi, two_mul]
  intro c hc
  have hz : field Finset.univ x y c.1 c.2 = 0 :=
    hr hk (helm_field c.1 c.2 (fun i _ => hf i)) ha hb hn he
      (hs.mono fun p hp => ⟨hcurve p hp, hc p hp⟩)
  have hcoeff (i : ι) : c.1 i = 0 ∧ c.2 i = 0 :=
    recover (Finset.mem_univ i) (by rw [hf i]; exact hk.ne') (fun j _ => hsep i j) hz
  exact Prod.ext (funext fun i => (hcoeff i).1) (funext fun i => (hcoeff i).2)

end Sampling

end SuperellipseConsumer


namespace SuperellipseSamples

open SuperellipseConsumer

theorem selection :
    ∀ {ι : Type} [Fintype ι] (x y : ι → ℝ) (k a b : ℝ) (n : ℕ), 0 < k →
    (∀ i, x i ^ 2 + y i ^ 2 = k) → 0 < a → 0 < b → 4 ≤ n → Even n →
    (∀ i j, i ≠ j → x i * y j ≠ y i * x j) →
    ∀ S : Set (ℝ × ℝ), S.Infinite →
    (∀ p ∈ S, a * p.1 ^ n + b * p.2 ^ n = 1) →
    ∃ t : Fin (2 * Fintype.card ι) → ℝ × ℝ, Function.Injective t ∧ (∀ i, t i ∈ S) ∧
      Function.Bijective (fun c : (ι → ℝ) × (ι → ℝ) => fun j =>
        field Finset.univ x y c.1 c.2 (((t j).1 : ℂ) + ((t j).2 : ℂ) * Complex.I)) := by
  intro ι _ x y k a b n hk hf ha hb hn he hs S hS ht
  have h : Rigidity k := by
    intro hpos u hu a b ha hb m hm he hz
    exact Conjectures.PaperProblems.HelmholtzSuperellipse m a b k u hm he ha hb hpos hu.1 hu.2 hz
  exact interpolate h hk hf ha hb hn he hs hS ht

end SuperellipseSamples
end
