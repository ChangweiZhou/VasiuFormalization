import RequestProject.Vasiu.AugmentedCechNoetherianDevissage
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R P Q : Type u} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- Coefficient embeddings detect injectivity when the source is flat. -/
theorem rTensor_injective_of_coefficient_embedding [Module.Flat R P]
    (α : P →ₗ[R] Q) {N N' : Type u}
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (hf : Function.Injective f)
    (h : Function.Injective (α.rTensor N')) :
    Function.Injective (α.rTensor N) := by
  intro x y hxy
  apply (Module.Flat.lTensor_preserves_injective_linearMap f hf :
    Function.Injective (f.lTensor P))
  apply h
  rw [coefficientDifferential_naturality,coefficientDifferential_naturality,hxy]

/-- The finite-module extension step uses actual flat tensor rows. -/
theorem rTensor_injective_of_shortExact [Module.Flat R P] [Module.Flat R Q]
    (α : P →ₗ[R] Q) {N1 N2 N3 : Type u}
    [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    [AddCommGroup N3] [Module R N3]
    (f : N1 →ₗ[R] N2) (g : N2 →ₗ[R] N3)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (h1 : Function.Injective (α.rTensor N1))
    (h3 : Function.Injective (α.rTensor N3)) :
    Function.Injective (α.rTensor N2) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hgx : g.lTensor P x = 0 := by
    apply h3
    rw [coefficientDifferential_naturality,hx,map_zero,map_zero]
  obtain ⟨y,hy⟩ := (Module.Flat.lTensor_exact P hfg x).mp hgx
  have hay : α.rTensor N1 y = 0 := by
    apply (Module.Flat.lTensor_preserves_injective_linearMap f hf :
      Function.Injective (f.lTensor Q))
    rw [← coefficientDifferential_naturality,hy,hx,map_zero]
  have hy0 : y = 0 := h1 (hay.trans (map_zero _).symm)
  simpa only [hy0,map_zero] using! hy.symm

/-- No finite-generation assumptions on P or Q. -/
theorem rTensor_injective_finite_of_prime_quotients
    [IsNoetherianRing R] [Module.Flat R P] [Module.Flat R Q]
    (α : P →ₗ[R] Q)
    (hprime : ∀ p : PrimeSpectrum R, Function.Injective (α.rTensor (R ⧸ p.1)))
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Function.Injective (α.rTensor N) := by
  apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
    (inferInstance : Module.Finite R N)
    (motive := fun N _ _ _ => Function.Injective (α.rTensor N))
  · intro N _ _ _ _
    exact Function.injective_of_subsingleton _
  · intro N _ _ _ p e
    exact rTensor_injective_of_coefficient_embedding α e.toLinearMap e.injective (hprime p)
  · intro N1 _ _ _ N2 _ _ _ N3 _ _ _ f g hf hg hfg h1 h3
    exact rTensor_injective_of_shortExact α f g hf hfg h1 h3

/-- Fields are tested with their actual R-algebra structures. The proof only
uses Frac(R/p), i.e. residue fields, and does not impose field flatness over R. -/
theorem rTensor_injective_prime_of_fields [Module.Flat R P]
    (α : P →ₗ[R] Q)
    (hfield : ∀ (K : Type u) [Field K] [Algebra R K],
      Function.Injective (α.rTensor K))
    (p : PrimeSpectrum R) : Function.Injective (α.rTensor (R ⧸ p.1)) := by
  let K := FractionRing (R ⧸ p.1)
  letI : Algebra R K := inferInstance
  letI : IsScalarTower R (R ⧸ p.1) K := inferInstance
  let f : (R ⧸ p.1) →ₗ[R] K :=
    (IsScalarTower.toAlgHom R (R ⧸ p.1) K).toLinearMap
  exact rTensor_injective_of_coefficient_embedding α f
    (IsFractionRing.injective (R ⧸ p.1) K) (hfield K)

/-- An ideal-tensor proof of flat cokernel. Unlike a fibrewise-complex
shortcut, this assumes a flat target and literal injective quotient maps. -/
theorem flat_cokernel_of_rTensor_quotient_injective [Module.Flat R Q]
    (α : P →ₗ[R] Q)
    (hquot : ∀ I : Ideal R, Function.Injective (α.rTensor (R ⧸ I))) :
    Module.Flat R (Q ⧸ LinearMap.range α) := by
  let C := Q ⧸ LinearMap.range α
  let π : Q →ₗ[R] C := (LinearMap.range α).mkQ
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  have hαπ : Function.Exact α π := LinearMap.exact_map_mkQ_range α
  apply Module.Flat.iff_lTensor_injective'.mpr
  intro I
  let i : I →ₗ[R] R := I.subtype
  let q : R →ₗ[R] R ⧸ I := I.mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hiq : Function.Exact i q := LinearMap.exact_subtype_mkQ I
  have hqi : q.comp i = 0 := hiq.linearMap_comp_eq_zero
  have hrowR : Function.Exact (α.rTensor R) (π.rTensor R) :=
    _root_.rTensor_exact R hαπ hπ
  have hrowI : Function.Exact (α.rTensor I) (π.rTensor I) :=
    _root_.rTensor_exact I hαπ hπ
  have hcoef : Function.Exact (i.lTensor P) (q.lTensor P) :=
    _root_.lTensor_exact P hiq hq
  have hiQ : Function.Injective (i.lTensor Q) :=
    Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,hz⟩ := LinearMap.rTensor_surjective I hπ x
  have hz0 : π.rTensor R (i.lTensor Q z) = 0 := by
    rw [coefficientDifferential_naturality,hz]
    exact hx
  obtain ⟨y,hy⟩ := (hrowR (i.lTensor Q z)).mp hz0
  have hy0 : q.lTensor P y = 0 := by
    apply hquot I
    rw [coefficientDifferential_naturality,hy,← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp]
    simp only [hqi,LinearMap.lTensor_zero,LinearMap.zero_apply,map_zero]
  obtain ⟨w,hw⟩ := (hcoef y).mp hy0
  have hwz : α.rTensor I w = z := by
    apply hiQ
    rw [← coefficientDifferential_naturality,hw,hy]
  exact hz.symm.trans ((hrowI z).mpr ⟨w,hwz⟩)

/-- The intended geometric criterion: actual flat source and target, no
finite target and no assumed flat cokernel. -/
theorem flat_cokernel_of_field_injective
    [IsNoetherianRing R] [Module.Flat R P] [Module.Flat R Q]
    (α : P →ₗ[R] Q)
    (hfield : ∀ (K : Type u) [Field K] [Algebra R K],
      Function.Injective (α.rTensor K)) :
    Module.Flat R (Q ⧸ LinearMap.range α) := by
  apply flat_cokernel_of_rTensor_quotient_injective α
  intro I
  exact rTensor_injective_finite_of_prime_quotients α
    (rTensor_injective_prime_of_fields α hfield) (R ⧸ I)

/-- Arbitrary coefficient modules, not only finite modules. -/
theorem rTensor_injective_universal_of_field_injective
    [IsNoetherianRing R] [Module.Flat R P] [Module.Flat R Q]
    (α : P →ₗ[R] Q)
    (hfield : ∀ (K : Type u) [Field K] [Algebra R K],
      Function.Injective (α.rTensor K))
    (N : Type u) [AddCommGroup N] [Module R N] :
    Function.Injective (α.rTensor N) := by
  letI := flat_cokernel_of_field_injective α hfield
  have hR : Function.Injective (α.rTensor R) :=
    rTensor_injective_finite_of_prime_quotients α
      (rTensor_injective_prime_of_fields α hfield) R
  have hα : Function.Injective α := by
    intro x y hxy
    have h : α.rTensor R (x ⊗ₜ[R] (1:R)) = α.rTensor R (y ⊗ₜ[R] (1:R)) := by
      simp only [LinearMap.rTensor_tmul,hxy]
    have hh := congrArg (TensorProduct.rid R P) (hR h)
    simpa using! hh
  have hinj : Function.Injective (α.lTensor N) :=
    LinearMap.lTensor_injective_of_exact_of_flat
      (LinearMap.range α).mkQ (Submodule.mkQ_surjective _) α hα
      (LinearMap.exact_map_mkQ_range α) N
  have hswap (x : P ⊗[R] N) :
      α.lTensor N ((TensorProduct.comm R P N) x) =
        (TensorProduct.comm R Q N) (α.rTensor N x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p n => simp
    | add x y hx hy => simp [hx,hy]
  intro x y hxy
  apply (TensorProduct.comm R P N).injective
  apply hinj
  rw [hswap,hswap,hxy]

end VasiuICM

#print axioms VasiuICM.flat_cokernel_of_field_injective
#print axioms VasiuICM.rTensor_injective_universal_of_field_injective
