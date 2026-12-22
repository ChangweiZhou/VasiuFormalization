import RequestProject.Vasiu.SchemeSeparatedEquality

/-! # Affine and local criteria for scheme-theoretic dominance

These criteria pass from injective ring maps to zero kernels of scheme
morphisms. The open-cover criterion uses actual local factorizations, and
does not assume reducedness or quasi-compactness of the tested morphism.
-/

noncomputable section
namespace VasiuICM
open AlgebraicGeometry CategoryTheory Limits
universe u

/-- Injection on global sections suffices when the target is affine. -/
theorem schemeTheoreticallyDominant_of_appTop_injective
    {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y)
    (hf : Function.Injective f.appTop) : IsSchemeTheoreticallyDominant f := by
  refine ⟨Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  apply le_bot_iff.mp
  exact (f.ideal_ker_le ⟨⊤, isAffineOpen_top Y⟩).trans_eq
    ((RingHom.injective_iff_ker_eq_bot _).mp hf)

/-- An injective ring map induces a scheme-theoretically dominant map on spectra. -/
theorem schemeTheoreticallyDominant_Spec_map
    {R S : CommRingCat.{u}} (f : R ⟶ S) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map f) := by
  apply schemeTheoreticallyDominant_of_appTop_injective
  have hcomp : Function.Injective ((Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom) := by
    rw [Scheme.ΓSpecIso_naturality]
    exact hf.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
  intro x y h
  apply hcomp
  exact congrArg (Scheme.ΓSpecIso S).hom h

/-- Injectivity of the section maps on an affine open cover suffices. -/
theorem schemeTheoreticallyDominant_of_affineOpenCover_app_injective
    {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*}
    (U : ι → Y.affineOpens) (hU : (⨆ i, (U i).1) = ⊤)
    (hf : ∀ i, Function.Injective (f.app (U i))) :
    IsSchemeTheoreticallyDominant f := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top U hU fun i => ?_⟩
  simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  apply le_bot_iff.mp
  exact (f.ideal_ker_le (U i)).trans_eq ((RingHom.injective_iff_ker_eq_bot _).mp (hf i))

/-- A morphism is scheme-theoretically dominant if every target chart has a
scheme-theoretically dominant test morphism that factors through it. -/
theorem schemeTheoreticallyDominant_of_openCover_factors
    {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : Y.OpenCover)
    (h : ∀ j, ∃ (V : Scheme.{u}) (i : V ⟶ 𝒰.X j) (e : V ⟶ X),
      IsSchemeTheoreticallyDominant i ∧ i ≫ 𝒰.f j = e ≫ f) :
    IsSchemeTheoreticallyDominant f := by
  refine ⟨le_bot_iff.mp ?_⟩
  have hcover : (⨅ j, (𝒰.f j).ker) = ⊥ := by
    simpa using! Scheme.Hom.iInf_ker_openCover_map_comp (𝟙 Y) 𝒰
  rw [← hcover]
  refine le_iInf fun j => ?_
  obtain ⟨V, i, e, hi, he⟩ := h j
  letI := hi
  calc
    f.ker ≤ (e ≫ f).ker := Scheme.Hom.le_ker_comp e f
    _ = (i ≫ 𝒰.f j).ker := congrArg Scheme.Hom.ker he.symm
    _ = (𝒰.f j).ker := by
      rw [Scheme.Hom.ker_comp, i.ker_eq_bot, Scheme.IdealSheafData.map_bot]

end VasiuICM
