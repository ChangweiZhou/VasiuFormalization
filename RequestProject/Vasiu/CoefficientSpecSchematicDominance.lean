import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Actual coefficient inclusions give schematically dominant, hence dense,
Spec maps. No flatness or surjectivity of the coefficient Spec map is claimed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem specMap_schemeTheoreticallyDominant_of_injective
    {B C : CommRingCat.{u}} (f : B ⟶ C) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map f) := by
  have happ : Function.Injective (Spec.map f).appTop := by
    intro x y hxy
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).1
    apply hf
    have hx := congrArg (fun h : Γ(Spec B,⊤) ⟶ C => h x) (Scheme.ΓSpecIso_naturality f)
    have hy := congrArg (fun h : Γ(Spec B,⊤) ⟶ C => h y) (Scheme.ΓSpecIso_naturality f)
    exact hx.symm.trans ((congrArg (fun z => (Scheme.ΓSpecIso C).hom z) hxy).trans hy)
  constructor
  apply Scheme.IdealSheafData.ext_of_isAffine
  simpa [(Spec.map f).ker_apply ⟨⊤,isAffineOpen_top _⟩,
    ← RingHom.injective_iff_ker_eq_bot] using happ

theorem coefficientSpec_schemeTheoreticallyDominant
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap E R))) := by
  apply specMap_schemeTheoreticallyDominant_of_injective
  exact Subtype.val_injective

theorem coefficientSpec_isDominant
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap E R))) := by
  letI := coefficientSpec_schemeTheoreticallyDominant E
  infer_instance

theorem coefficientSpec_denseRange
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) :
    DenseRange (Spec.map (CommRingCat.ofHom (algebraMap E R))) := by
  letI := coefficientSpec_isDominant E
  exact (Spec.map (CommRingCat.ofHom (algebraMap E R))).denseRange

end VasiuICM
#print axioms VasiuICM.specMap_schemeTheoreticallyDominant_of_injective
#print axioms VasiuICM.coefficientSpec_schemeTheoreticallyDominant
#print axioms VasiuICM.coefficientSpec_denseRange
