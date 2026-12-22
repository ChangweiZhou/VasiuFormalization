import RequestProject.Vasiu.OriginalLocalRelativeRigidity
import RequestProject.Vasiu.RelativeIdentityGoodParameterLocus
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Gluing

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine scheme equality from local rigidity on every parameter.
Pointwise fibre collapse is used only to invoke local scheme rigidity; an
actual pulled-back open cover then detects equality of morphisms. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {Y : Scheme.{u}} (A : AbelianSchemeCore Y)
  [SmoothOfRelativeDimension 1 A.hom]

theorem factor_through_identity_of_all_fibres_constant
    {Z : Scheme.{u}} (f : A.carrier ⟶ Z)
    (hf : ∀ y : Y, ∃ z : Z, ∀ x : A.carrier, A.hom x = y → f x = z) :
    f = A.hom ≫ A.one ≫ f := by
  classical
  have hlocal (y : Y) : ∃ U : Y.affineOpens, y ∈ U.1 ∧
      pullback.fst A.hom U.1.ι ≫ f =
        pullback.snd A.hom U.1.ι ≫ U.1.ι ≫ A.one ≫ f := by
    obtain ⟨z,hz⟩ := hf y
    exact A.exists_affine_local_factorization_through_identity f y z hz
  choose U hU heq using hlocal
  have hcover : (⨆ y : Y, (U y).1) = ⊤ := by
    apply le_antisymm le_top
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y,hU y⟩
  let C := Y.openCoverOfIsOpenCover (fun y : Y => (U y).1) hcover
  apply Scheme.Cover.hom_ext (C.pullback₁ A.hom)
  intro y
  change pullback.fst A.hom (U y).1.ι ≫ f =
    pullback.fst A.hom (U y).1.ι ≫ (A.hom ≫ A.one ≫ f)
  refine (heq y).trans ?_
  simpa only [Category.assoc] using!
    congrArg (fun k : pullback A.hom (U y).1.ι ⟶ Y => k ≫ A.one ≫ f)
      (pullback.condition (f := A.hom) (g := (U y).1.ι)).symm

theorem eq_base_identity_of_all_good_parameters
    {Z T : Scheme.{u}} (f : A.carrier ⟶ Z) (e : T ⟶ Z)
    (q : Z ⟶ T) (b : Y ⟶ T) (he : e ≫ q = 𝟙 T)
    (hf : f ≫ q = A.hom ≫ b) (haxis : A.one ≫ f = b ≫ e)
    (hgood : relativeIdentityGoodParameterLocus A.hom f e = Set.univ) :
    f = A.hom ≫ b ≫ e := by
  have hconst : ∀ y : Y, ∃ z : Z, ∀ x : A.carrier, A.hom x = y → f x = z := by
    intro y
    refine ⟨e (b y),?_⟩
    apply (mem_relativeIdentityGoodParameterLocus_iff A.hom f e q b he hf y).mp
    rw [hgood]
    trivial
  rw [A.factor_through_identity_of_all_fibres_constant f hconst,haxis]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.factor_through_identity_of_all_fibres_constant
#print axioms VasiuICM.AbelianSchemeCore.eq_base_identity_of_all_good_parameters
