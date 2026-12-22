import RequestProject.Vasiu.OriginalAffineTargetFactorization
import RequestProject.Vasiu.ProperFibreAffineImageNeighborhood

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Local relative rigidity for the original relative-one abelian family.
A topologically constant fibre supplies only the affine-neighborhood input.
The resulting equality is an equality of actual scheme morphisms, proved
using structural constants, so nilpotents are retained. No global rigidity
or group-homomorphism assertion is made. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_affine_local_factorization_through_identity
    {Z : Scheme.{u}} (f : A.carrier ⟶ Z) (s : S) (z : Z)
    (hf : ∀ x : A.carrier, A.hom x = s → f x = z) :
    ∃ U : S.affineOpens, s ∈ U.1 ∧
      pullback.fst A.hom U.1.ι ≫ f =
        pullback.snd A.hom U.1.ι ≫ U.1.ι ≫ A.one ≫ f := by
  obtain ⟨U,V,hs,hz,a,ha⟩ :=
    proper_exists_affine_fibre_image_factorization A.hom f s z hf
  let B := A.baseChange U.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom U.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom U.1.ι inferInstance
  have hfac : a = B.hom ≫ B.one ≫ a := B.affineTarget_factor_through_identity a
  refine ⟨U,hs,?_⟩
  calc
    pullback.fst A.hom U.1.ι ≫ f = a ≫ V.1.ι := ha.symm
    _ = B.hom ≫ B.one ≫ (a ≫ V.1.ι) := by
      simpa only [Category.assoc] using! congrArg (fun b => b ≫ V.1.ι) hfac
    _ = B.hom ≫ B.one ≫ pullback.fst A.hom U.1.ι ≫ f := by rw [ha]
    _ = pullback.snd A.hom U.1.ι ≫ U.1.ι ≫ A.one ≫ f := by
      rw [← Category.assoc B.one (pullback.fst A.hom U.1.ι) f,
        A.baseChange_one_comp_fst U.1.ι]
      simp only [Category.assoc] <;> rfl

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_affine_local_factorization_through_identity
