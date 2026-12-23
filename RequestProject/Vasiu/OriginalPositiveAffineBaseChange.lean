import RequestProject.Vasiu.OriginalNoetherianPointedAbelianSchemeModel
import RequestProject.Vasiu.OriginalPointedNoetherianModelPositiveBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-only arbitrary-base-change theorem for positive identity divisors
over an arbitrary coefficient ring. The noetherian pointed abelian model is
produced from the original family, not supplied as a premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_positive_canonicalBaseChange_isIso_affineOriginal
    (n : ℕ) {T : Scheme.{u}} (b : T ⟶ Spec (.of R)) :
    IsIso (pushforwardBaseChangeHom A.hom (pullback.snd A.hom b)
      (pullback.fst A.hom b) b pullback.condition
      (A.identityDivisorModule (n+1))) := by
  obtain ⟨B,hBR,hB,A0,hA0,e,hover,hpoint⟩ :=
    A.exists_noetherian_pointed_abelianScheme_relativeOne_model
  letI := hBR
  letI := hB
  letI := hA0
  let q := Spec.map (CommRingCat.ofHom (algebraMap B R))
  have hunit : (pullback.lift (q ≫ A0.one) (𝟙 _)
      (by simp [Category.assoc,A0.one_hom] <;> exact Category.comp_id _)) = (A0.baseChange q).one := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst,A0.baseChange_one_comp_fst]
    · simp only [pullback.lift_snd,A0.baseChange_one_comp_snd]
  have hp : A.one ≫ e.inv = (A0.baseChange q).one := by
    rw [← hpoint,Category.assoc,e.hom_inv_id,Category.comp_id]
    exact hunit
  exact A0.identityDivisor_positive_canonicalBaseChange_isIso_of_pointed_noetherian_model
    q A e.symm hover hp n b

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_canonicalBaseChange_isIso_affineOriginal
