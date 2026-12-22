import RequestProject.Vasiu.IdentityIdealModuleFrames
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Exact Cartier equations under a pointed carrier isomorphism. No group
homomorphism is assumed, and the target equation is produced, not supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
namespace VasiuICM

 theorem pointedIso_ker_ideal_preimage
    {S X Y : Scheme.{u}} (e : Y ≅ X) (i : S ⟶ X) (j : S ⟶ Y)
    (hpoint : j ≫ e.hom = i) (U : X.affineOpens) :
    j.ker.ideal ⟨e.hom ⁻¹ᵁ U.1,U.2.preimage e.hom⟩ =
      Ideal.map (e.hom.app U.1).hom (i.ker.ideal U) := by
  have hker : i.ker = j.ker.map e.hom := by
    rw [← hpoint, Scheme.Hom.ker_comp]
  have hcomap : i.ker.ideal U =
      (j.ker.ideal ⟨e.hom ⁻¹ᵁ U.1,U.2.preimage e.hom⟩).comap
        (e.hom.app U.1).hom := by
    rw [hker]
    exact j.ker.ideal_map_of_isAffineHom e.hom U
  rw [hcomap]
  exact (Ideal.map_comap_of_surjective (e.hom.app U.1).hom
    (ConcreteCategory.bijective_of_isIso (e.hom.app U.1)).2 _).symm

 theorem iso_app_mem_nonZeroDivisors
    {X Y : Scheme.{u}} (e : Y ≅ X) (U : X.Opens)
    (t : Γ(X,U)) (ht : t ∈ nonZeroDivisors Γ(X,U)) :
    (e.hom.app U).hom t ∈ nonZeroDivisors Γ(Y,e.hom ⁻¹ᵁ U) := by
  let E := (asIso (e.hom.app U)).commRingCatIsoToRingEquiv
  have h := MulEquivClass.map_nonZeroDivisors E
  rw [← h]
  exact ⟨t,ht,rfl⟩

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A B : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem exists_pointedIso_matched_cartierEquation_at
    (e : B.carrier ≅ A.carrier) (hpoint : B.one ≫ e.hom = A.one)
    (y : B.carrier) :
    ∃ (U : A.carrier.affineOpens) (O : B.carrier.affineOpens)
      (hO : O.1 ≤ e.hom ⁻¹ᵁ U.1) (t : Γ(A.carrier,U.1)),
      y ∈ O.1 ∧ t ∈ nonZeroDivisors Γ(A.carrier,U.1) ∧
      A.one.ker.ideal U = Ideal.span {t} ∧
      (e.hom.appLE U.1 O.1 hO).hom t ∈ nonZeroDivisors Γ(B.carrier,O.1) ∧
      B.one.ker.ideal O = Ideal.span {(e.hom.appLE U.1 O.1 hO).hom t} := by
  obtain ⟨U,hy,t,ht,hI,ξ,hξ,hξeq⟩ :=
    A.identity_ideal_power_module_localFrame 0 (e.hom y)
  refine ⟨U,⟨e.hom ⁻¹ᵁ U.1,U.2.preimage e.hom⟩,le_rfl,t,hy,ht,hI,?_,?_⟩
  · simpa only [Scheme.Hom.appLE_eq_app] using! iso_app_mem_nonZeroDivisors e U.1 t ht
  · rw [pointedIso_ker_ideal_preimage e A.one B.one hpoint U,hI,
      Ideal.map_span,Set.image_singleton]
    simp only [Scheme.Hom.appLE_eq_app]

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.pointedIso_ker_ideal_preimage
#print axioms VasiuICM.AbelianSchemeCore.exists_pointedIso_matched_cartierEquation_at
