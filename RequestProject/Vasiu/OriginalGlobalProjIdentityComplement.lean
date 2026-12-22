import RequestProject.Vasiu.OriginalEffectiveUnitBasicOpen
import RequestProject.Vasiu.OriginalSupportedGlobalProj

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual global projective map pulls the zero-coordinate chart back
to the ENTIRE canonical identity complement, not merely the supplied cover
member disjoint from identity. No affineness or finiteness is inferred. -/
theorem identityDivisor_orderThree_globalProj_preimage_zero
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : Γ((A.one.ker ^ (3 : ℕ)).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (he : Hom.app (A.one.ker ^ (3 : ℕ)).toModulesι U.1 ξ = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ) :
    φ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
      (MvPolynomial.X (0 : Fin 3)) = A.identityComplement := by
  obtain ⟨D,C,hDU,hpre,hcover,hoff,hD,hC,h0,hφD,hφC⟩ := hφ
  let P := φ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
    (MvPolynomial.X (0 : Fin 3))
  have hD' : D.1 ⊓ P = D.1 ⊓ A.identityComplement := by
    have him := D.1.ι.image_preimage_eq_opensRange_inf P
    rw [Scheme.Opens.opensRange_ι] at him
    rw [← him]
    change D.1.ι ''ᵁ (D.1.ι ⁻¹ᵁ (φ ⁻¹ᵁ _)) = _
    rw [← Scheme.Hom.comp_preimage,hφD]
    exact A.identityDivisor_orderThree_localProj_zero_open_image
      U t hI ξ hξ he x y D.1 hDU _ hD 2 rfl
  have hC' : C ⊓ P = C := by
    have him := C.ι.image_preimage_eq_opensRange_inf P
    rw [Scheme.Opens.opensRange_ι] at him
    rw [← him]
    change C.ι ''ᵁ (C.ι ⁻¹ᵁ (φ ⁻¹ᵁ _)) = _
    rw [← Scheme.Hom.comp_preimage,hφC,
      framedThreeSectionsLocalProj_preimage_basicOpen,
      framedThreeSectionCoordinates_normalized _ _ _ _ _ 0 h0,
      Scheme.basicOpen_one,C.ι_image_top]
  have hCC : C ⊓ A.identityComplement = C :=
    inf_eq_left.mpr (fun p hp => hoff p hp)
  change P = A.identityComplement
  calc
    P = (D.1 ⊔ C) ⊓ P := by rw [hcover,top_inf_eq]
    _ = (D.1 ⊓ P) ⊔ (C ⊓ P) := by simp only [inf_sup_right]
    _ = (D.1 ⊓ A.identityComplement) ⊔ (C ⊓ A.identityComplement) := by
      rw [hD',hC',hCC]
    _ = (D.1 ⊔ C) ⊓ A.identityComplement := by simp only [inf_sup_right]
    _ = A.identityComplement := by rw [hcover,top_inf_eq]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_globalProj_preimage_zero
