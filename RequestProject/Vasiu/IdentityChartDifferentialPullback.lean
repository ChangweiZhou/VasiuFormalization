import RequestProject.Vasiu.IdentityChartKaehlerPresentation
import RequestProject.Vasiu.FramedPullbackSections

/-! # The affine differential tensor in the original pullback sheaf

Changing from relative ring differentials to the original differential
sheaf, then applying the framed pullback-sections equivalence, gives a
comparison with the actual pullback sheaf. Its formula uses the original
coefficient ring's derivation and the actual pullback-adjunction unit.
-/

set_option autoImplicit false
noncomputable section
universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace VasiuICM.IdentityChart

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of R)) (e : Spec (CommRingCat.of R) ⟶ X)
  (U : X.affineOpens) (V : (Spec (CommRingCat.of R)).affineOpens)
  (hUV : U.1 ≤ p ⁻¹ᵁ V.1) (hpre : e ⁻¹ᵁ U.1 = V.1)

/-- The actual affine differential tensor presents the original pullback
differential sheaf wherever the original differential sheaf has a frame. -/
def differentialPullbackSectionsEquiv
    (η : Γ(p.kaehler, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
    letI := p.sectionsAlgebra U.1
    letI := coefficientAlgebra p U V hUV
    letI := (augmentationRingHom e U V hpre).toAlgebra
    Γ(Spec (CommRingCat.of R), V.1) ⊗[Γ(X, U.1)]
        Ω[Γ(X, U.1)⁄Γ(Spec (CommRingCat.of R), V.1)] ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
      Γ((Scheme.Modules.pullback e).obj p.kaehler, V.1) := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  letI := p.sectionsAlgebra U.1
  letI := coefficientAlgebra p U V hUV
  letI := (augmentationRingHom e U V hpre).toAlgebra
  exact (LinearEquiv.baseChange Γ(X, U.1) Γ(Spec (CommRingCat.of R), V.1)
    Ω[Γ(X, U.1)⁄Γ(Spec (CommRingCat.of R), V.1)] Γ(p.kaehler, U.1)
    (differentialSectionsEquiv p U V hUV)).trans
      (FramedPullbackSections.equiv e p.kaehler U.1 V.1 hpre η hη)

/-- The composite keeps the literal differential and pullback-unit formula. -/
theorem differentialPullbackSectionsEquiv_tmul_D
    (η : Γ(p.kaehler, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (b : Γ(Spec (CommRingCat.of R), V.1)) (c : Γ(X, U.1)) :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
    letI := p.sectionsAlgebra U.1
    letI := coefficientAlgebra p U V hUV
    letI := (augmentationRingHom e U V hpre).toAlgebra
    differentialPullbackSectionsEquiv p e U V hUV hpre η hη
        (b ⊗ₜ[Γ(X, U.1)]
          KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1) Γ(X, U.1) c) =
      b • ((Scheme.Modules.pullback e).obj p.kaehler).presheaf.map
        (eqToHom hpre.symm).op
        (Scheme.Modules.pullbackLocalSection e
          (p.kaehlerToSections U.1 (KaehlerDifferential.D R Γ(X, U.1) c))) := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  letI := p.sectionsAlgebra U.1
  letI := coefficientAlgebra p U V hUV
  letI := (augmentationRingHom e U V hpre).toAlgebra
  change FramedPullbackSections.equiv e p.kaehler U.1 V.1 hpre η hη
      (b ⊗ₜ[Γ(X, U.1)] differentialSectionsEquiv p U V hUV
        (KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1) Γ(X, U.1) c)) = _
  rw [differentialSectionsEquiv_D, FramedPullbackSections.equiv_tmul]

end VasiuICM.IdentityChart

#print axioms VasiuICM.IdentityChart.differentialPullbackSectionsEquiv
#print axioms VasiuICM.IdentityChart.differentialPullbackSectionsEquiv_tmul_D
