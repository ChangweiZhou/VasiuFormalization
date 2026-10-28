import RequestProject.Vasiu.AffineCoefficientScalarSemilinear
import RequestProject.Vasiu.TensorSemilinearRingEquiv

/-! Literal coefficient normalization of the actual affine-base tensor of global
sections, along the canonical ΓSpec isomorphisms. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
open ActualCech
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
variable {X : Scheme.{u}}

theorem affineTensorGlobalSections_normalization
    (p : X ⟶ Spec (.of R)) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap R D))
    letI := p.sectionsAlgebra ⊤
    letI : Algebra Γ(Spec (.of R),⊤) Γ(Spec (.of D),⊤) :=
      structureGlobalSectionsAlgebra g
    letI : Algebra Γ(Spec (.of R),⊤) Γ(X,⊤) :=
      structureGlobalSectionsAlgebra p
    ∃ E : D ⊗[R] Γ(X,⊤) ≃+*
        Γ(Spec (.of D),⊤) ⊗[Γ(Spec (.of R),⊤)] Γ(X,⊤),
      ∀ d b, E (d ⊗ₜ[R] b) = (Scheme.ΓSpecIso (.of D)).inv d ⊗ₜ b := by
  dsimp only
  let g := Spec.map (CommRingCat.ofHom (algebraMap R D))
  letI := p.sectionsAlgebra ⊤
  letI : Algebra Γ(Spec (.of R),⊤) Γ(Spec (.of D),⊤) :=
    structureGlobalSectionsAlgebra g
  letI : Algebra Γ(Spec (.of R),⊤) Γ(X,⊤) :=
    structureGlobalSectionsAlgebra p
  let eR := coefficientSpecRingEquiv R
  letI := RingHomInvPair.of_ringEquiv eR
  letI := RingHomInvPair.symm (eR : R →+* Γ(Spec (.of R),⊤))
    (eR.symm : Γ(Spec (.of R),⊤) →+* R)
  let eD := coefficientSpecSemilinearEquiv (R := R) (D := D)
  let eB := coefficientOriginalSectionsSemilinearEquiv p
  let E := tensorSemilinearRingEquiv eD eB
    (fun x y => (Scheme.ΓSpecIso (.of D)).inv.hom.map_mul x y)
    (fun _ _ => rfl)
  refine ⟨E,?_⟩
  intro d b
  exact tensorSemilinearRingEquiv_tmul eD eB _ _ d b

end VasiuICM
#print axioms VasiuICM.affineTensorGlobalSections_normalization
