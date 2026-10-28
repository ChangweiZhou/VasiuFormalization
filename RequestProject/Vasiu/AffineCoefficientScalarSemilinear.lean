import RequestProject.Vasiu.StructureSheafFlatH0AlgebraEquiv
import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.AlgebraicGeometry.Morphisms.Flat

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

def coefficientSpecRingEquiv (R : Type u) [CommRing R] : R ≃+* Γ(Spec (.of R),⊤) :=
  (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv

def coefficientSpecSemilinearEquiv :
    let g := Spec.map (CommRingCat.ofHom (algebraMap R D))
    letI : Algebra Γ(Spec (.of R),⊤) Γ(Spec (.of D),⊤) := structureGlobalSectionsAlgebra g
    let eR := coefficientSpecRingEquiv R
    letI := RingHomInvPair.of_ringEquiv eR
    letI := RingHomInvPair.symm (eR : R →+* Γ(Spec (.of R),⊤))
      (eR.symm : Γ(Spec (.of R),⊤) →+* R)
    D ≃ₛₗ[(eR : R →+* Γ(Spec (.of R),⊤))] Γ(Spec (.of D),⊤) := by
  dsimp only
  letI : RingHomInvPair (coefficientSpecRingEquiv R : R →+* Γ(Spec (.of R),⊤))
      ((coefficientSpecRingEquiv R).symm : Γ(Spec (.of R),⊤) →+* R) :=
    RingHomInvPair.of_ringEquiv (coefficientSpecRingEquiv R)
  letI : RingHomInvPair ((coefficientSpecRingEquiv R).symm : Γ(Spec (.of R),⊤) →+* R)
      (coefficientSpecRingEquiv R : R →+* Γ(Spec (.of R),⊤)) :=
    RingHomInvPair.symm _ _
  let g := Spec.map (CommRingCat.ofHom (algebraMap R D))
  letI : Algebra Γ(Spec (.of R),⊤) Γ(Spec (.of D),⊤) := structureGlobalSectionsAlgebra g
  refine
    { toFun := (Scheme.ΓSpecIso (.of D)).inv
      invFun := (Scheme.ΓSpecIso (.of D)).hom
      left_inv := Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of D))
      right_inv := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of D))
      map_add' := fun x y => map_add _ x y
      map_smul' := ?_ }
  intro r d
  simp only [Algebra.smul_def]
  change (Scheme.ΓSpecIso (.of D)).inv (algebraMap R D r * d) =
    (g.appLE ⊤ ⊤ (by simp)).hom ((Scheme.ΓSpecIso (.of R)).inv r) *
      (Scheme.ΓSpecIso (.of D)).inv d
  have hg : g.appLE ⊤ ⊤ (by simp) = g.appTop := g.appLE_eq_app
  rw [hg,map_mul]
  congr 1
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R D))) r

def coefficientOriginalSectionsSemilinearEquiv (p : X ⟶ Spec (.of R)) :
    letI := p.sectionsAlgebra ⊤
    letI : Algebra Γ(Spec (.of R),⊤) Γ(X,⊤) := structureGlobalSectionsAlgebra p
    let eR := coefficientSpecRingEquiv R
    letI := RingHomInvPair.of_ringEquiv eR
    letI := RingHomInvPair.symm (eR : R →+* Γ(Spec (.of R),⊤))
      (eR.symm : Γ(Spec (.of R),⊤) →+* R)
    Γ(X,⊤) ≃ₛₗ[(eR : R →+* Γ(Spec (.of R),⊤))] Γ(X,⊤) := by
  dsimp only
  letI : RingHomInvPair (coefficientSpecRingEquiv R : R →+* Γ(Spec (.of R),⊤))
      ((coefficientSpecRingEquiv R).symm : Γ(Spec (.of R),⊤) →+* R) :=
    RingHomInvPair.of_ringEquiv (coefficientSpecRingEquiv R)
  letI : RingHomInvPair ((coefficientSpecRingEquiv R).symm : Γ(Spec (.of R),⊤) →+* R)
      (coefficientSpecRingEquiv R : R →+* Γ(Spec (.of R),⊤)) :=
    RingHomInvPair.symm _ _
  letI := p.sectionsAlgebra ⊤
  letI : Algebra Γ(Spec (.of R),⊤) Γ(X,⊤) := structureGlobalSectionsAlgebra p
  exact
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end VasiuICM
#print axioms VasiuICM.coefficientSpecSemilinearEquiv
#print axioms VasiuICM.coefficientOriginalSectionsSemilinearEquiv
