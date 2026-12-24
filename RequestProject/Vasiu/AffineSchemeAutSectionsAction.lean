import RequestProject.Vasiu.AffineStructuralSectionMap
import Mathlib.Algebra.Algebra.Equiv

/-! An actual group action on an affine scheme over Spec O induces a left
ring action on its SAME global sections with the native structural scalars.
The ring action of g is pullback by the scheme action of g⁻¹. This inverse
is essential: no opposite-action convention is silently substituted. -/
noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {O : Type u} [CommRing O] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of O)) {G : Type v} [Group G]
variable (ρ : G →* Aut (Over.mk p))

def affineAutSectionsRingMap (g : G) :
    letI := p.sectionsAlgebra ⊤
    Γ(X,⊤) →ₐ[O] Γ(X,⊤) := by
  letI := p.sectionsAlgebra ⊤
  exact affineStructuralSectionMap p p (ρ g⁻¹).asIso.hom.left (Over.w (ρ g⁻¹).asIso.hom)

theorem affineAutSectionsRingMap_one :
    letI := p.sectionsAlgebra ⊤
    affineAutSectionsRingMap p ρ 1 = AlgHom.id _ _ := by
  letI := p.sectionsAlgebra ⊤
  ext a
  change ((ρ (1 : G)⁻¹).asIso.hom.left).appTop.hom a = a
  rw [inv_one,map_one]
  change (Scheme.Hom.appTop (𝟙 X)).hom a = a
  rw [Scheme.Hom.id_appTop]
  rfl

theorem affineAutSectionsRingMap_mul (g h : G) :
    letI := p.sectionsAlgebra ⊤
    affineAutSectionsRingMap p ρ (g*h) =
      (affineAutSectionsRingMap p ρ g).comp (affineAutSectionsRingMap p ρ h) := by
  letI := p.sectionsAlgebra ⊤
  ext a
  change ((ρ (g*h)⁻¹).asIso.hom.left).appTop.hom a =
    ((ρ g⁻¹).asIso.hom.left).appTop.hom (((ρ h⁻¹).asIso.hom.left).appTop.hom a)
  rw [mul_inv_rev,map_mul]
  change ((ρ g⁻¹).asIso.hom.left ≫ (ρ h⁻¹).asIso.hom.left).appTop.hom a = _
  rw [Scheme.Hom.comp_appTop]
  rfl

def affineAutSectionsAction : MulSemiringAction G Γ(X,⊤) := by
  letI := p.sectionsAlgebra ⊤
  exact {
    smul g a := affineAutSectionsRingMap p ρ g a
    smul_zero g := map_zero _
    smul_add g := map_add _
    smul_one g := map_one _
    smul_mul g := map_mul _
    one_smul a := by
      change affineAutSectionsRingMap p ρ 1 a = a
      rw [affineAutSectionsRingMap_one]
      rfl
    mul_smul g h a := by
      change affineAutSectionsRingMap p ρ (g*h) a =
        affineAutSectionsRingMap p ρ g (affineAutSectionsRingMap p ρ h a)
      rw [affineAutSectionsRingMap_mul]
      rfl
  }

def affineAutSectionsSMulCommClass :
    letI := p.sectionsAlgebra ⊤
    letI := affineAutSectionsAction p ρ
    SMulCommClass G O Γ(X,⊤) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  exact ⟨fun g r a => (affineAutSectionsRingMap p ρ g).toLinearMap.map_smul r a⟩

theorem affineAutSectionsRingMap_spec [IsAffine X] (g : G) :
    letI := p.sectionsAlgebra ⊤
    Spec.map (CommRingCat.ofHom (affineAutSectionsRingMap p ρ g).toRingHom) ≫
      X.isoSpec.inv = X.isoSpec.inv ≫ (ρ g⁻¹).asIso.hom.left := by
  letI := p.sectionsAlgebra ⊤
  change Spec.map ((ρ g⁻¹).asIso.hom.left).appTop ≫ X.isoSpec.inv = _
  exact Scheme.isoSpec_inv_naturality (X := X) (Y := X)
    (show X ⟶ X from (ρ g⁻¹).asIso.hom.left)

theorem affineAutSectionsAction_spec [IsAffine X] (g : G) :
    letI := p.sectionsAlgebra ⊤
    letI := affineAutSectionsAction p ρ
    letI := affineAutSectionsSMulCommClass p ρ
    Spec.map (CommRingCat.ofHom (MulSemiringAction.toAlgHom O Γ(X,⊤) g).toRingHom) ≫
      X.isoSpec.inv = X.isoSpec.inv ≫ (ρ g⁻¹).asIso.hom.left := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  exact affineAutSectionsRingMap_spec p ρ g

end VasiuICM
#print axioms VasiuICM.affineAutSectionsAction
#print axioms VasiuICM.affineAutSectionsSMulCommClass
#print axioms VasiuICM.affineAutSectionsAction_spec
