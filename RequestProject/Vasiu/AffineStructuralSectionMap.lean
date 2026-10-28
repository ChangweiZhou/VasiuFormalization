import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.AlgebraicGeometry.Pullbacks

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}}

def affineStructuralSectionMap (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    letI := p.sectionsAlgebra ⊤
    letI := q.sectionsAlgebra ⊤
    Γ(Y,⊤) →ₐ[D] Γ(X,⊤) := by
  letI := p.sectionsAlgebra ⊤
  letI := q.sectionsAlgebra ⊤
  refine { f.appTop.hom with commutes' := ?_ }
  intro r
  have hp : p.appLE ⊤ ⊤ (by simp) = p.appTop := p.appLE_eq_app
  have hq : q.appLE ⊤ ⊤ (by simp) = q.appTop := q.appLE_eq_app
  change f.appTop.hom (((Scheme.ΓSpecIso (.of D)).inv ≫ q.appLE ⊤ ⊤ (by simp)).hom r) =
    ((Scheme.ΓSpecIso (.of D)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom r
  have hh : ((Scheme.ΓSpecIso (.of D)).inv ≫ q.appLE ⊤ ⊤ (by simp)) ≫ f.appTop =
      (Scheme.ΓSpecIso (.of D)).inv ≫ p.appLE ⊤ ⊤ (by simp) := by
    rw [hp,hq,Category.assoc,← Scheme.Hom.comp_appTop,hf]
  exact ConcreteCategory.congr_hom hh r

theorem affineStructural_spec_map [IsAffine X] (p : X ⟶ Spec (.of D)) :
    letI := p.sectionsAlgebra ⊤
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap D Γ(X,⊤))) = p := by
  letI := p.sectionsAlgebra ⊤
  have hp : p.appLE ⊤ ⊤ (by simp) = p.appTop := p.appLE_eq_app
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of D)).inv ≫ p.appLE ⊤ ⊤ (by simp)) = p
  rw [hp,Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

end VasiuICM
#print axioms VasiuICM.affineStructuralSectionMap
#print axioms VasiuICM.affineStructural_spec_map
