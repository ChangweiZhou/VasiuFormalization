import RequestProject.Vasiu.PushforwardHomSectionNaturality
import RequestProject.Reuse.AnthropicKaehlerModule

/-! K-linearity for the ORIGINAL structural actions. The scalar square is
proved from the literal over-base equation, not supplied as a new hypothesis. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) (hg : g ≫ sY = sX)

include hg in
theorem pushforward_originalStructuralScalar (U : Y.Opens) (k : K) :
    letI := sY.sectionsAlgebra U
    letI := sX.sectionsAlgebra (g ⁻¹ᵁ U)
    g.app U (algebraMap K Γ(Y,U) k) = algebraMap K Γ(X,g ⁻¹ᵁ U) k := by
  letI := sY.sectionsAlgebra U
  letI := sX.sectionsAlgebra (g ⁻¹ᵁ U)
  have hc : sY.appLE ⊤ U le_top ≫ g.app U =
      sX.appLE ⊤ (g ⁻¹ᵁ U) le_top := by
    rw [g.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, hg]
  have he : sY.constToPresheaf.app (op U) ≫ g.app U =
      sX.constToPresheaf.app (op (g ⁻¹ᵁ U)) := by
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ sY.appLE ⊤ U le_top) ≫ g.app U =
      (Scheme.ΓSpecIso (.of K)).inv ≫ sX.appLE ⊤ (g ⁻¹ᵁ U) le_top
    rw [Category.assoc,hc]
  exact ConcreteCategory.congr_hom he k

def pushforwardHomSectionMapKLinear (M : X.Modules) (N : Y.Modules)
    (φ : (Scheme.Modules.pushforward g).obj M ⟶ N) (U : Y.Opens) :
    letI := sY.sectionsAlgebra U
    letI := sX.sectionsAlgebra (g ⁻¹ᵁ U)
    letI : Module K Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (algebraMap K Γ(X,g ⁻¹ᵁ U))
    letI : Module K Γ(N,U) := Module.compHom _ (algebraMap K Γ(Y,U))
    Γ(M,g ⁻¹ᵁ U) →ₗ[K] Γ(N,U) := by
  letI := sY.sectionsAlgebra U
  letI := sX.sectionsAlgebra (g ⁻¹ᵁ U)
  letI : Module K Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (algebraMap K Γ(X,g ⁻¹ᵁ U))
  letI : Module K Γ(N,U) := Module.compHom _ (algebraMap K Γ(Y,U))
  letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
  refine { toFun := pushforwardHomSectionMap g M N φ U
           map_add' := (pushforwardHomSectionMap g M N φ U).map_add
           map_smul' := ?_ }
  intro k s
  have hm := (pushforwardHomSectionMap g M N φ U).map_smul (algebraMap K Γ(Y,U) k) s
  change pushforwardHomSectionMap g M N φ U
      ((g.app U) (algebraMap K Γ(Y,U) k) • s) =
    algebraMap K Γ(Y,U) k • pushforwardHomSectionMap g M N φ U s at hm
  rw [pushforward_originalStructuralScalar sX sY g hg U k] at hm
  exact hm

theorem pushforwardHomSectionMapKLinear_apply (M : X.Modules) (N : Y.Modules)
    (φ : (Scheme.Modules.pushforward g).obj M ⟶ N) (U : Y.Opens)
    (s : Γ(M,g ⁻¹ᵁ U)) :
    pushforwardHomSectionMapKLinear sX sY g hg M N φ U s =
      pushforwardHomSectionMap g M N φ U s := rfl

end VasiuICM
#print axioms VasiuICM.pushforward_originalStructuralScalar
#print axioms VasiuICM.pushforwardHomSectionMapKLinear_apply
