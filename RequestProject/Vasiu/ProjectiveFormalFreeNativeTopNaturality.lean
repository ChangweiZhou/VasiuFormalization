import RequestProject.Vasiu.ProjectiveFormalFreeRestrictedHomology
import RequestProject.Vasiu.ProjectiveFormalFreeNativeTop

/-! Concrete representative naturality for native top homology of module
short complexes. The map on quotients is induced by the actual middle
component, not chosen by conjugating finite free endpoints. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R]
variable {S T : ShortComplex (ModuleCat.{u} R)} (φ : S ⟶ T)

def moduleCatConcreteOpcyclesMap :
    (S.X₂ ⧸ LinearMap.range S.f.hom) →ₗ[R]
      (T.X₂ ⧸ LinearMap.range T.f.hom) :=
  (LinearMap.range S.f.hom).mapQ (LinearMap.range T.f.hom) φ.τ₂.hom (by
    rintro x ⟨y,rfl⟩
    refine ⟨φ.τ₁ y,?_⟩
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp φ.comm₁₂) y)

@[simp] theorem moduleCatConcreteOpcyclesMap_mk (x : S.X₂) :
    moduleCatConcreteOpcyclesMap φ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (φ.τ₂ x) := rfl

theorem moduleCatOpcyclesIso_naturality_concrete :
    ShortComplex.opcyclesMap φ ≫ T.moduleCatOpcyclesIso.hom =
      S.moduleCatOpcyclesIso.hom ≫ ModuleCat.ofHom (moduleCatConcreteOpcyclesMap φ) := by
  apply (cancel_epi S.pOpcycles).mp
  calc
    S.pOpcycles ≫ (ShortComplex.opcyclesMap φ ≫ T.moduleCatOpcyclesIso.hom) =
        φ.τ₂ ≫ (T.pOpcycles ≫ T.moduleCatOpcyclesIso.hom) := by
      rw [← Category.assoc,ShortComplex.p_opcyclesMap,Category.assoc]
    _ = φ.τ₂ ≫ ModuleCat.ofHom (LinearMap.range T.f.hom).mkQ := by
      rw [ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom]
    _ = ModuleCat.ofHom (LinearMap.range S.f.hom).mkQ ≫
        ModuleCat.ofHom (moduleCatConcreteOpcyclesMap φ) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
    _ = S.pOpcycles ≫ (S.moduleCatOpcyclesIso.hom ≫
        ModuleCat.ofHom (moduleCatConcreteOpcyclesMap φ)) := by
      rw [← Category.assoc,ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom]

def moduleCatNativeTopQuotientIso (S : ShortComplex (ModuleCat.{u} R)) (hg : S.g = 0) :
    S.homology ≅ ModuleCat.of R (S.X₂ ⧸ LinearMap.range S.f.hom) :=
  S.asIsoHomologyι hg ≪≫ S.moduleCatOpcyclesIso

theorem moduleCatNativeTopQuotientIso_naturality
    (hS : S.g = 0) (hT : T.g = 0) :
    ShortComplex.homologyMap φ ≫ (moduleCatNativeTopQuotientIso T hT).hom =
      (moduleCatNativeTopQuotientIso S hS).hom ≫
        ModuleCat.ofHom (moduleCatConcreteOpcyclesMap φ) := by
  change ShortComplex.homologyMap φ ≫ (T.homologyι ≫ T.moduleCatOpcyclesIso.hom) =
    (S.homologyι ≫ S.moduleCatOpcyclesIso.hom) ≫ _
  rw [← Category.assoc,ShortComplex.homologyι_naturality,Category.assoc,
    moduleCatOpcyclesIso_naturality_concrete,← Category.assoc]

end VasiuICM
#print axioms VasiuICM.moduleCatConcreteOpcyclesMap
#print axioms VasiuICM.moduleCatNativeTopQuotientIso_naturality
