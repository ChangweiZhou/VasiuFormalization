import RequestProject.Vasiu.OriginalStalkScalarTower
import RequestProject.Vasiu.IdentityChartAugmentation

/-! Explicit field-base-open coefficient normalization via ΓSpecIso.
The original Γ(V) and K actions remain separate and their square is proved. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

theorem fieldBaseOpen_eq_top_of_mem (K : Type u) [Field K]
    (V : (Spec (CommRingCat.of K)).Opens) (s : Spec (CommRingCat.of K))
    (hs : s ∈ V) : V = ⊤ := by
  apply top_unique
  intro x hx
  simpa only [Subsingleton.elim x s] using! hs

def fieldBaseOpenCoefficientEquiv (K : Type u) [Field K]
    (V : (Spec (CommRingCat.of K)).Opens) (hV : V = ⊤) :
    Γ(Spec (CommRingCat.of K),V) ≃+* K := by
  subst V
  exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv

theorem fieldBaseOpenCoefficientEquiv_structure
    (K : Type u) [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    (V : (Spec (CommRingCat.of K)).Opens) (hV : V = ⊤)
    (hUV : U ≤ p ⁻¹ᵁ V) :
    (p.appLE V U hUV).hom.comp
        (fieldBaseOpenCoefficientEquiv K V hV).symm.toRingHom =
      (p.constToPresheaf.app (op U)).hom := by
  subst V
  rfl

theorem fieldBaseOpenCoefficientEquiv_scalar
    (K : Type u) [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    (V : (Spec (CommRingCat.of K)).Opens) (hV : V = ⊤)
    (hUV : U ≤ p ⁻¹ᵁ V) (b : Γ(Spec (CommRingCat.of K),V)) :
    letI := p.sectionsAlgebra U
    algebraMap K Γ(X,U) (fieldBaseOpenCoefficientEquiv K V hV b) =
      (p.appLE V U hUV).hom b := by
  letI := p.sectionsAlgebra U
  have h := RingHom.congr_fun
    (fieldBaseOpenCoefficientEquiv_structure K p U V hV hUV)
      (fieldBaseOpenCoefficientEquiv K V hV b)
  change (p.appLE V U hUV).hom
      ((fieldBaseOpenCoefficientEquiv K V hV).symm
        (fieldBaseOpenCoefficientEquiv K V hV b)) =
    algebraMap K Γ(X,U) (fieldBaseOpenCoefficientEquiv K V hV b) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

end VasiuICM
#print axioms VasiuICM.fieldBaseOpenCoefficientEquiv_structure
#print axioms VasiuICM.fieldBaseOpenCoefficientEquiv_scalar
