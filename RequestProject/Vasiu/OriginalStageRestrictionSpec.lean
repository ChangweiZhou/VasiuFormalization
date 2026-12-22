import RequestProject.Vasiu.OriginalAffineStageRing
import RequestProject.Vasiu.OriginalRestrictionFunctorEqualOpenEquiv
import Mathlib.AlgebraicGeometry.Pullbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Spec of the SAME descended restriction functor and its equal-open
isomorphisms. This is the literal categorical diagram used by native gluing. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def stageSpec (_F : A.FiniteAffineRestrictionFunctorData M D) (i : ι) : Scheme := Spec (.of (M.stageRing D i))

def stageSpecRestriction (i j : ι) (hji : (U j).1 ≤ (U i).1) :
    F.stageSpec j ⟶ F.stageSpec i :=
  Spec.map (CommRingCat.ofHom (F.stageRestriction ⟨(i,j),hji⟩).toRingHom)

theorem stageSpecRestriction_comp (i j k : ι)
    (hji : (U j).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1) :
    F.stageSpecRestriction j k hkj ≫ F.stageSpecRestriction i j hji =
      F.stageSpecRestriction i k (hkj.trans hji) := by
  unfold stageSpecRestriction
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (F.composition i j k hji hkj)

@[simp] theorem stageSpecRestriction_id (i : ι) :
    F.stageSpecRestriction i i le_rfl = 𝟙 _ := by
  unfold stageSpecRestriction stageRestriction
  rw [F.identity]
  exact Spec.map_id _

def stageSpecEqualOpenIso (i j : ι) (h : (U i).1 = (U j).1) :
    F.stageSpec i ≅ F.stageSpec j :=
  (Scheme.Spec.mapIso (F.equalOpenEquiv i j h).toRingEquiv.toCommRingCatIso.op).symm

@[simp] theorem stageSpecEqualOpenIso_hom (i j : ι) (h : (U i).1 = (U j).1) :
    (F.stageSpecEqualOpenIso i j h).hom = F.stageSpecRestriction j i h.le := rfl

@[simp] theorem stageSpecEqualOpenIso_refl (i : ι) :
    (F.stageSpecEqualOpenIso i i rfl).hom = 𝟙 _ := by
  rw [stageSpecEqualOpenIso_hom,stageSpecRestriction_id]

theorem stageSpecEqualOpenIso_cycle (i j k : ι)
    (hij : (U i).1 = (U j).1) (hjk : (U j).1 = (U k).1)
    (hki : (U k).1 = (U i).1) :
    (F.stageSpecEqualOpenIso i j hij).hom ≫
      (F.stageSpecEqualOpenIso j k hjk).hom ≫
      (F.stageSpecEqualOpenIso k i hki).hom = 𝟙 _ := by
  simp only [stageSpecEqualOpenIso_hom,stageSpecRestriction_comp,stageSpecRestriction_id]

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageSpecEqualOpenIso_cycle
