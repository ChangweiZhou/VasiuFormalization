import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas
import RequestProject.Vasiu.TensorCoefficientPushoutSquare
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Ring-diagram interface for an arbitrary actual stage. No subalgebra,
transition injectivity, relative dimension, or produced descent is asserted.
The tensor comparison and its two legs are explicit algebraic inputs. -/
set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas

structure RingDiagram {R : Type u} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) {ι : Type v}
    (U : ι → A.carrier.affineOpens) (D : Type u) [CommRing D] [Algebra D R]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)] where
  stageRestriction : (a : {ij : ι × ι // (U ij.2).1 ≤ (U ij.1).1}) →
    B a.1.1 →ₐ[D] B a.1.2
  identity : ∀ i, stageRestriction ⟨(i,i),le_rfl⟩ = AlgHom.id D (B i)
  composition : ∀ i j k (hji : (U j).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1),
    (stageRestriction ⟨(j,k),hkj⟩).comp (stageRestriction ⟨(i,j),hji⟩) =
      stageRestriction ⟨(i,k),hkj.trans hji⟩
  stageOriginalCoefficientMap : ∀ i, CommRingCat.of (B i) ⟶ Γ(A.carrier,(U i).1)
  stageOriginalCoefficientMap_naturality : ∀ a : {ij : ι × ι // (U ij.2).1 ≤ (U ij.1).1},
    CommRingCat.ofHom (stageRestriction a).toRingHom ≫ stageOriginalCoefficientMap a.1.2 =
      stageOriginalCoefficientMap a.1.1 ≫ A.carrier.presheaf.map (homOfLE a.2).op
  stageOriginalTensorIso : ∀ i, CommRingCat.of ((B i) ⊗[D] R) ≅ Γ(A.carrier,(U i).1)
  stageOriginalTensorIso_left : ∀ i,
    tensorCoefficientLeft D R (B i) ≫ (stageOriginalTensorIso i).hom =
      stageOriginalCoefficientMap i
  stageOriginalTensorIso_right : ∀ i,
    letI := A.hom.sectionsAlgebra (U i).1
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : R →ₐ[D] (B i) ⊗[D] R).toRingHom ≫
      (stageOriginalTensorIso i).hom = CommRingCat.ofHom (algebraMap R Γ(A.carrier,(U i).1))

namespace RingDiagram
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B)

def stageSpec (_F : RingDiagram A U D B) (i : ι) : Scheme := Spec (.of (B i))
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
  unfold stageSpecRestriction
  rw [F.identity]
  exact Spec.map_id _

def stageSpecEqualOpenIso (i j : ι) (h : (U i).1 = (U j).1) :
    F.stageSpec i ≅ F.stageSpec j where
  hom := F.stageSpecRestriction j i h.le
  inv := F.stageSpecRestriction i j h.ge
  hom_inv_id := by rw [stageSpecRestriction_comp, stageSpecRestriction_id]
  inv_hom_id := by rw [stageSpecRestriction_comp, stageSpecRestriction_id]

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

def stageSpecStructure (i : ι) : F.stageSpec i ⟶ Spec (.of D) :=
  Spec.map (CommRingCat.ofHom (algebraMap D (B i)))

theorem stageSpecRestriction_structure (i j : ι) (hji : (U j).1 ≤ (U i).1) :
    F.stageSpecRestriction i j hji ≫ F.stageSpecStructure i = F.stageSpecStructure j := by
  unfold stageSpecRestriction stageSpecStructure
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (F.stageRestriction ⟨(i,j),hji⟩).comp_algebraMap

theorem stageSpecEqualOpenIso_structure (i j : ι) (h : (U i).1 = (U j).1) :
    (F.stageSpecEqualOpenIso i j h).hom ≫ F.stageSpecStructure j = F.stageSpecStructure i := by
  rw [stageSpecEqualOpenIso_hom,stageSpecRestriction_structure]

end RingDiagram
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageSpecEqualOpenIso_cycle
