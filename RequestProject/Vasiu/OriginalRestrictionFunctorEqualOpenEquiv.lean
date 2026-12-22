import RequestProject.Vasiu.OriginalAffineRestrictionFunctorData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Equal original open labels have canonically inverse SAME stage restriction
maps. This supplies actual symmetry comparisons without choosing new isomorphisms. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
  {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R}

def equalOpenEquiv (F : A.FiniteAffineRestrictionFunctorData M D)
    (i j : ι) (h : (U i).1 = (U j).1) :
    D ⊗[R0] M.model i ≃ₐ[D] D ⊗[R0] M.model j :=
  AlgEquiv.ofAlgHom (F.map ⟨(i,j),h.ge⟩) (F.map ⟨(j,i),h.le⟩)
    (by rw [F.composition j i j h.le h.ge]; exact F.identity j)
    (by rw [F.composition i j i h.ge h.le]; exact F.identity i)

@[simp] theorem equalOpenEquiv_apply (F : A.FiniteAffineRestrictionFunctorData M D)
    (i j : ι) (h : (U i).1 = (U j).1) (z : D ⊗[R0] M.model i) :
    F.equalOpenEquiv i j h z = F.map ⟨(i,j),h.ge⟩ z := rfl

theorem equalOpenEquiv_trans (F : A.FiniteAffineRestrictionFunctorData M D)
    (i j k : ι) (hij : (U i).1 = (U j).1) (hjk : (U j).1 = (U k).1) :
    (F.equalOpenEquiv i j hij).trans (F.equalOpenEquiv j k hjk) =
      F.equalOpenEquiv i k (hij.trans hjk) := by
  apply AlgEquiv.ext
  intro z
  exact DFunLike.congr_fun (F.composition i j k hij.ge hjk.ge) z

@[simp] theorem equalOpenEquiv_refl (F : A.FiniteAffineRestrictionFunctorData M D)
    (i : ι) : F.equalOpenEquiv i i rfl = (AlgEquiv.refl : _ ≃ₐ[D] _) := by
  apply AlgEquiv.ext
  intro z
  exact DFunLike.congr_fun (F.identity i) z

theorem equalOpenEquiv_cycle (F : A.FiniteAffineRestrictionFunctorData M D)
    (i j k : ι) (hij : (U i).1 = (U j).1) (hjk : (U j).1 = (U k).1)
    (hki : (U k).1 = (U i).1) :
    ((F.equalOpenEquiv i j hij).trans (F.equalOpenEquiv j k hjk)).trans
      (F.equalOpenEquiv k i hki) = (AlgEquiv.refl : _ ≃ₐ[D] _) := by
  rw [F.equalOpenEquiv_trans, F.equalOpenEquiv_trans]
  exact F.equalOpenEquiv_refl i

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.equalOpenEquiv
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.equalOpenEquiv_trans

#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.equalOpenEquiv_cycle
