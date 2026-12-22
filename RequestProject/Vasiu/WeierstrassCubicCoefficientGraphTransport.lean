import RequestProject.Vasiu.WeierstrassCubicCoefficientTestPullback
import RequestProject.Crystalline.DrinfeldCarrierGraphTransport
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! # Exact graph ideals under the actual coefficient test isomorphism

Every graph on the coefficient-changed equation maps to the graph of its
actual postcomposition. The resulting cartesian graph square transports the
kernel ideal and its finite products over arbitrary, possibly nonreduced,
test schemes.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)
variable {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of B))

theorem graphOver_comp_projectiveCoefficientTestIso
    (a : X ⟶ projectiveScheme (W.map f)) (ha : a ≫ structureMorphism (W.map f) = t) :
    graphOver (structureMorphism (W.map f)) a ha ≫
      (projectiveCoefficientTestIso W f t).hom =
    graphOver (structureMorphism W) (a ≫ projectiveCoefficientMap W f)
      (by rw [Category.assoc, projectiveCoefficientMap_over, ← Category.assoc, ha]) := by
  apply pullback.hom_ext <;> simp

theorem graphKer_comap_projectiveCoefficientTestIso
    (a : X ⟶ projectiveScheme (W.map f)) (ha : a ≫ structureMorphism (W.map f) = t) :
    (graphOver (structureMorphism W) (a ≫ projectiveCoefficientMap W f)
      (by rw [Category.assoc, projectiveCoefficientMap_over, ← Category.assoc, ha])).ker.comap
        (projectiveCoefficientTestIso W f t).hom =
    (graphOver (structureMorphism (W.map f)) a ha).ker := by
  letI : IsSeparated (structureMorphism W) := by
    dsimp only [structureMorphism]
    infer_instance
  apply DrinfeldCarrierTransport.ker_comap_of_isPullback (a := 𝟙 X)
  exact IsPullback.of_vert_isIso
    ⟨by simpa using! graphOver_comp_projectiveCoefficientTestIso W f t a ha⟩

theorem prodKerGraph_comap_projectiveCoefficientTestIso {n : ℕ}
    (a : Fin n → (X ⟶ projectiveScheme (W.map f)))
    (ha : ∀ i, a i ≫ structureMorphism (W.map f) = t) :
    (prodKerGraph (structureMorphism W) (fun i => a i ≫ projectiveCoefficientMap W f)
      (fun i => by
        rw [Category.assoc, projectiveCoefficientMap_over, ← Category.assoc, ha])).comap
        (projectiveCoefficientTestIso W f t).hom =
    prodKerGraph (structureMorphism (W.map f)) a ha := by
  simp only [prodKerGraph_eq_prod, DrinfeldCarrierTransport.comap_finsetProd]
  apply Finset.prod_congr rfl
  intro i hi
  exact graphKer_comap_projectiveCoefficientTestIso W f t (a i) (ha i)

end VasiuICM.WeierstrassCubic
