import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite common principal-open certificates for actual original affine
intersections. Both localization structures use literal restriction maps.
No descended ring maps, open immersions, or family are assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- An affine intersection has a FINITE cover by opens simultaneously
principal in both original charts. The common section ring carries both
actual restriction-localization structures, kept explicitly separate. -/
theorem exists_finite_common_principal_overlap
    {X : Scheme.{u}} (U V : X.affineOpens)
    (hUV : IsAffineOpen (U.1 ⊓ V.1)) :
    ∃ (s : Finset ↥(U.1 ⊓ V.1))
      (f : s → Γ(X,U.1)) (g : s → Γ(X,V.1))
      (heq : ∀ i, X.basicOpen (f i) = X.basicOpen (g i)),
      (⨆ i, X.basicOpen (f i)) = U.1 ⊓ V.1 ∧
      (∀ i,
        letI := (X.presheaf.map (homOfLE (X.basicOpen_le (f i))).op).hom.toAlgebra
        IsLocalization.Away (f i) Γ(X,X.basicOpen (f i))) ∧
      (∀ i,
        letI := (X.presheaf.map
          (homOfLE ((heq i).le.trans (X.basicOpen_le (g i)))).op).hom.toAlgebra
        IsLocalization.Away (g i) Γ(X,X.basicOpen (f i))) := by
  classical
  have hp : ∀ x : ↥(U.1 ⊓ V.1),
      ∃ (f : Γ(X,U.1)) (g : Γ(X,V.1)),
        X.basicOpen f = X.basicOpen g ∧ x.1 ∈ X.basicOpen f :=
    fun x => exists_basicOpen_le_affine_inter U.2 V.2 x.1 x.2
  choose f g heq hmem using hp
  obtain ⟨s,hs⟩ := hUV.isCompact.elim_finite_subcover
    (fun x : ↥(U.1 ⊓ V.1) => (X.basicOpen (f x) : Set X))
    (fun x => (X.basicOpen (f x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩)
  refine ⟨s,fun i => f i.1,fun i => g i.1,fun i => heq i.1,?_,?_,?_⟩
  · apply le_antisymm
    · apply iSup_le
      intro i
      exact le_inf (X.basicOpen_le (f i.1))
        ((heq i.1).le.trans (X.basicOpen_le (g i.1)))
    · intro x hx
      obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hxi⟩
  · intro i
    exact U.2.isLocalization_of_eq_basicOpen (f i.1)
      (homOfLE (X.basicOpen_le (f i.1))) rfl
  · intro i
    exact V.2.isLocalization_of_eq_basicOpen (g i.1)
      (homOfLE ((heq i.1).le.trans (X.basicOpen_le (g i.1)))) (heq i.1)

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- The original proper separated family supplies the affine-intersection
hypothesis; this is not an assumed atlas compatibility certificate. -/
theorem exists_affineAtlas_finite_principal_overlap (U V : A.carrier.affineOpens) :
    ∃ (s : Finset ↥(U.1 ⊓ V.1))
      (f : s → Γ(A.carrier,U.1)) (g : s → Γ(A.carrier,V.1))
      (heq : ∀ i, A.carrier.basicOpen (f i) = A.carrier.basicOpen (g i)),
      (⨆ i, A.carrier.basicOpen (f i)) = U.1 ⊓ V.1 ∧
      (∀ i,
        letI := (A.carrier.presheaf.map
          (homOfLE (A.carrier.basicOpen_le (f i))).op).hom.toAlgebra
        IsLocalization.Away (f i) Γ(A.carrier,A.carrier.basicOpen (f i))) ∧
      (∀ i,
        letI := (A.carrier.presheaf.map
          (homOfLE ((heq i).le.trans (A.carrier.basicOpen_le (g i)))).op).hom.toAlgebra
        IsLocalization.Away (g i) Γ(A.carrier,A.carrier.basicOpen (f i))) :=
  exists_finite_common_principal_overlap U V (A.identityDivisor_affine_intersection U V)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.exists_finite_common_principal_overlap
#print axioms VasiuICM.AbelianSchemeCore.exists_affineAtlas_finite_principal_overlap
