import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover
import RequestProject.Vasiu.IdentityPrincipalPartsOffImage

/-! Over an affine base, a supplied actual affine
identity neighborhood containing the whole identity extends to a finite
affine cover whose other charts avoid the identity. On every subopen of
those other charts, all original principal-parts sheaves have zero sections.
The input is precisely the neighborhood obtained after restricting the base
in exists_identity_principal_parts_sheaf_coefficients. No cokernel claim. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

theorem exists_identity_distinguished_finite_affine_support_cover
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤) :
    ∃ (s : Finset {x : A.carrier // x ∉ U.1})
      (W : Option s → A.carrier.affineOpens),
      W none = U ∧ (⨆ i, (W i).1) = ⊤ ∧
      (∀ i : s, ∀ x ∈ (W (some i)).1, x ∉ Set.range A.one.base) ∧
      (∀ i j, IsAffineOpen ((W i).1 ⊓ (W j).1)) ∧
      (∀ (i : s) (Z : A.carrier.Opens), Z ≤ (W (some i)).1 →
        ∀ n : ℕ, ∀ z : Γ(A.identityPrincipalPartsModule n,Z), z = 0) := by
  classical
  letI : CompactSpace A.carrier := QuasiCompact.compactSpace_of_compactSpace A.hom
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  have hoff (x : {x : A.carrier // x ∉ U.1}) :
      (x : A.carrier) ∉ Set.range A.one.base := by
    rintro ⟨y,hy⟩
    apply x.property
    have hyU : y ∈ A.one ⁻¹ᵁ U.1 := by rw [hpre]; trivial
    exact hy ▸ hyU
  have hlocal (x : {x : A.carrier // x ∉ U.1}) :
      ∃ W : A.carrier.affineOpens, (x : A.carrier) ∈ W.1 ∧
        (∀ y ∈ W.1, y ∉ Set.range A.one.base) := by
    obtain ⟨W,hx,hdisj,hideal⟩ := exists_affine_ker_eq_top_off_image A.one x (hoff x)
    exact ⟨W,hx,hdisj⟩
  choose W hx hdisj using hlocal
  have hc : IsCompact ((U.1 : Set A.carrier)ᶜ) := U.1.isOpen.isClosed_compl.isCompact
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover
    (fun x : {x : A.carrier // x ∉ U.1} => ((W x).1 : Set A.carrier))
    (fun x => (W x).1.isOpen)
    (fun x hxU => Set.mem_iUnion.mpr ⟨⟨x,hxU⟩,hx ⟨x,hxU⟩⟩)
  let V : Option s → A.carrier.affineOpens := fun i =>
    match i with
    | none => U
    | some j => W j.val
  have hcover : (⨆ i, (V i).1) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hxU : x ∈ U.1
    · exact Opens.mem_iSup.mpr ⟨none,hxU⟩
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hxU)
      obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
      exact Opens.mem_iSup.mpr ⟨some ⟨i,hi⟩,hxi⟩
  refine ⟨s,V,rfl,hcover,?_,?_,?_⟩
  · intro i x hxV
    exact hdisj i.val x hxV
  · intro i j
    exact A.identityDivisor_affine_intersection (V i) (V j)
  · intro i Z hZ n z
    exact A.identityPrincipalParts_section_eq_zero_of_disjoint_image Z
      (fun x hxZ => hdisj i.val x (hZ hxZ)) n z

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_distinguished_finite_affine_support_cover
