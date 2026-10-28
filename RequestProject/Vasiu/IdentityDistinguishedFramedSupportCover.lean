import RequestProject.Vasiu.IdentityDistinguishedSupportCover
import RequestProject.Vasiu.IdentityPrincipalPartsOffImage

/-! Actual distinguished support cover with actual divisor frames. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

theorem exists_identity_distinguished_finite_affine_framed_support_cover
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ)
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (η : Γ(A.identityDivisorModule n,U.1))
    (hη : Scheme.Modules.IsFrameOn η U.1) :
    ∃ (s : Finset {x : A.carrier // x ∉ U.1})
      (W : Option s → A.carrier.affineOpens)
      (ξ : ∀ i, Γ(A.identityDivisorModule n,(W i).1)),
      W none = U ∧ (⨆ i, (W i).1) = ⊤ ∧
      (∀ i, Scheme.Modules.IsFrameOn (ξ i) (W i).1) ∧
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
        (∀ y ∈ W.1, y ∉ Set.range A.one.base) ∧
        ∃ ξ : Γ(A.identityDivisorModule n,W.1), Scheme.Modules.IsFrameOn ξ W.1 := by
    obtain ⟨V,hx,t,ht,hI,ζ,hζ,hinc,ξ,hξ,hpair⟩ :=
      A.identity_divisor_module_localFrames n (x : A.carrier)
    obtain ⟨W,hxW,hdisj,hideal⟩ := exists_affine_ker_eq_top_off_image A.one x (hoff x)
    refine ⟨⟨V.1 ⊓ W.1,A.identityDivisor_affine_intersection V W⟩,
      ⟨hx,hxW⟩,?_,?_,?_⟩
    · intro y hy
      exact hdisj y hy.2
    · exact (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op ξ
    · exact (hξ.map (homOfLE inf_le_left)).mono inf_le_left
  choose W hx hdisj ξ hξ using hlocal
  have hc : IsCompact ((U.1 : Set A.carrier)ᶜ) := U.1.isOpen.isClosed_compl.isCompact
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover
    (fun x : {x : A.carrier // x ∉ U.1} => ((W x).1 : Set A.carrier))
    (fun x => (W x).1.isOpen)
    (fun x hxU => Set.mem_iUnion.mpr ⟨⟨x,hxU⟩,hx ⟨x,hxU⟩⟩)
  let V : Option s → A.carrier.affineOpens := fun i =>
    match i with
    | none => U
    | some j => W j.val
  let ζ : ∀ i, Γ(A.identityDivisorModule n,(V i).1) := fun i =>
    match i with
    | none => η
    | some j => ξ j.val
  have hcover : (⨆ i, (V i).1) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hxU : x ∈ U.1
    · exact Opens.mem_iSup.mpr ⟨none,hxU⟩
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hxU)
      obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
      exact Opens.mem_iSup.mpr ⟨some ⟨i,hi⟩,hxi⟩
  refine ⟨s,V,ζ,rfl,hcover,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact hη
    | some j => exact hξ j.val
  · intro i x hxV
    exact hdisj i.val x hxV
  · intro i j
    exact A.identityDivisor_affine_intersection (V i) (V j)
  · intro i Z hZ n z
    exact A.identityPrincipalParts_section_eq_zero_of_disjoint_image Z
      (fun x hxZ => hdisj i.val x (hZ hxZ)) n z

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_distinguished_finite_affine_framed_support_cover
