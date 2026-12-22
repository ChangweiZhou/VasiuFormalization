import RequestProject.Vasiu.AbelianIdentityCartierChart
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodRelativeFrame

/-! # Actual identity Cartier charts within a differential frame

The affine identity chart can be chosen inside the inverse image of any
prescribed open neighborhood of the base point. In particular it can be
aligned with the already constructed frame of the original differential
sheaf. This refines the chart producer without changing its accepted source.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace nonZeroDivisors

namespace VasiuICM

theorem section_saturated_affine_local_equation_within
    {X S : Scheme.{u}} [IsAffine S] (p : X ⟶ S) [IsSeparated p]
    [SmoothOfRelativeDimension 1 p] (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S)
    (s : S) (O : S.Opens) (hsO : s ∈ O) :
    ∃ (V : S.affineOpens) (U : X.affineOpens),
      s ∈ V.1 ∧ V.1 ≤ O ∧ U.1 ≤ p ⁻¹ᵁ V.1 ∧ σ ⁻¹ᵁ U.1 = V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(X, U.1), σ.ker.ideal U = Ideal.span {t} := by
  obtain ⟨V₀, U, hsV, _, hpre, t, ht, hI⟩ :=
    section_saturated_affine_local_equation p σ hσ s
  obtain ⟨b, hb, hsb⟩ := (isAffineOpen_top S).exists_basicOpen_le
    ⟨s, show s ∈ V₀.1 ⊓ O from ⟨hsV, hsO⟩⟩
    (show s ∈ (⊤ : S.Opens) from trivial)
  let f : Γ(X, U.1) := (p.appLE ⊤ U.1 le_top).hom b
  have hW : X.basicOpen f = U.1 ⊓ p ⁻¹ᵁ S.basicOpen b :=
    Scheme.basicOpen_appLE p U.1 ⊤ le_top b
  have hpoint : ∀ y, p.base (σ.base y) = y := fun y => by
    have h := congrArg (fun k : S ⟶ S => k.base y) hσ
    simpa using! h
  have hpreimage : σ ⁻¹ᵁ X.basicOpen f = S.basicOpen b := by
    apply le_antisymm
    · intro y hy
      change σ.base y ∈ X.basicOpen f at hy
      rw [hW] at hy
      have h := hy.2
      change p.base (σ.base y) ∈ S.basicOpen b at h
      rwa [hpoint] at h
    · intro y hy
      change σ.base y ∈ X.basicOpen f
      rw [hW]
      have hyV : y ∈ σ ⁻¹ᵁ U.1 := by rw [hpre]; exact (hb hy).1
      exact ⟨hyV, show p.base (σ.base y) ∈ S.basicOpen b by rwa [hpoint]⟩
  let V := S.affineBasicOpen (U := ⟨⊤, isAffineOpen_top S⟩) b
  let W := X.affineBasicOpen (U := U) f
  let φ := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  refine ⟨V, W, hsb, (fun y hy => (hb hy).2), ?_, hpreimage, φ t, ?_, ?_⟩
  · intro y hy
    change y ∈ X.basicOpen f at hy
    rw [hW] at hy
    exact hy.2
  · exact AnthropicDivisorSum.map_mem_nonZeroDivisors_basicOpen U f ht
  · calc
      σ.ker.ideal W = (σ.ker.ideal U).map φ :=
        (σ.ker.map_ideal_basicOpen U f).symm
      _ = (Ideal.span {t}).map φ := by rw [hI]
      _ = Ideal.span {φ t} := by rw [Ideal.map_span, Set.image_singleton]

namespace AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- A produced regular identity equation and an original differential frame
hold on the very same affine chart over the original coefficient base. -/
theorem exists_identity_framed_cartier_affineChart (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens),
      s ∈ V.1 ∧ U.1 ≤ A.hom ⁻¹ᵁ V.1 ∧ A.one ⁻¹ᵁ U.1 = V.1 ∧
      (∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t}) ∧
      ∃ η : Γ(A.hom.kaehler, U.1), Scheme.Modules.IsFrameOn η U.1 := by
  obtain ⟨O, _, hsO, η, hη⟩ := A.exists_differentialFrame_over_affineBaseOpen s
  obtain ⟨V, U, hsV, hVO, hUV, hpre, t, ht, hI⟩ :=
    section_saturated_affine_local_equation_within A.hom A.one
      A.toCommGroupSchemeOver.one_hom s O hsO
  have hUO : U.1 ≤ A.hom ⁻¹ᵁ O := hUV.trans (fun x hx => hVO hx)
  refine ⟨V, U, hsV, hUV, hpre, ⟨t, ht, hI⟩,
    A.hom.kaehler.presheaf.map (homOfLE hUO).op η, ?_⟩
  exact (hη.map (homOfLE hUO)).mono hUO

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.section_saturated_affine_local_equation_within
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_framed_cartier_affineChart
