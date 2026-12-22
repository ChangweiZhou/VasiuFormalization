import RequestProject.Reuse.AnthropicSectionCartier
import RequestProject.Reuse.AnthropicDivisorProductGeometry
import RequestProject.Crystalline.AbelianSchemeCore

/-! # Actual identity Cartier charts over affine base neighbourhoods

The existing local Cartier equation is restricted to a principal affine
neighbourhood over a principal base neighbourhood. The section's inverse image
is exactly that base neighbourhood. No local parameter or chart is supplied.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace nonZeroDivisors

namespace VasiuICM

theorem section_saturated_affine_local_equation
    {X S : Scheme.{u}} [IsAffine S] (p : X ⟶ S) [IsSeparated p]
    [SmoothOfRelativeDimension 1 p] (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S)
    (s : S) :
    ∃ (V : S.affineOpens) (U : X.affineOpens),
      s ∈ V.1 ∧ U.1 ≤ p ⁻¹ᵁ V.1 ∧ σ ⁻¹ᵁ U.1 = V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(X, U.1), σ.ker.ideal U = Ideal.span {t} := by
  obtain ⟨U₀, u, hsu, t, ht, hI⟩ := section_local_equation p σ hσ (σ.base s)
  let U := X.affineBasicOpen u
  have hsU : s ∈ σ ⁻¹ᵁ U.1 := hsu
  obtain ⟨b, hb, hsb⟩ := (isAffineOpen_top S).exists_basicOpen_le
    ⟨s, hsU⟩ (show s ∈ (⊤ : S.Opens) from trivial)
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
      exact ⟨hb hy, show p.base (σ.base y) ∈ S.basicOpen b by rwa [hpoint]⟩
  let V := S.affineBasicOpen (U := ⟨⊤, isAffineOpen_top S⟩) b
  let W := X.affineBasicOpen (U := U) f
  let φ := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  refine ⟨V, W, hsb, ?_, hpreimage, φ t, ?_, ?_⟩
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

/-- Actual identity charts with a regular local equation, lying over their
exact affine identity preimage. This does not assert a global section theorem. -/
theorem exists_identity_cartier_affineChart (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens),
      s ∈ V.1 ∧ U.1 ≤ A.hom ⁻¹ᵁ V.1 ∧ A.one ⁻¹ᵁ U.1 = V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} :=
  section_saturated_affine_local_equation A.hom A.one
    A.toCommGroupSchemeOver.one_hom s

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.section_saturated_affine_local_equation
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_cartier_affineChart
