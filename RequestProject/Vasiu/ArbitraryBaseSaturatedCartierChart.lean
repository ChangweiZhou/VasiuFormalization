import RequestProject.Vasiu.AbelianIdentityCartierChart

set_option backward.isDefEq.respectTransparency false

/-! Arbitrary-base strengthening of the actual saturated Cartier-chart
producer. First restrict the original regular equation to lie over an affine
base neighborhood, then perform the original principal saturation there.
Both parameter changes are literal restriction maps. No base-change theorem,
affineness of S, or affine inverse-image premise is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace nonZeroDivisors
namespace VasiuICM

theorem section_saturated_affine_local_equation_arbitraryBase
    {X S : Scheme.{u}} (p : X ⟶ S) [IsSeparated p]
    [SmoothOfRelativeDimension 1 p] (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S)
    (s : S) :
    ∃ (V : S.affineOpens) (U : X.affineOpens),
      s ∈ V.1 ∧ U.1 ≤ p ⁻¹ᵁ V.1 ∧ σ ⁻¹ᵁ U.1 = V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(X, U.1), σ.ker.ideal U = Ideal.span {t} := by
  obtain ⟨U₀, u, hsu, t, ht, hI⟩ := section_local_equation p σ hσ (σ.base s)
  let U₀' := X.affineBasicOpen u
  obtain ⟨V₀, hV₀, hsV₀, hVtop⟩ :=
    exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤) (x := s) (by trivial)
  have hpoint : ∀ y, p.base (σ.base y) = y := fun y => by
    have h := congrArg (fun k : S ⟶ S => k.base y) hσ
    simpa using! h
  have hsVpre : σ.base s ∈ p ⁻¹ᵁ V₀ := by
    change p.base (σ.base s) ∈ V₀
    rwa [hpoint]
  obtain ⟨a, ha, hsa⟩ := U₀'.2.exists_basicOpen_le ⟨σ.base s, hsVpre⟩ hsu
  let U := X.affineBasicOpen (U := U₀') a
  let ψ := (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
  have ht₁ : ψ t ∈ nonZeroDivisors Γ(X,U.1) :=
    AnthropicDivisorSum.map_mem_nonZeroDivisors_basicOpen U₀' a ht
  have hI₁ : σ.ker.ideal U = Ideal.span {ψ t} := by
    calc
      σ.ker.ideal U = (σ.ker.ideal U₀').map ψ :=
        (σ.ker.map_ideal_basicOpen U₀' a).symm
      _ = (Ideal.span {t}).map ψ := by rw [hI]
      _ = Ideal.span {ψ t} := by rw [Ideal.map_span, Set.image_singleton]
  have hsU : s ∈ σ ⁻¹ᵁ U.1 := hsa
  obtain ⟨b, hb, hsb⟩ := hV₀.exists_basicOpen_le ⟨s, hsU⟩ hsV₀
  let f : Γ(X,U.1) := (p.appLE V₀ U.1 ha).hom b
  have hW : X.basicOpen f = U.1 ⊓ p ⁻¹ᵁ S.basicOpen b :=
    Scheme.basicOpen_appLE p U.1 V₀ ha b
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
  let V := S.affineBasicOpen (U := ⟨V₀, hV₀⟩) b
  let W := X.affineBasicOpen (U := U) f
  let φ := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  refine ⟨V, W, hsb, ?_, hpreimage, φ (ψ t), ?_, ?_⟩
  · intro y hy
    change y ∈ X.basicOpen f at hy
    rw [hW] at hy
    exact hy.2
  · exact AnthropicDivisorSum.map_mem_nonZeroDivisors_basicOpen U f ht₁
  · calc
      σ.ker.ideal W = (σ.ker.ideal U).map φ :=
        (σ.ker.map_ideal_basicOpen U f).symm
      _ = (Ideal.span {ψ t}).map φ := by rw [hI₁]
      _ = Ideal.span {φ (ψ t)} := by rw [Ideal.map_span, Set.image_singleton]; all_goals rfl

end VasiuICM
#print axioms VasiuICM.section_saturated_affine_local_equation_arbitraryBase
