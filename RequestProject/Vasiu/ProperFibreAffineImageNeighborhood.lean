import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict

/-! The geometric leg of local relative rigidity: a proper family whose one
fibre maps into an affine target open maps wholly into that open after an
actual affine neighborhood restriction on the base. No map factorization
through the base, or group-law conclusion, is assumed or asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem proper_exists_affine_neighborhood_preimage_le
    {X Y Z : Scheme.{u}} (p : X ⟶ Y) [IsProper p] (f : X ⟶ Z)
    (y : Y) (V : Z.Opens)
    (hV : ∀ x : X, p x = y → f x ∈ V) :
    ∃ U : Y.affineOpens, y ∈ U.1 ∧ p ⁻¹ᵁ U.1 ≤ f ⁻¹ᵁ V := by
  let C : Set X := (f ⁻¹ᵁ V : X.Opens)ᶜ
  have hC : IsClosed C := (f ⁻¹ᵁ V).2.isClosed_compl
  let O : Y.Opens := ⟨(p '' C)ᶜ,(p.isClosedMap C hC).isOpen_compl⟩
  have hy : y ∈ O := by
    rintro ⟨x,hx,hxy⟩
    exact hx (hV x hxy)
  obtain ⟨U,hU,hyU,hUO⟩ := exists_isAffineOpen_mem_and_subset hy
  refine ⟨⟨U,hU⟩,hyU,?_⟩
  intro x hx
  by_contra hfx
  exact hUO hx ⟨x,hfx,rfl⟩

theorem proper_exists_affine_fibre_image_factorization
    {X Y Z : Scheme.{u}} (p : X ⟶ Y) [IsProper p] (f : X ⟶ Z)
    (y : Y) (z : Z) (hf : ∀ x : X, p x = y → f x = z) :
    ∃ (U : Y.affineOpens) (V : Z.affineOpens), y ∈ U.1 ∧ z ∈ V.1 ∧
      ∃ a : pullback p U.1.ι ⟶ V.1.toScheme,
        a ≫ V.1.ι = pullback.fst p U.1.ι ≫ f := by
  obtain ⟨V,hV,hz,hVtop⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨U,hy,hUV⟩ := proper_exists_affine_neighborhood_preimage_le p f y V
    (fun x hx => (hf x hx) ▸ hz)
  have hr : Set.range (pullback.fst p U.1.ι ≫ f) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    apply hUV
    have hc := congrArg (fun h : pullback p U.1.ι ⟶ Y => h x)
      (pullback.condition (f := p) (g := U.1.ι))
    change p (pullback.fst p U.1.ι x) = U.1.ι (pullback.snd p U.1.ι x) at hc
    change p (pullback.fst p U.1.ι x) ∈ U.1
    rw [hc]
    exact (pullback.snd p U.1.ι x).property
  exact ⟨U,⟨V,hV⟩,hy,hz,IsOpenImmersion.lift V.ι
    (pullback.fst p U.1.ι ≫ f) hr,IsOpenImmersion.lift_fac _ _ _⟩

end VasiuICM
#print axioms VasiuICM.proper_exists_affine_neighborhood_preimage_le
#print axioms VasiuICM.proper_exists_affine_fibre_image_factorization
