import RequestProject.Vasiu.SchemeIdempotentsClosedThickening

/-! Idempotent effectivity is unchanged by an actual closed thickening
of a restriction square. This is a transfer theorem, not a producer of
proper henselian effectivity. In particular it does not assume or assert
surjectivity of the entire global-section ring map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X X₀ Y Y₀ : Scheme.{u}}

/-- Transfer surjectivity on actual global idempotents through a commuting
square whose two vertical arrows are surjective closed immersions. -/
theorem scheme_idempotent_restriction_surjective_of_closed_thickening
    (j : X₀ ⟶ X) (k : Y₀ ⟶ Y) (f : Y ⟶ X) (f₀ : Y₀ ⟶ X₀)
    [IsClosedImmersion f] [Surjective f]
    [IsClosedImmersion f₀] [Surjective f₀]
    (h : f₀ ≫ j = k ≫ f)
    (hk : Function.Surjective (schemeGlobalIdempotentPullback k)) :
    Function.Surjective (schemeGlobalIdempotentPullback j) := by
  have hc : schemeGlobalIdempotentPullback f₀ ∘ schemeGlobalIdempotentPullback j =
      schemeGlobalIdempotentPullback k ∘ schemeGlobalIdempotentPullback f := by
    funext e
    apply Subtype.ext
    change f₀.appTop.hom (j.appTop.hom e.1) = k.appTop.hom (f.appTop.hom e.1)
    have hh := congrArg (fun q : Y₀ ⟶ X => q.appTop) h
    change (f₀ ≫ j).appTop = (k ≫ f).appTop at hh
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hh
    exact ConcreteCategory.congr_hom hh e.1
  intro e
  obtain ⟨z,hz⟩ := hk (schemeGlobalIdempotentPullback f₀ e)
  obtain ⟨w,hw⟩ := (schemeGlobalIdempotentPullback_bijective f).2 z
  refine ⟨w,(schemeGlobalIdempotentPullback_bijective f₀).1 ?_⟩
  have hcw := congrFun hc w
  change schemeGlobalIdempotentPullback f₀ (schemeGlobalIdempotentPullback j w) =
    schemeGlobalIdempotentPullback k (schemeGlobalIdempotentPullback f w) at hcw
  exact hcw.trans ((congrArg (schemeGlobalIdempotentPullback k) hw).trans hz)

end VasiuICM
#print axioms VasiuICM.scheme_idempotent_restriction_surjective_of_closed_thickening
