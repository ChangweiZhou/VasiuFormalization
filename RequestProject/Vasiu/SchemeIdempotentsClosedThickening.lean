import RequestProject.Vasiu.SchemeClopenIdempotentUnique
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Idempotents of the LITERAL global section rings lift uniquely across
an actual surjective closed immersion. No surjectivity of the full global
section map is asserted; the proof transports actual clopen subsets. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def schemeGlobalIdempotentPullback :
    {e : Γ(Y,⊤) // IsIdempotentElem e} → {e : Γ(X,⊤) // IsIdempotentElem e} :=
  fun e => ⟨f.appTop.hom e.1,e.2.map f.appTop.hom⟩

theorem schemeGlobalIdempotentPullback_bijective [IsClosedImmersion f] [Surjective f] :
    Function.Bijective (schemeGlobalIdempotentPullback f) := by
  constructor
  · intro e g h
    apply Subtype.ext
    apply scheme_basicOpen_injective_on_idempotents Y e.2 g.2
    have hv : f.appTop.hom e.1 = f.appTop.hom g.1 := congrArg Subtype.val h
    have hp : f ⁻¹ᵁ Y.basicOpen e.1 = f ⁻¹ᵁ Y.basicOpen g.1 := by
      rw [f.preimage_basicOpen_top,f.preimage_basicOpen_top,hv]
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    exact Iff.of_eq (congrArg (fun V : X.Opens => x ∈ V) hp)
  · intro e
    have hecl := scheme_idempotent_basicOpen_isClopen X e.1 e.2
    have hfopen : IsOpenMap f :=
      (f.isClosedEmbedding.isEmbedding.isOpenEmbedding_of_surjective f.surjective).isOpenMap
    have hU : IsClopen (f '' (X.basicOpen e.1 : Set X)) :=
      ⟨f.isClosedEmbedding.isClosedMap _ hecl.1,hfopen _ hecl.2⟩
    let U : Y.Opens := ⟨f '' (X.basicOpen e.1 : Set X),hU.2⟩
    obtain ⟨g,hg,hbasic⟩ := (scheme_isClopen_iff_exists_idempotent Y U).mp hU
    refine ⟨⟨g,hg⟩,?_⟩
    apply Subtype.ext
    change f.appTop.hom g = e.1
    apply scheme_basicOpen_injective_on_idempotents X (hg.map f.appTop.hom) e.2
    rw [← f.preimage_basicOpen_top,hbasic]
    apply SetLike.coe_injective
    exact Set.preimage_image_eq _ f.isClosedEmbedding.isEmbedding.injective

theorem scheme_idempotent_unique_lift_closed_thickening [IsClosedImmersion f] [Surjective f]
    (e : Γ(X,⊤)) (he : IsIdempotentElem e) :
    ∃! g : Γ(Y,⊤), IsIdempotentElem g ∧ f.appTop.hom g = e := by
  obtain ⟨g,hg⟩ := (schemeGlobalIdempotentPullback_bijective f).2 ⟨e,he⟩
  refine ⟨g.1,⟨g.2,congrArg Subtype.val hg⟩,?_⟩
  intro g' hg'
  have hh : schemeGlobalIdempotentPullback f ⟨g',hg'.1⟩ =
      schemeGlobalIdempotentPullback f g := by
    apply Subtype.ext
    exact hg'.2.trans (congrArg Subtype.val hg).symm
  exact congrArg Subtype.val ((schemeGlobalIdempotentPullback_bijective f).1 hh)

end VasiuICM
#print axioms VasiuICM.schemeGlobalIdempotentPullback_bijective
#print axioms VasiuICM.scheme_idempotent_unique_lift_closed_thickening
