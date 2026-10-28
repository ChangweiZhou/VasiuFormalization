import RequestProject.Vasiu.ProperSurjectiveClosedFibreClopenEffectivity
import RequestProject.Vasiu.SchemeIdempotentsClosedThickening

/-! The actual closed-fibre clopen-effectivity predicate is equivalent to
surjectivity on literal global idempotents. Neither side is asserted here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem closedFibreClopenEffectivity_iff_idempotent_surjective
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) :
    HasClosedFibreClopenEffectivity p ↔
      Function.Surjective
        (schemeGlobalIdempotentPullback (p.fiberι (IsLocalRing.closedPoint R))) := by
  let s := IsLocalRing.closedPoint R
  let F := p.fiber s
  let j := p.fiberι s
  constructor
  · intro h e
    obtain ⟨V,hV,hres⟩ := h (F.basicOpen e.1 : Set F)
      (scheme_idempotent_basicOpen_isClopen F e.1 e.2)
    let VO : X.Opens := ⟨V,hV.2⟩
    obtain ⟨g,hg,hbasic⟩ := (scheme_isClopen_iff_exists_idempotent X VO).mp hV
    refine ⟨⟨g,hg⟩,?_⟩
    apply Subtype.ext
    change j.appTop.hom g = e.1
    apply scheme_basicOpen_injective_on_idempotents F (hg.map j.appTop.hom) e.2
    rw [← j.preimage_basicOpen_top,hbasic]
    apply SetLike.coe_injective
    exact hres
  · intro h W hW
    let WO : F.Opens := ⟨W,hW.2⟩
    obtain ⟨e,he,hbasic⟩ := (scheme_isClopen_iff_exists_idempotent F WO).mp hW
    obtain ⟨g,hg⟩ := h ⟨e,he⟩
    refine ⟨X.basicOpen g.1,scheme_idempotent_basicOpen_isClopen X g.1 g.2,?_⟩
    have heq : j.appTop.hom g.1 = e := congrArg Subtype.val hg
    have hb : j ⁻¹ᵁ X.basicOpen g.1 = WO := by
      rw [j.preimage_basicOpen_top,heq,hbasic]
    exact congrArg (fun O : F.Opens => (O : Set F)) hb

end VasiuICM
#print axioms VasiuICM.closedFibreClopenEffectivity_iff_idempotent_surjective
