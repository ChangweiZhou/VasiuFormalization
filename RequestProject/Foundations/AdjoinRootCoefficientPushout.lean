import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Coefficient base change for an adjoined root

The canonical coefficient square for `AdjoinRoot` is a pushout when the target
polynomial is the coefficient image of the source polynomial. The proof uses
the explicit universal property and requires no monicity, domain, or smoothness
assumption. An explicit target polynomial and equality avoid transporting the
underlying quotient ring when this lemma is applied to a concrete presentation.
-/

noncomputable section

namespace VasiuICM.AlgebraicBaseChange

open CategoryTheory Limits Polynomial

universe u

/-- The canonical `AdjoinRoot` coefficient square is a pushout of commutative
rings, proved directly from the universal property of adjoining a root. -/
theorem adjoinRoot_coefficient_isPushout
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (p : A[X]) (q : B[X]) (hq : q = p.map f) :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (AdjoinRoot.of p))
      (CommRingCat.ofHom (AdjoinRoot.of q))
      (CommRingCat.ofHom (AdjoinRoot.map f p q (by rw [hq]))) := by
  let g : AdjoinRoot p →+* AdjoinRoot q :=
    AdjoinRoot.map f p q (by rw [hq])
  have hg_base (a : A) : g (AdjoinRoot.of p a) = AdjoinRoot.of q (f a) :=
    AdjoinRoot.map_of _ _ _ _ _
  have hg_root : g (AdjoinRoot.root p) = AdjoinRoot.root q :=
    AdjoinRoot.map_root _ _ _ _
  let w : CommRingCat.ofHom f ≫ CommRingCat.ofHom (AdjoinRoot.of q) =
      CommRingCat.ofHom (AdjoinRoot.of p) ≫ CommRingCat.ofHom g := by
    ext a
    exact (hg_base a).symm
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w)
  apply PushoutCocone.isColimitAux'
  intro s
  have hw : s.inl.hom.comp f = s.inr.hom.comp (AdjoinRoot.of p) :=
    congrArg CommRingCat.Hom.hom s.condition
  have hr : q.eval₂ s.inl.hom (s.inr.hom (AdjoinRoot.root p)) = 0 := by
    rw [hq, Polynomial.eval₂_map, hw, ← Polynomial.hom_eval₂]
    change s.inr.hom (p.eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p)) = 0
    rw [AdjoinRoot.eval₂_root, map_zero]
  let d : AdjoinRoot q →+* s.pt :=
    AdjoinRoot.lift s.inl.hom (s.inr.hom (AdjoinRoot.root p)) hr
  have hd_base (b : B) : d (AdjoinRoot.of q b) = s.inl b :=
    AdjoinRoot.lift_of _
  have hd_root : d (AdjoinRoot.root q) = s.inr (AdjoinRoot.root p) :=
    AdjoinRoot.lift_root _
  refine ⟨CommRingCat.ofHom d, ?_, ?_, ?_⟩
  · ext b
    exact hd_base b
  · apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change d (g (AdjoinRoot.of p a)) = s.inr (AdjoinRoot.of p a)
      rw [hg_base, hd_base]
      exact DFunLike.congr_fun hw a
    · change d (g (AdjoinRoot.root p)) = s.inr (AdjoinRoot.root p)
      rw [hg_root, hd_root]
  · intro k hleft hright
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro b
      change k.hom (AdjoinRoot.of q b) = d (AdjoinRoot.of q b)
      rw [hd_base]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hleft) b
    · have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hright)
        (AdjoinRoot.root p)
      change k.hom (g (AdjoinRoot.root p)) = _ at h
      rw [hg_root] at h
      change k.hom (AdjoinRoot.root q) = d (AdjoinRoot.root q)
      rw [hd_root]
      exact h

end VasiuICM.AlgebraicBaseChange

#print axioms VasiuICM.AlgebraicBaseChange.adjoinRoot_coefficient_isPushout
