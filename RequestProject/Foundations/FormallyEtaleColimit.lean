import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Etale.Basic

/-!
# Formal étaleness of actual algebra colimits

Va3 §3.2.3(2) presents all-level models by finite étale levels, and the
reverse implication of Lemma 6.2.3 requires regular formally smooth
all-level components. This file proves the infinitesimal algebra prerequisite
for that formal-smoothness argument. Source: `.codex-runs/Va3_2003-readback.tex`,
lines 1608-1612 and 4712, recovered from Git blob
`caea0e1cde70a2cd7615aa00740bce342995d380`.

A square-zero lifting problem for an actual colimit of formally étale
algebras restricts to a unique lifting problem at every stage. Uniqueness
makes the stage lifts compatible, so the colimit universal property gives
a unique lift for the colimit. The proof does not need filteredness; in
particular it applies to the directed algebra systems of affine pro-étale
limits. Composition then gives formal smoothness over an original base if
the fixed stage is formally smooth over it.

These are Mathlib's actual infinitesimal lifting properties. No finite
presentation, smoothness, local Noetherianity, regularity or healthiness of
the limit is asserted. In particular this does not replace Va3's
regularity/healthiness argument by an assumed consequence.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.FormallyEtaleColimit
universe u v

/-- The colimit of an actual diagram of formally étale `R`-algebras is
formally étale over `R`: unique infinitesimal lifts form a compatible cocone. -/
theorem formallyEtale_of_isColimit
    {R : Type u} [CommRing R] {J : Type v} [Category J]
    (D : J ⥤ CommAlgCat.{u} R) (c : Cocone D) (hc : IsColimit c)
    [∀ j, Algebra.FormallyEtale R (D.obj j)] :
    Algebra.FormallyEtale R c.pt := by
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B _ _ I hI
  let q : B →ₐ[R] B ⧸ I := Ideal.Quotient.mkₐ R I
  constructor
  · intro a b hab
    have h : CommAlgCat.ofHom a = CommAlgCat.ofHom b := by
      apply hc.hom_ext
      intro j
      apply CommAlgCat.hom_ext
      apply (Algebra.FormallyEtale.comp_bijective R (D.obj j) I hI).1
      change q.comp (a.comp (c.ι.app j).hom) = q.comp (b.comp (c.ι.app j).hom)
      simpa only [AlgHom.comp_assoc] using!
        congrArg (fun z : c.pt →ₐ[R] B ⧸ I => z.comp (c.ι.app j).hom) hab
    exact congrArg CommAlgCat.Hom.hom h
  · intro f
    let lift : ∀ j, D.obj j →ₐ[R] B := fun j =>
      Classical.choose ((Algebra.FormallyEtale.comp_bijective R (D.obj j) I hI).2
        (f.comp (c.ι.app j).hom))
    have hlift (j : J) : q.comp (lift j) = f.comp (c.ι.app j).hom :=
      Classical.choose_spec
        ((Algebra.FormallyEtale.comp_bijective R (D.obj j) I hI).2
          (f.comp (c.ι.app j).hom))
    have hcompat {i j : J} (a : i ⟶ j) :
        (lift j).comp (D.map a).hom = lift i := by
      apply (Algebra.FormallyEtale.comp_bijective R (D.obj i) I hI).1
      change q.comp ((lift j).comp (D.map a).hom) = q.comp (lift i)
      rw [← AlgHom.comp_assoc, hlift j, hlift i, AlgHom.comp_assoc]
      exact congrArg (fun z => f.comp z)
        (congrArg CommAlgCat.Hom.hom (c.w a))
    let s : Cocone D :=
      { pt := CommAlgCat.of R B
        ι :=
          { app := fun j => CommAlgCat.ofHom (lift j)
            naturality := by
              intro i j a
              simp only [Functor.const_obj_map, Category.comp_id]
              apply CommAlgCat.hom_ext
              exact hcompat a } }
    refine ⟨(hc.desc s).hom, ?_⟩
    have h : hc.desc s ≫ CommAlgCat.ofHom q = CommAlgCat.ofHom f := by
      apply hc.hom_ext
      intro j
      rw [← Category.assoc, hc.fac]
      apply CommAlgCat.hom_ext
      exact hlift j
    exact congrArg CommAlgCat.Hom.hom h

/-- An actual ind-étale algebra over a formally smooth stage is formally
smooth over the original base. This does not assert finite presentation. -/
theorem formallySmooth_of_isColimit
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {J : Type v} [Category J]
    (D : J ⥤ CommAlgCat.{u} A) (c : Cocone D) (hc : IsColimit c)
    [Algebra R c.pt] [IsScalarTower R A c.pt]
    [Algebra.FormallySmooth R A] [∀ j, Algebra.FormallyEtale A (D.obj j)] :
    Algebra.FormallySmooth R c.pt := by
  haveI := formallyEtale_of_isColimit D c hc
  exact Algebra.FormallySmooth.comp R A c.pt

end VasiuICM.FormallyEtaleColimit
#print axioms VasiuICM.FormallyEtaleColimit.formallyEtale_of_isColimit
#print axioms VasiuICM.FormallyEtaleColimit.formallySmooth_of_isColimit
