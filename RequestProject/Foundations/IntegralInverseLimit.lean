import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Integrality of actual cofiltered inverse limits

The actual limit of integral schemes over a fixed base is integral over
that base. Over an affine base, every section of the affine limit comes
from a stage and inherits its monic equation. Pullback along the actual
affine cover of a general base preserves the limiting cone, so affine-local
verification gives the general result.

This is the pro-finite integrality argument required by Va3, §2.9,
§3.2.3(2), and the compact quotient in Lemma 6.2.3. No flatness, finite type,
Noetherianity, injectivity of section maps, or integral-domain hypothesis is
required. The diagram, cone, and all structure maps are actual schemes and
scheme morphisms.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.IntegralInverseLimit
universe u

/-- Integrality over an affine base passes to the actual cofiltered limit.
Every global section of the limit comes from a stage, where it satisfies a
monic equation over the base; that equation survives pullback to the limit. -/
theorem isIntegralHom_of_isLimit_affineBase
    {J : Type u} [SmallCategory J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    {Y : Scheme.{u}} [IsAffine Y] (t : ∀ i, D.obj i ⟶ Y)
    (q : c.pt ⟶ Y) (hq : ∀ i, c.π.app i ≫ t i = q)
    [∀ i, IsIntegralHom (t i)] : IsIntegralHom q := by
  haveI : ∀ i, IsAffine (D.obj i) := fun i => isAffine_of_isAffineHom (t i)
  haveI : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  rw [HasAffineProperty.iff_of_isAffine (P := @IsIntegralHom)]
  refine ⟨inferInstance, ?_⟩
  change q.appTop.hom.IsIntegral
  intro x
  obtain ⟨i, y, hy⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit D c hc x
  have hint : (t i).appTop.hom.IsIntegral :=
    ((HasAffineProperty.iff_of_isAffine (P := @IsIntegralHom)).mp
      (inferInstance : IsIntegralHom (t i))).2
  have hz := (hint y).map (c.π.app i).appTop.hom
  have hring : (c.π.app i).appTop.hom.comp (t i).appTop.hom = q.appTop.hom := by
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, hq i]
  rwa [hring, hy] at hz

/-- Integral morphisms are closed under actual cofiltered limits over any
base scheme. Affine localization commutes with the limit by pullback. -/
theorem isIntegralHom_of_isLimit
    {J : Type u} [SmallCategory J] [IsCofiltered J]
    {Y : Scheme.{u}} (D : J ⥤ Over Y) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsIntegralHom (D.obj i).hom] : IsIntegralHom c.pt.hom := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsIntegralHom) Y.affineCover]
  intro a
  letI : IsAffine (Y.affineCover.X a) := inferInstanceAs (IsAffine (Spec _))
  let E := D ⋙ Over.pullback (Y.affineCover.f a)
  let cc := (Over.pullback (Y.affineCover.f a)).mapCone c
  have hcc : IsLimit cc := isLimitOfPreserves _ hc
  let F := E ⋙ Over.forget _
  let cf := (Over.forget _).mapCone cc
  have hcf : IsLimit cf := isLimitOfPreserves _ hcc
  haveI : ∀ i, IsIntegralHom (E.obj i).hom := fun i => by
    change IsIntegralHom (pullback.snd (D.obj i).hom (Y.affineCover.f a))
    infer_instance
  exact @isIntegralHom_of_isLimit_affineBase J _ _ F cf hcf
    (Y.affineCover.X a) (inferInstanceAs (IsAffine (Y.affineCover.X a)))
    (fun i => (E.obj i).hom) cc.pt.hom (fun i => Over.w (cc.π.app i))
    (fun i => inferInstanceAs (IsIntegralHom (E.obj i).hom))

end VasiuICM.IntegralInverseLimit
#print axioms VasiuICM.IntegralInverseLimit.isIntegralHom_of_isLimit_affineBase
#print axioms VasiuICM.IntegralInverseLimit.isIntegralHom_of_isLimit
