import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Reducedness of the actual coordinate ring of an affine inverse limit

The finite étale fibres in Va3 §3.2.3(2) are reduced. In the actual affine
inverse limit, every section comes from a finite stage, and an equation
holding in the limit holds at a later stage. Applying this to a nilpotent
section proves reducedness of the actual limit ring without injectivity of
the transition maps or a Noetherianity assumption on the limit.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.ReducedAffineLimit
universe u

/-- An actual cofiltered limit of affine schemes with reduced coordinate
rings has a reduced coordinate ring. Nilpotence is detected at a later
finite stage, where reducedness kills the represented element. -/
theorem isReduced_appTop_of_isLimit
    {J : Type u} [SmallCategory J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, IsAffine (D.obj j)] [∀ j, _root_.IsReduced Γ(D.obj j, ⊤)] :
    _root_.IsReduced Γ(c.pt, ⊤) := by
  constructor
  intro x hx
  obtain ⟨i, y, rfl⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit D c hc x
  obtain ⟨n, hn⟩ := hx
  have hpow : (c.π.app i).appTop (y ^ n) = 0 := by simpa only [map_pow] using! hn
  obtain ⟨j, f, hf⟩ :=
    exists_appTop_map_eq_zero_of_isAffine_of_isLimit D c hc i (y ^ n) hpow
  have hz : (D.map f).appTop y = 0 :=
    IsReduced.eq_zero _ ⟨n, by simpa only [map_pow] using! hf⟩
  rw [← c.w f, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hz, map_zero]

end VasiuICM.ReducedAffineLimit
#print axioms VasiuICM.ReducedAffineLimit.isReduced_appTop_of_isLimit
