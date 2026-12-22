import RequestProject.Reuse.NativeChartIntersection

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- Literal base section restrictions commute with the canonical numerator map. -/
theorem nativeChartNumerator_restrict (A : CommRingCat.{u}) (U : (Spec A).Opens)
    (V W : (Spec A).Opens) (h : W ≤ V) (a : A) :
    (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono h)).op).hom
      (U.ι.app V (((Scheme.ΓSpecIso A).inv ≫
        (Spec A).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom a)) =
    U.ι.app W (((Scheme.ΓSpecIso A).inv ≫
      (Spec A).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom a) := by
  have hn := congrArg (fun k : Γ(Spec A,V) ⟶ Γ(U,U.ι ⁻¹ᵁ W) =>
      k (((Scheme.ΓSpecIso A).inv ≫
        (Spec A).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom a))
    (U.ι.naturality (homOfLE h).op)
  refine hn.symm.trans ?_
  -- (Mathlib v4.31.0) spell out the remaining restriction step.
  rw [ConcreteCategory.comp_apply]
  congr 1

/-- Any produced chart values with literal numerator readbacks have the literal restriction square. -/
theorem nativeChartValue_restriction (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (x z : A)
    (h : PrimeSpectrum.basicOpen z ≤ PrimeSpectrum.basicOpen x)
    (ex : Localization.Away x ≃+* Γ(U,U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x))
    (ez : Localization.Away z ≃+* Γ(U,U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen z))
    (j : Localization.Away x →+* Localization.Away z)
    (hj : ∀ a : A, j (algebraMap A _ a) = algebraMap A _ a)
    (hx : ∀ a : A, ex (algebraMap A _ a) = U.ι.app (PrimeSpectrum.basicOpen x)
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom a))
    (hz : ∀ a : A, ez (algebraMap A _ a) = U.ι.app (PrimeSpectrum.basicOpen z)
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom a)) :
    (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono h)).op).hom.comp ex.toRingHom =
      ez.toRingHom.comp j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  ext a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hx, hj, hz]
  exact nativeChartNumerator_restrict (CommRingCat.of A) U _ _ h a
end VasiuICM
#print axioms VasiuICM.nativeChartNumerator_restrict
#print axioms VasiuICM.nativeChartValue_restriction
