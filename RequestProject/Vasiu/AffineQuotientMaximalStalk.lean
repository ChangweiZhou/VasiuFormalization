import RequestProject.Vasiu.LocalizationQuotientAtPrime
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Every maximal point of an actual affine quotient is realized by the
original affine chart and its actual stalk. No global closedness is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem affineQuotientMaximal_exists_stalkEquiv
    {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (J : Ideal Γ(X,U)) (p : MaximalSpectrum (Γ(X,U) ⧸ J)) :
    ∃ (x : X) (hx : x ∈ U),
      (hU.primeIdealOf ⟨x,hx⟩).asIdeal = p.asIdeal.comap (Ideal.Quotient.mk J) ∧
      ∃ E : Localization.AtPrime p.asIdeal ≃+*
          (X.presheaf.stalk x ⧸ J.map (X.presheaf.germ U x hx).hom),
        ∀ b : Γ(X,U), E (algebraMap (Γ(X,U) ⧸ J) (Localization.AtPrime p.asIdeal)
          (Ideal.Quotient.mk J b)) =
          Ideal.Quotient.mk _ (X.presheaf.germ U x hx b) := by
  let q : Ideal Γ(X,U) := p.asIdeal.comap (Ideal.Quotient.mk J)
  letI : q.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let z : PrimeSpectrum Γ(X,U) := ⟨q,inferInstance⟩
  let xU : U := hU.isoSpec.inv z
  have hpoint : (hU.primeIdealOf xU).asIdeal = q := by
    change (hU.isoSpec.hom (hU.isoSpec.inv z)).asIdeal = q
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  let γ := (X.presheaf.germ U xU.1 xU.2).hom
  letI : Algebra Γ(X,U) (X.presheaf.stalk xU.1) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf xU
  letI : IsLocalization.AtPrime (X.presheaf.stalk xU.1) q := by
    have hc : q.primeCompl = (hU.primeIdealOf xU).asIdeal.primeCompl := by
      ext a
      change a ∉ q ↔ a ∉ (hU.primeIdealOf xU).asIdeal
      rw [hpoint]
    change IsLocalization q.primeCompl (X.presheaf.stalk xU.1)
    rw [hc]
    exact hU.isLocalization_stalk xU
  have hJq : J ≤ q := by
    intro b hb
    change Ideal.Quotient.mk J b ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    exact p.asIdeal.zero_mem
  have hmap : q.map (Ideal.Quotient.mk J) = p.asIdeal :=
    Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective p.asIdeal
  letI : (q.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hJq
  letI : Algebra (Γ(X,U) ⧸ J) (X.presheaf.stalk xU.1 ⧸ J.map γ) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  letI : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk xU.1 ⧸ J.map γ) := by
    have hc : p.asIdeal.primeCompl = (q.map (Ideal.Quotient.mk J)).primeCompl := by
      ext a
      change a ∉ p.asIdeal ↔ a ∉ q.map (Ideal.Quotient.mk J)
      rw [hmap]
    rw [hc, ← quotient_primeCompl_map q J hJq]
    exact quotient_isLocalization Γ(X,U) (X.presheaf.stalk xU.1) q.primeCompl J
  let E := IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    (X.presheaf.stalk xU.1 ⧸ J.map γ)
  refine ⟨xU.1,xU.2,hpoint,E.toRingEquiv,?_⟩
  intro b
  exact E.commutes (Ideal.Quotient.mk J b)

end VasiuICM
#print axioms VasiuICM.affineQuotientMaximal_exists_stalkEquiv
