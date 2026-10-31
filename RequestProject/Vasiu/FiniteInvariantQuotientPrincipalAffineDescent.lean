import RequestProject.Vasiu.FiniteGroupInvariantLocalizationEquiv
import RequestProject.Concrete.AffineFiniteGroupQuotient
import Mathlib.AlgebraicGeometry.AffineScheme

/-!  Affine-target descent on the
literal localization of a finite invariant quotient, together with the
actual arrow isomorphism identifying the principal-open restriction.
No categorical-quotient premise, freeness, or regularity is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteInvariantLocalization
variable {G A S : Type} [Group G] [Finite G] [CommRing A]
  [MulSemiringAction G A] [CommRing S] [Algebra A S]
variable (s : A) [IsLocalization.Away s S] (hs : ∀ g : G, g • s = s)
variable (T : Type) [CommRing T] [Algebra (FixedPoints.subring A G) T]
  [IsLocalization.Away (fixedDenominator s hs) T]

/-- Exact ring universal property of the produced localized inclusion. -/
theorem localizedFixedInclusion_ring_descent {D : Type} [CommRing D]
    (ψ : D →+* S)
    (hψ : ∀ g : G, ∀ a : D, awayActionMap (S:=S) s hs g (ψ a) = ψ a) :
    ∃! δ : D →+* T, (localizedFixedInclusion (S:=S) s hs T).comp δ = ψ := by
  let ψf : D →+* localizedFixedSubring (S:=S) s hs :=
    ψ.codRestrict (localizedFixedSubring (S:=S) s hs) (fun a g => hψ g a)
  let E := localizedFixedEquiv (S:=S) s hs T
  let δ : D →+* T := E.symm.toRingHom.comp ψf
  have hδ : (localizedFixedInclusion (S:=S) s hs T).comp δ = ψ := by
    ext a
    exact congrArg Subtype.val (E.apply_symm_apply (ψf a))
  refine ⟨δ,hδ,?_⟩
  intro χ hχ
  ext a
  apply localizedFixedInclusion_injective (S:=S) s hs T
  exact (congrArg (fun k : D →+* S => k a) hχ).trans
    (congrArg (fun k : D →+* S => k a) hδ).symm

/-- Affine-target universality on actual Spec localizations. -/
theorem localizedFixedInclusion_affine_descent (D : CommRingCat)
    (f : Spec (CommRingCat.of S) ⟶ Spec D)
    (hf : ∀ g : G,
      Spec.map (CommRingCat.ofHom (awayActionMap (S:=S) s hs g)) ≫ f = f) :
    ∃! h : Spec (CommRingCat.of T) ⟶ Spec D,
      Spec.map (CommRingCat.ofHom (localizedFixedInclusion (S:=S) s hs T)) ≫ h = f := by
  obtain ⟨ψ,rfl⟩ := FiniteGroupQuotient.exists_spec_map f
  have hψ (g : G) (a : D) : awayActionMap (S:=S) s hs g (ψ.hom a) = ψ.hom a := by
    have hh := hf g
    rw [← Spec.map_comp] at hh
    exact congrArg (fun k : D ⟶ CommRingCat.of S => k.hom a) (Spec.map_inj.mp hh)
  obtain ⟨δ,hδ,hunique⟩ := localizedFixedInclusion_ring_descent s hs T ψ.hom hψ
  refine ⟨Spec.map (CommRingCat.ofHom δ), ?_, ?_⟩
  · dsimp only
    rw [← Spec.map_comp]
    exact congrArg (fun k : D →+* S => Spec.map (CommRingCat.ofHom k)) hδ
  · intro h hh
    obtain ⟨χ,rfl⟩ := FiniteGroupQuotient.exists_spec_map h
    rw [← Spec.map_comp] at hh
    have hχ : (localizedFixedInclusion (S:=S) s hs T).comp χ.hom = ψ.hom :=
      congrArg (fun k : D ⟶ CommRingCat.of S => k.hom) (Spec.map_inj.mp hh)
    exact congrArg (fun k : D →+* T => Spec.map (CommRingCat.ofHom k)) (hunique χ.hom hχ)

end VasiuICM.FiniteInvariantLocalization

namespace VasiuICM.FiniteGroupQuotient
open FiniteInvariantLocalization
variable (O A : Type) [CommRing O] [CommRing A] [Algebra O A]
variable (G : Type) [Group G] [Finite G] [MulSemiringAction G A] [SMulCommClass G O A]
variable (s : invariantSubalgebra O A G)

abbrev invariantPrincipalSource := Localization.Away (s : A)
abbrev invariantPrincipalTarget := Localization.Away s

local instance invariantPrincipalFixedAlgebra :
    Algebra (FixedPoints.subring A G) (invariantPrincipalTarget O A G s) :=
  inferInstanceAs (Algebra (invariantSubalgebra O A G) (Localization.Away s))

local instance invariantPrincipalFixedLocalization :
    IsLocalization.Away (fixedDenominator (s : A) s.property)
      (invariantPrincipalTarget O A G s) := by
  change IsLocalization.Away s (Localization.Away s)
  infer_instance


def invariantPrincipalInclusion : invariantPrincipalTarget O A G s →+*
    invariantPrincipalSource O A G s :=
  Localization.awayMap (algebraMap (invariantSubalgebra O A G) A) s

/-- The existing fixed-subring equivalence applies to the actual project's
invariantSubalgebra; both have the same subtype and induced ring structure. -/
def invariantPrincipalFixedEquiv :
    invariantPrincipalTarget O A G s ≃+*
      localizedFixedSubring (S:=invariantPrincipalSource O A G s) (s : A) s.property :=
  localizedFixedEquiv (S:=invariantPrincipalSource O A G s) (s : A) s.property
    (invariantPrincipalTarget O A G s)

theorem invariantPrincipalInclusion_eq :
    invariantPrincipalInclusion O A G s =
      localizedFixedInclusion (S:=invariantPrincipalSource O A G s) (s : A) s.property
        (invariantPrincipalTarget O A G s) := rfl

/-- The genuine principal-open map of the ORIGINAL quotient, not a supplied
comparison. The source is exactly the inverse-image open of D(s). -/
def invariantQuotientPrincipalOpenArrowIso :
    Arrow.mk (quotientProj O A G ∣_ (PrimeSpectrum.basicOpen s)) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (invariantPrincipalInclusion O A G s))) :=
  SpecMapRestrictBasicOpenIso (quotientRingHom O A G) s

theorem invariantPrincipal_affine_descent (D : CommRingCat)
    (f : Spec (CommRingCat.of (invariantPrincipalSource O A G s)) ⟶ Spec D)
    (hf : ∀ g : G,
      Spec.map (CommRingCat.ofHom (awayActionMap
        (S:=invariantPrincipalSource O A G s) (s : A) s.property g)) ≫ f = f) :
    ∃! h : Spec (CommRingCat.of (invariantPrincipalTarget O A G s)) ⟶ Spec D,
      Spec.map (CommRingCat.ofHom (invariantPrincipalInclusion O A G s)) ≫ h = f := by
  rw [invariantPrincipalInclusion_eq]
  exact localizedFixedInclusion_affine_descent (s : A) s.property
    (invariantPrincipalTarget O A G s) D f hf

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteInvariantLocalization.localizedFixedInclusion_ring_descent
#print axioms VasiuICM.FiniteInvariantLocalization.localizedFixedInclusion_affine_descent
#print axioms VasiuICM.FiniteGroupQuotient.invariantPrincipalFixedEquiv
#print axioms VasiuICM.FiniteGroupQuotient.invariantQuotientPrincipalOpenArrowIso
#print axioms VasiuICM.FiniteGroupQuotient.invariantPrincipal_affine_descent
