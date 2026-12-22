import RequestProject.Vasiu.StandardModularFullLevelSaturation

/-!
# Identity finite-adelic representatives at full level

The represented full-level factorization is now strong enough to reduce an
actual modular complex quotient point to a pair with finite-adelic coordinate
`1`.  This is the first quotient-level consequence needed before identifying
the remaining rational Hodge quotient with the complex `j`-line.

This file deliberately stops at that exact consequence.  It does not identify
the rational Hodge quotient with `j`, and it does not assert a canonical-model
or analytic uniformization theorem.
-/

namespace VasiuICM
namespace StandardModularFullLevelComplexReduction

open CategoryTheory
open ModularCurveShimura

noncomputable abbrev fullLevel : Subgroup FiniteAdelicGL2 :=
  standardModularCoverFiniteAdelicLevel.subgroup

/-- The rational relation on normalized representatives at the represented
full level.  The finite-adelic membership condition is essential: two
identity-coordinate representatives are equivalent only when the rational
element's finite component lands in the actual represented level subgroup. -/
def rationalHodgeRel (x y : HodgeDomain) : Prop :=
  ∃ q : RationalGL2,
    rationalToFiniteAdeles q ∈ fullLevel ∧
      y.1 = rationalToRealGL2 q * x.1 * (rationalToRealGL2 q)⁻¹

theorem rationalHodgeRel_refl (x : HodgeDomain) :
    rationalHodgeRel x x := by
  refine ⟨1, ?_, ?_⟩
  · simp
  · simp

theorem rationalHodgeRel_symm {x y : HodgeDomain}
    (hxy : rationalHodgeRel x y) :
    rationalHodgeRel y x := by
  obtain ⟨q, hq, hxy⟩ := hxy
  refine ⟨q⁻¹, Subgroup.inv_mem fullLevel hq, ?_⟩
  simp only [map_inv, inv_inv]
  rw [hxy]
  group

theorem rationalHodgeRel_trans {x y z : HodgeDomain}
    (hxy : rationalHodgeRel x y) (hyz : rationalHodgeRel y z) :
    rationalHodgeRel x z := by
  obtain ⟨q₁, hq₁, hxy⟩ := hxy
  obtain ⟨q₂, hq₂, hyz⟩ := hyz
  refine ⟨q₂ * q₁, ?_, ?_⟩
  · rw [map_mul]
    exact Subgroup.mul_mem fullLevel hq₂ hq₁
  rw [map_mul, hyz, hxy]
  group

/-- The actual rational Hodge quotient left after full-level reduction. -/
def rationalHodgeSetoid : Setoid HodgeDomain where
  r := rationalHodgeRel
  iseqv := ⟨rationalHodgeRel_refl,
    @rationalHodgeRel_symm, @rationalHodgeRel_trans⟩

abbrev RationalHodgeQuotient := Quotient rationalHodgeSetoid

/-- Every actual full-level modular quotient class has a representative with
identity finite-adelic coordinate.  The representative is obtained from the
actual rational/finite-adelic factorization, and the Hodge coordinate remains
an actual point of the represented conjugacy class. -/
theorem fullLevel_identity_representative
    (x : ComplexShimuraPoints fullLevel) :
    ∃ J : HodgeDomain,
      x = Quotient.mk (complexUniformizationSetoid fullLevel) (J, 1) := by
  induction x using Quotient.inductionOn with
  | _ pair =>
      obtain ⟨q, k, hq⟩ :=
        StandardModularFullLevelReduction.exists_rationalGL2_mul_standardLevel
          pair.2
      let J : HodgeDomain :=
        ⟨rationalToRealGL2 q⁻¹ * pair.1.1 *
            (rationalToRealGL2 q⁻¹)⁻¹,
          hodgeConjugacyClass_conjugation_stable pair.1.2
            (rationalToRealGL2 q⁻¹)⟩
      refine ⟨J, ?_⟩
      apply Quotient.sound
      refine ⟨q⁻¹, k⁻¹, ?_, ?_⟩
      · rfl
      · change (1 : FiniteAdelicGL2) =
          rationalToFiniteAdeles q⁻¹ * pair.2 *
            ((k⁻¹ : fullLevel) : FiniteAdelicGL2)
        rw [← hq, map_inv]
        change (1 : FiniteAdelicGL2) =
          (rationalToFiniteAdeles q)⁻¹ *
            (rationalToFiniteAdeles q * k) * (k⁻¹ : FiniteAdelicGL2)
        group

/-- A chosen actual identity-coordinate representative for each full-level
quotient point. -/
noncomputable def identityRepresentative
    (x : ComplexShimuraPoints fullLevel) : HodgeDomain :=
  Classical.choose (fullLevel_identity_representative x)

theorem identityRepresentative_spec
    (x : ComplexShimuraPoints fullLevel) :
    x = Quotient.mk (complexUniformizationSetoid fullLevel)
      (identityRepresentative x, 1) :=
  Classical.choose_spec (fullLevel_identity_representative x)

noncomputable def rationalHodgeQuotientToFull
    (z : RationalHodgeQuotient) : ComplexShimuraPoints fullLevel :=
  Quotient.lift
    (fun J : HodgeDomain =>
      Quotient.mk (complexUniformizationSetoid fullLevel) (J, 1))
    (by
      intro J K hJK
      obtain ⟨q, hq, hJK⟩ := hJK
      apply Quotient.sound
      refine ⟨q, ⟨rationalToFiniteAdeles q⁻¹,
        Subgroup.inv_mem fullLevel hq⟩, hJK, ?_⟩
      change (1 : FiniteAdelicGL2) =
        rationalToFiniteAdeles q * (1 : FiniteAdelicGL2) *
          rationalToFiniteAdeles q⁻¹
      rw [map_inv]
      group)
    z

noncomputable def fullToRationalHodgeQuotient
    (x : ComplexShimuraPoints fullLevel) : RationalHodgeQuotient :=
  Quotient.mk rationalHodgeSetoid (identityRepresentative x)

theorem fullToRationalHodgeQuotient_toFull
    (x : ComplexShimuraPoints fullLevel) :
    rationalHodgeQuotientToFull (fullToRationalHodgeQuotient x) = x := by
  change Quotient.mk (complexUniformizationSetoid fullLevel)
      (identityRepresentative x, 1) = x
  exact (identityRepresentative_spec x).symm

theorem rationalHodgeQuotientToFull_toRational
    (z : RationalHodgeQuotient) :
    fullToRationalHodgeQuotient (rationalHodgeQuotientToFull z) = z := by
  induction z using Quotient.inductionOn with
  | _ J =>
      simp only [rationalHodgeQuotientToFull, Quotient.lift_mk]
      apply Quotient.sound
      have hrep := identityRepresentative_spec
        (Quotient.mk (complexUniformizationSetoid fullLevel) (J, 1))
      have hrel := Quotient.exact hrep.symm
      obtain ⟨q, hk, hJ, hfinite⟩ := hrel
      refine ⟨q, ?_, hJ⟩
      have hfinite_eq : (1 : FiniteAdelicGL2) =
          rationalToFiniteAdeles q * (1 : FiniteAdelicGL2) *
            (hk : FiniteAdelicGL2) := by
        simpa using! hfinite
      have hqf : rationalToFiniteAdeles q =
          (hk : FiniteAdelicGL2)⁻¹ := by
        calc
          rationalToFiniteAdeles q =
              rationalToFiniteAdeles q * (1 : FiniteAdelicGL2) := by simp
          _ = (rationalToFiniteAdeles q * (1 : FiniteAdelicGL2) *
              (hk : FiniteAdelicGL2)) * (hk : FiniteAdelicGL2)⁻¹ := by
            simp
          _ = (1 : FiniteAdelicGL2) * (hk : FiniteAdelicGL2)⁻¹ := by
            rw [← hfinite_eq]
          _ = (hk : FiniteAdelicGL2)⁻¹ := by simp
      rw [hqf]
      exact Subgroup.inv_mem fullLevel hk.property

/-- Exact quotient-level reduction for the represented modular full level. -/
noncomputable def fullLevelRationalHodgeEquiv :
    RationalHodgeQuotient ≃ ComplexShimuraPoints fullLevel where
  toFun := rationalHodgeQuotientToFull
  invFun := fullToRationalHodgeQuotient
  left_inv := rationalHodgeQuotientToFull_toRational
  right_inv := fullToRationalHodgeQuotient_toFull

end StandardModularFullLevelComplexReduction
end VasiuICM
