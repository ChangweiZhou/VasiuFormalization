import RequestProject.Vasiu.StandardModularDistinguishedFibreIndependence
import RequestProject.Vasiu.StandardModularUniversalTorsionGeometricRank

/-! # The prescribed coordinate basis enumerates the original geometric kernel

The actual coefficient homomorphism is already proved injective. The
established nine-point count of the original intrinsic kernel gives
exhaustiveness, preserving the original P and Q rather than choosing a basis.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open GoodReductionJacobian

namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic WeierstrassCurve.Affine

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R
variable {K : Type} [Field K] (f : CoordinateRing R →+* K)

variable [DecidableEq K]

/-- These are sections of the original kernel, not of a replacement torsion model. -/
def distinguishedGeometricKernelMap (p : ZMod 3 × ZMod 3) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      (projectiveTorsionScheme (universalCurve R) 3).hom :=
  ⟨(affineTorsionToKernelSection ((universalCurve R).map f) 3
      ⟨distinguishedFibreCoefficientMap R f p, distinguishedFibreCoefficientMap_three R f p⟩).1 ≫
      projectiveTorsionCoefficientMap (universalCurve R) f 3, by
    change (_ ≫ projectiveTorsionCoefficientMap (universalCurve R) f 3) ≫
      ((projectiveCommGroupScheme (universalCurve R)).torsion 3).hom = _
    rw [Category.assoc, projectiveTorsionCoefficientMap_over, ← Category.assoc,
      (affineTorsionToKernelSection ((universalCurve R).map f) 3
        ⟨distinguishedFibreCoefficientMap R f p,
          distinguishedFibreCoefficientMap_three R f p⟩).2, Category.id_comp]⟩

@[reassoc] theorem distinguishedGeometricKernelMap_inclusion (p : ZMod 3 × ZMod 3) :
    (distinguishedGeometricKernelMap R f p).1 ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    (affinePointToOriginalSection (universalCurve R) f
      (distinguishedFibreCoefficientMap R f p)).1 := by
  change (_ ≫ projectiveTorsionCoefficientMap (universalCurve R) f 3) ≫
    (projectiveCommGroupScheme (universalCurve R)).torsionIncl 3 = _
  rw [Category.assoc, projectiveTorsionCoefficientMap_incl,
    ← Category.assoc, affineTorsionToKernelSection_incl]
  rfl

/-- The included point is literally the original relative-group linear combination
of the two original sections after evaluation at `f`. -/
theorem distinguishedGeometricKernelMap_linComb (p : ZMod 3 × ZMod 3) :
    (distinguishedGeometricKernelMap R f p).1 ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    ((projectiveCommGroupScheme (universalCurve R)).toAnthropicRelativeGroupLaw.linCombOver
      (Spec.map (CommRingCat.ofHom f))
      (schemeHomOverComp (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _)
        (firstDistinguishedSection R))
      (schemeHomOverComp (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _)
        (secondDistinguishedSection R)) p.1.val p.2.val).1 := by
  rw [distinguishedGeometricKernelMap_inclusion, distinguishedFibreCoefficientMap_val,
    affinePointToOriginalSection_add, affinePointToOriginalSection_nsmul,
    affinePointToOriginalSection_nsmul]
  have hP : affinePointToOriginalSection (universalCurve R) f (distinguishedFibreFirst R f) =
      schemeHomOverComp (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _)
        (firstDistinguishedSection R) := Subtype.ext (distinguishedFibreFirst_original R f)
  have hQ : affinePointToOriginalSection (universalCurve R) f (distinguishedFibreSecond R f) =
      schemeHomOverComp (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _)
        (secondDistinguishedSection R) := Subtype.ext (distinguishedFibreSecond_original R f)
  rw [hP, hQ]
  rfl

/-- The nine actual combinations are distinct on the original kernel carrier. -/
theorem distinguishedGeometricKernelMap_injective :
    Function.Injective (distinguishedGeometricKernelMap R f) := by
  intro p q h
  apply distinguishedFibreCoefficientMap_injective R f
  apply affinePointToOriginalSection_injective (universalCurve R) f
  apply Subtype.ext
  have hi := congrArg (fun s => s.1 ≫ projectiveTorsionInclusion (universalCurve R) 3) h
  simpa only [distinguishedGeometricKernelMap_inclusion] using! hi

/-- The first standard generator is the original first kernel section at `f`. -/
theorem distinguishedGeometricKernelMap_first :
    (distinguishedGeometricKernelMap R f (1, 0)).1 =
      Spec.map (CommRingCat.ofHom f) ≫ (firstDistinguishedThreeTorsionSection R).1 := by
  apply pullback.hom_ext
  · change (distinguishedGeometricKernelMap R f (1, 0)).1 ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
      (Spec.map (CommRingCat.ofHom f) ≫
        (firstDistinguishedThreeTorsionSection R).1) ≫
          projectiveTorsionInclusion (universalCurve R) 3
    rw [distinguishedGeometricKernelMap_inclusion, Category.assoc,
      firstDistinguishedThreeTorsionSection_inclusion]
    have hp : distinguishedFibreCoefficientMap R f (1, 0) = distinguishedFibreFirst R f := by
      simpa using! distinguishedFibreCoefficientMap_intCast R f 1 0
    rw [hp]
    exact distinguishedFibreFirst_original R f
  · change (distinguishedGeometricKernelMap R f (1, 0)).1 ≫
        (projectiveTorsionScheme (universalCurve R) 3).hom =
      (Spec.map (CommRingCat.ofHom f) ≫ (firstDistinguishedThreeTorsionSection R).1) ≫
        (projectiveTorsionScheme (universalCurve R) 3).hom
    rw [Category.assoc, (firstDistinguishedThreeTorsionSection R).2, Category.comp_id]
    exact (distinguishedGeometricKernelMap R f (1, 0)).2

/-- The second standard generator is the original second kernel section at `f`. -/
theorem distinguishedGeometricKernelMap_second :
    (distinguishedGeometricKernelMap R f (0, 1)).1 =
      Spec.map (CommRingCat.ofHom f) ≫ (secondDistinguishedThreeTorsionSection R).1 := by
  apply pullback.hom_ext
  · change (distinguishedGeometricKernelMap R f (0, 1)).1 ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
      (Spec.map (CommRingCat.ofHom f) ≫
        (secondDistinguishedThreeTorsionSection R).1) ≫
          projectiveTorsionInclusion (universalCurve R) 3
    rw [distinguishedGeometricKernelMap_inclusion, Category.assoc,
      secondDistinguishedThreeTorsionSection_inclusion]
    have hp : distinguishedFibreCoefficientMap R f (0, 1) = distinguishedFibreSecond R f := by
      simpa using! distinguishedFibreCoefficientMap_intCast R f 0 1
    rw [hp]
    exact distinguishedFibreSecond_original R f
  · change (distinguishedGeometricKernelMap R f (0, 1)).1 ≫
        (projectiveTorsionScheme (universalCurve R) 3).hom =
      (Spec.map (CommRingCat.ofHom f) ≫ (secondDistinguishedThreeTorsionSection R).1) ≫
        (projectiveTorsionScheme (universalCurve R) 3).hom
    rw [Category.assoc, (secondDistinguishedThreeTorsionSection R).2, Category.comp_id]
    exact (distinguishedGeometricKernelMap R f (0, 1)).2

/-- Exhaustiveness uses the proved count of the actual original geometric kernel. -/
theorem distinguishedGeometricKernelMap_bijective [IsAlgClosed K] :
    Function.Bijective (distinguishedGeometricKernelMap R f) := by
  have hc : Nat.card (SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      (projectiveTorsionScheme (universalCurve R) 3).hom) = 9 := by
    simpa only [StandardModularUniversalProjectiveCurve.universalAbelianScheme_torsion] using!
      StandardModularUniversalProjectiveCurve.universalAbelianScheme_torsion_geometricSections_card
        R 3 (coordinateThree_isUnit R) f
  haveI : Finite (SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      (projectiveTorsionScheme (universalCurve R) 3).hom) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  apply (distinguishedGeometricKernelMap_injective R f).bijective_of_nat_card_le
  rw [hc]
  simp [Nat.card_eq_fintype_card]

/-- Every geometric section of the literal kernel has unique marked coefficients. -/
theorem distinguishedGeometricKernelMap_existsUnique [IsAlgClosed K]
    (s : SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      (projectiveTorsionScheme (universalCurve R) 3).hom) :
    ∃! p : ZMod 3 × ZMod 3, distinguishedGeometricKernelMap R f p = s := by
  obtain ⟨p, hp⟩ := (distinguishedGeometricKernelMap_bijective R f).2 s
  exact ⟨p, hp, fun q hq => distinguishedGeometricKernelMap_injective R f (hq.trans hp.symm)⟩

/-- The prescribed coordinate basis parametrizes the original geometric kernel. -/
def distinguishedGeometricKernelEquiv [IsAlgClosed K] :
    (ZMod 3 × ZMod 3) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      (projectiveTorsionScheme (universalCurve R) 3).hom :=
  Equiv.ofBijective _ (distinguishedGeometricKernelMap_bijective R f)

@[simp] theorem distinguishedGeometricKernelEquiv_apply [IsAlgClosed K]
    (p : ZMod 3 × ZMod 3) :
    distinguishedGeometricKernelEquiv R f p = distinguishedGeometricKernelMap R f p := rfl

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.distinguishedFibre_independent
#print axioms VasiuICM.StandardModularIntegralLevelThree.distinguishedGeometricKernelMap_bijective


