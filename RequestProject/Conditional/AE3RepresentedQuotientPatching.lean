import RequestProject.Concrete.TwoIdealAlgebraPatching
import RequestProject.Conditional.AE3RepresentedQuotientTensorDescent
import RequestProject.Conditional.AE3H0PrimeRootBigCellSmoothness
import RequestProject.Conditional.AE3QuotientChartInstances

/-!
# Milnor patching for the represented quotient diagram

This file specializes the concrete two-ideal algebra theorem to the actual
coordinate equalizer used in corrected AE.3.
-/

namespace VasiuICM

universe u

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups TwoIdealAlgebraPatching

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram
  O π hπ R₀ R M₀ G Chart I h)

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra
  overlapCoordRAlgebra leftCoordScalarTower rightCoordScalarTower
  overlapCoordScalarTower

/-- The constructed left restriction, viewed over the global base. -/
noncomputable def restrictLeftAlgHom :
    D.leftGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictLeft O π hπ R₀ R M₀ G Chart I h
  commutes' r := by
    exact ScalarExtensionAlgHom.commutes
      (componentToOverlapLeft I.ideal D.left D.right).toRingHom
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h D.left D.right)
      (componentQuotient I.ideal D.left r)

/-- The constructed right restriction, viewed over the global base. -/
noncomputable def restrictRightAlgHom :
    D.rightGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictRight O π hπ R₀ R M₀ G Chart I h
  commutes' r := by
    exact ScalarExtensionAlgHom.commutes
      (componentToOverlapRight I.ideal D.left D.right).toRingHom
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.fullOverlap)
      (componentQuotient I.ideal D.right r)

/-- The existing represented coordinate equalizer is the algebraic pullback
used by the Milnor theorem. -/
noncomputable def coordinateEqualizerEquivPullback :
    D.coordinateEqualizer ≃ₐ[R]
      Pullback
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The constructed left restriction becomes an equivalence after base
change to the overlap. -/
theorem restrictLeft_baseChange_bijective :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
    Function.Bijective
      ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h D.left D.right).baseChange
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h D.left D.right
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData C D.left D.right)
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal D.left) (OverlapRing R Chart I D.left D.right) e

/-- The constructed right restriction likewise becomes an equivalence after
base change to the overlap. -/
theorem restrictRight_baseChange_bijective :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I D.left D.right
    Function.Bijective
      ((quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
          D.left D.right D.fullOverlap).baseChange
        (componentToOverlapRight I.ideal D.left D.right).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h D.left D.right
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I D.left D.right
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData C D.left D.right)
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A :=
    representedFullOverlapEquality O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.fullOverlap
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I D.left D.right]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A).toAffineGroup.Coord :=
    AlgEquiv.cast
      (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord) heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal D.right) (OverlapRing R Chart I D.left D.right) (e.trans cast)

/-- The right restriction kernel is generated by the *left* component ideal.
This is derived from its constructed base-change equivalence. -/
theorem ker_restrictRightAlgHom :
    LinearMap.ker
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
      I.ideal D.left • (⊤ : Submodule R D.rightGroup.Coord) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I D.left D.right
  let composite : componentBase I.ideal D.right →+* D.overlapGroup.Coord :=
    (algebraMap (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord).comp
      (algebraMap (componentBase I.ideal D.right)
        (OverlapRing R Chart I D.left D.right))
  letI : Algebra (componentBase I.ideal D.right) D.overlapGroup.Coord :=
    composite.toAlgebra
  letI : IsScalarTower (componentBase I.ideal D.right)
      (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
    D.left D.right D.fullOverlap
  have hk := ker_scalarExtensionLinear_eq_smul_of_baseChange_injective
    (e := e)
    (componentToOverlapRight_surjective I.ideal D.left D.right)
    (D.restrictRight_baseChange_bijective O π hπ R₀ R M₀ G Chart I h).injective
  calc
    LinearMap.ker
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
        (LinearMap.ker
          (scalarExtensionLinear
            (algebraMap (componentBase I.ideal D.right)
              (OverlapRing R Chart I D.left D.right)) e rfl)).restrictScalars R := by
          ext x
          rfl
    _ = (RingHom.ker
          (algebraMap (componentBase I.ideal D.right)
            (OverlapRing R Chart I D.left D.right)) •
          (⊤ : Submodule (componentBase I.ideal D.right) D.rightGroup.Coord)).restrictScalars R :=
      congrArg (Submodule.restrictScalars R) hk
    _ = I.ideal D.left • (⊤ : Submodule R D.rightGroup.Coord) := by
      exact quotientFactorKernel_smul
        (I.ideal D.left) (I.ideal D.right) D.rightGroup.Coord

/-- The left restriction kernel is generated by the right component ideal. -/
theorem ker_restrictLeftAlgHom :
    LinearMap.ker
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
      I.ideal D.right • (⊤ : Submodule R D.leftGroup.Coord) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  let composite : componentBase I.ideal D.left →+* D.overlapGroup.Coord :=
    (algebraMap (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord).comp
      (algebraMap (componentBase I.ideal D.left)
        (OverlapRing R Chart I D.left D.right))
  letI : Algebra (componentBase I.ideal D.left) D.overlapGroup.Coord :=
    composite.toAlgebra
  letI : IsScalarTower (componentBase I.ideal D.left)
      (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
    D.left D.right
  have hk := ker_scalarExtensionLinear_eq_smul_of_baseChange_injective
    (e := e)
    (componentToOverlapLeft_surjective I.ideal D.left D.right)
    (D.restrictLeft_baseChange_bijective O π hπ R₀ R M₀ G Chart I h).injective
  calc
    LinearMap.ker
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
        (LinearMap.ker
          (scalarExtensionLinear
            (algebraMap (componentBase I.ideal D.left)
              (OverlapRing R Chart I D.left D.right)) e rfl)).restrictScalars R := by
          ext x
          rfl
    _ = (RingHom.ker
          (algebraMap (componentBase I.ideal D.left)
            (OverlapRing R Chart I D.left D.right)) •
          (⊤ : Submodule (componentBase I.ideal D.left) D.leftGroup.Coord)).restrictScalars R :=
      congrArg (Submodule.restrictScalars R) hk
    _ = I.ideal D.right • (⊤ : Submodule R D.leftGroup.Coord) := by
      exact quotientFactorKernel_smul_left
        (I.ideal D.left) (I.ideal D.right) D.leftGroup.Coord

/-- Left evaluation of the represented coordinate equalizer is surjective. -/
theorem evaluateLeftData_surjective :
    Function.Surjective
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h) := by
  intro b
  obtain ⟨c, hc⟩ := AE3RepresentedComponentPiClosure.quotientRestrictRight_surjective
    O π hπ R₀ R M₀ G Chart I h
    D.left D.right D.fullOverlap
    (D.restrictLeft O π hπ R₀ R M₀ G Chart I h b)
  exact ⟨⟨(b, c), hc.symm⟩, rfl⟩

/-- Right evaluation is surjective by the symmetric lifting argument. -/
theorem evaluateRightData_surjective :
    Function.Surjective
      (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h) := by
  intro c
  obtain ⟨b, hb⟩ := AE3RepresentedComponentPiClosure.quotientRestrictLeft_surjective
    O π hπ R₀ R M₀ G Chart I h
    D.left D.right
    (D.restrictRight O π hπ R₀ R M₀ G Chart I h c)
  exact ⟨⟨(b, c), hb⟩, rfl⟩

/-- The left evaluation kernel is the left chart ideal times the equalizer. -/
theorem ker_evaluateLeftData :
    LinearMap.ker
        (scalarExtensionLinear (componentQuotient I.ideal D.left)
          (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h) rfl) =
      I.ideal D.left • (⊤ : Submodule R D.coordinateEqualizer) := by
  let f := D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
  let g := D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
  let E := D.coordinateEqualizerEquivPullback O π hπ R₀ R M₀ G Chart I h
  have hI : ∀ r ∈ I.ideal D.left, algebraMap R D.leftGroup.Coord r = 0 := by
    intro r hr
    change algebraMap (componentBase I.ideal D.left) D.leftGroup.Coord
      (componentQuotient I.ideal D.left r) = 0
    have hq : componentQuotient I.ideal D.left r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [hq, map_zero]
  have hpull := ker_leftProjection_eq_smul (I.ideal D.left) f g hI
    (AE3RepresentedComponentPiClosure.quotientRestrictLeft_surjective
      O π hπ R₀ R M₀ G Chart I h D.left D.right)
    (D.ker_restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h)
  ext x
  have hsmul := algEquiv_mem_ideal_smul_top_iff E (I.ideal D.left) x
  rw [← hsmul, ← hpull]
  rfl

/-- The right evaluation kernel is the right chart ideal times the equalizer. -/
theorem ker_evaluateRightData :
    LinearMap.ker
        (scalarExtensionLinear (componentQuotient I.ideal D.right)
          (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h) rfl) =
      I.ideal D.right • (⊤ : Submodule R D.coordinateEqualizer) := by
  let f := D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
  let g := D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
  let E := D.coordinateEqualizerEquivPullback O π hπ R₀ R M₀ G Chart I h
  have hJ : ∀ r ∈ I.ideal D.right, algebraMap R D.rightGroup.Coord r = 0 := by
    intro r hr
    change algebraMap (componentBase I.ideal D.right) D.rightGroup.Coord
      (componentQuotient I.ideal D.right r) = 0
    have hq : componentQuotient I.ideal D.right r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [hq, map_zero]
  have hpull := ker_rightProjection_eq_smul (I.ideal D.right) f g hJ
    (AE3RepresentedComponentPiClosure.quotientRestrictRight_surjective
      O π hπ R₀ R M₀ G Chart I h D.left D.right D.fullOverlap)
    (D.ker_restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
  ext x
  have hsmul := algEquiv_mem_ideal_smul_top_iff E (I.ideal D.right) x
  rw [← hsmul, ← hpull]
  rfl

/-- Both canonical represented chart comparisons are bijective.  This is the
Milnor-patching input expected by native tensor descent. -/
theorem nativeCoordinateComparisons_bijective :
    Function.Bijective
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.left) ∧
      Function.Bijective
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.right) := by
  constructor
  · change Function.Bijective
      (quotientComparison (I.ideal D.left)
        (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h))
    exact quotientComparison_bijective (I.ideal D.left)
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h)
      (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
      (D.ker_evaluateLeftData O π hπ R₀ R M₀ G Chart I h)
  · change Function.Bijective
      (quotientComparison (I.ideal D.right)
        (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h))
    exact quotientComparison_bijective (I.ideal D.right)
      (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h)
      (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
      (D.ker_evaluateRightData O π hπ R₀ R M₀ G Chart I h)

/-! ## Lifting principal-cover elements from the quotient charts -/

/-- A canonical chosen lift of a left-chart coordinate to the represented
equalizer, using the proved surjectivity of left evaluation. -/
noncomputable def liftLeftCoordinate (b : D.leftGroup.Coord) :
    D.coordinateEqualizer :=
  Function.surjInv
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h) b

@[simp]
theorem evaluateLeft_liftLeftCoordinate (b : D.leftGroup.Coord) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
        (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) = b :=
  Function.surjInv_eq
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h) b

/-- A canonical chosen lift of a right-chart coordinate. -/
noncomputable def liftRightCoordinate (b : D.rightGroup.Coord) :
    D.coordinateEqualizer :=
  Function.surjInv
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h) b

@[simp]
theorem evaluateRight_liftRightCoordinate (b : D.rightGroup.Coord) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h
        (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) = b :=
  Function.surjInv_eq
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h) b

/-- Left evaluation as an honest global-base algebra homomorphism, using the
installed composite `R`-algebra structure on the native quotient chart. -/
noncomputable def evaluateLeftAlgHom :
    D.coordinateEqualizer →ₐ[R] D.leftGroup.Coord where
  toRingHom :=
    (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentQuotient I.ideal D.left)
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h) r

/-- Right evaluation as a global-base algebra homomorphism. -/
noncomputable def evaluateRightAlgHom :
    D.coordinateEqualizer →ₐ[R] D.rightGroup.Coord where
  toRingHom :=
    (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentQuotient I.ideal D.right)
      (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h) r

/-- Localizing the actual left evaluation at any chosen lifted chart element
is automatically surjective. -/
theorem localizedEvaluateLeft_surjective (b : D.leftGroup.Coord) :
    Function.Surjective
      (Localization.awayMapₐ
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_surjective_of_surjective
    (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)

/-- Power-annihilation of the actual left evaluation kernel is exactly the
additional algebraic input making its localized map bijective. -/
theorem localizedEvaluateLeft_bijective_of_kernelPower
    (b : D.leftGroup.Coord)
    (hker : ∀ x : D.coordinateEqualizer,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
        ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n * x = 0) :
    Function.Bijective
      (Localization.awayMapₐ
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_bijective_of_surjective_of_kernel_power
    (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) hker

/-- Right-chart version of automatic localized surjectivity. -/
theorem localizedEvaluateRight_surjective (b : D.rightGroup.Coord) :
    Function.Surjective
      (Localization.awayMapₐ
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_surjective_of_surjective
    (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)

/-- Right evaluation becomes an isomorphism after localization under the
corresponding concrete kernel-power condition. -/
theorem localizedEvaluateRight_bijective_of_kernelPower
    (b : D.rightGroup.Coord)
    (hker : ∀ x : D.coordinateEqualizer,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
        ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n * x = 0) :
    Function.Bijective
      (Localization.awayMapₐ
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_bijective_of_surjective_of_kernel_power
    (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) hker

/-- The combined family of chosen lifts of two chartwise principal-element
families. -/
noncomputable def liftedChartCoverElement
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord) :
    Left ⊕ Right → D.coordinateEqualizer :=
  Sum.elim
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h ∘ leftElement)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h ∘ rightElement)

/-- Principal elements covering each quotient chart lift to elements which
generate the unit ideal of the actual global equalizer.  This proves the
covering part of principal-cover gluing; localized chart recovery is a
separate condition. -/
theorem liftedChartCoverElement_span_eq_top
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (hleft : Ideal.span (Set.range leftElement) = ⊤)
    (hright : Ideal.span (Set.range rightElement) = ⊤) :
    Ideal.span (Set.range
      (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        leftElement rightElement)) = ⊤ := by
  let f := (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h).toRingHom
  let g := (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h).toRingHom
  have hker : RingHom.ker f ⊓ RingHom.ker g = ⊥ := by
    ext x
    constructor
    · intro hx
      have hxleft : x.1.1 = 0 := hx.1
      have hxright : x.1.2 = 0 := hx.2
      change x = 0
      apply Subtype.ext
      exact Prod.ext hxleft hxright
    · intro hx
      change x = 0 at hx
      subst x
      exact ⟨rfl, rfl⟩
  exact span_sum_lifts_eq_top f g
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
    leftElement rightElement
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h ∘ leftElement)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h ∘ rightElement)
    (fun i ↦ D.evaluateLeft_liftLeftCoordinate
      O π hπ R₀ R M₀ G Chart I h (leftElement i))
    (fun i ↦ D.evaluateRight_liftRightCoordinate
      O π hπ R₀ R M₀ G Chart I h (rightElement i))
    hleft hright hker

/-- In particular, the principal elements of actual root/big-cell covers of
the two native quotient charts lift to a unit-ideal family upstairs. -/
theorem liftedRootBigCellCoverElements_span_eq_top
    {p₁ s₁ p₂ s₂ : ℕ}
    {n₁ n₂ : Type u}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂) :
    Ideal.span (Set.range
      (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement)) = ⊤ :=
  D.liftedChartCoverElement_span_eq_top O π hπ R₀ R M₀ G Chart I h
    cover₁.coverElement cover₂.coverElement
    cover₁.cover_span_eq_top cover₂.cover_span_eq_top

/-- Glue two chart-root coordinate maps with a common target along the actual
equalizer evaluations.  Ring-theoretically the map is either composite; the
displayed equality is precisely the overlap compatibility asserting that the
two constructions agree. -/
noncomputable def coordinateMapOfCompatibleCharts
    {T : Type u} [CommRing T] [Algebra R T]
    (leftMap : D.leftGroup.Coord →+* T)
    (rightMap : D.rightGroup.Coord →+* T)
    (hleftBase : ∀ r : R,
      leftMap (algebraMap R D.leftGroup.Coord r) = algebraMap R T r)
    (_hrightBase : ∀ r : R,
      rightMap (algebraMap R D.rightGroup.Coord r) = algebraMap R T r)
    (_compatible : leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    D.coordinateEqualizer →ₐ[R] T where
  toRingHom := leftMap.comp
    (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r := by
    change leftMap
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (algebraMap R D.coordinateEqualizer r)) = algebraMap R T r
    rw [(D.evaluateLeftAlgHom
      O π hπ R₀ R M₀ G Chart I h).commutes]
    exact hleftBase r

theorem coordinateMapOfCompatibleCharts_eq_left
    {T : Type u} [CommRing T] [Algebra R T]
    (leftMap : D.leftGroup.Coord →+* T)
    (rightMap : D.rightGroup.Coord →+* T)
    (hleftBase : ∀ r : R,
      leftMap (algebraMap R D.leftGroup.Coord r) = algebraMap R T r)
    (hrightBase : ∀ r : R,
      rightMap (algebraMap R D.rightGroup.Coord r) = algebraMap R T r)
    (compatible : leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    (D.coordinateMapOfCompatibleCharts O π hπ R₀ R M₀ G Chart I h
      leftMap rightMap hleftBase hrightBase compatible).toRingHom =
      leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom :=
  rfl

theorem coordinateMapOfCompatibleCharts_eq_right
    {T : Type u} [CommRing T] [Algebra R T]
    (leftMap : D.leftGroup.Coord →+* T)
    (rightMap : D.rightGroup.Coord →+* T)
    (hleftBase : ∀ r : R,
      leftMap (algebraMap R D.leftGroup.Coord r) = algebraMap R T r)
    (hrightBase : ∀ r : R,
      rightMap (algebraMap R D.rightGroup.Coord r) = algebraMap R T r)
    (compatible : leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    (D.coordinateMapOfCompatibleCharts O π hπ R₀ R M₀ G Chart I h
      leftMap rightMap hleftBase hrightBase compatible).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom :=
  compatible

/-- The global root/big-cell coordinate map constructed from the two actual
native chart maps and ring maps comparing their root-built domains with one
common global root-built domain.  The two displayed base equalities say the
comparison maps respect the quotient-base maps; `compatible` is the concrete
equality on the represented equalizer. -/
noncomputable def rootCoordinateMapOfCompatibleChartCovers
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord := by
  apply D.coordinateMapOfCompatibleCharts O π hπ R₀ R M₀ G Chart I h
    (compare₁.comp cover₁.coordinateMap.toRingHom)
    (compare₂.comp cover₂.coordinateMap.toRingHom) _ _ compatible
  · intro r
    change compare₁
      (cover₁.coordinateMap (algebraMap R D.leftGroup.Coord r)) = _
    change compare₁
      (cover₁.coordinateMap
        (algebraMap (componentBase I.ideal D.left) D.leftGroup.Coord
          (componentQuotient I.ideal D.left r))) = _
    rw [cover₁.coordinateMap.commutes]
    exact hbase₁ r
  · intro r
    change compare₂
      (cover₂.coordinateMap (algebraMap R D.rightGroup.Coord r)) = _
    change compare₂
      (cover₂.coordinateMap
        (algebraMap (componentBase I.ideal D.right) D.rightGroup.Coord
          (componentQuotient I.ideal D.right r))) = _
    rw [cover₂.coordinateMap.commutes]
    exact hbase₂ r

/-- Assemble a root/big-cell principal cover of the actual equalizer from
the two lifted chart covers once the concrete global coordinate map is known
to be bijective on those precise principal localizations.  The preceding
theorem supplies the unit-ideal field, so `localized` is the only genuinely
geometric compatibility still required. -/
noncomputable def rootBigCellPrincipalCoverOfLiftedChartCovers
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localized : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Bijective
        (Localization.awayMapₐ coordinateMap
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i))) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell where
  coordinateMap := coordinateMap
  torus_smooth := torus_smooth
  Cover := cover₁.Cover ⊕ cover₂.Cover
  coverElement := D.liftedChartCoverElement
    O π hπ R₀ R M₀ G Chart I h cover₁.coverElement cover₂.coverElement
  cover_span_eq_top := D.liftedRootBigCellCoverElements_span_eq_top
    O π hπ R₀ R M₀ G Chart I h
    root₁ root₂ bigCell₁ bigCell₂ cover₁ cover₂
  localizedBigCell_bijective := localized

/-- Surjectivity of a coordinate map is derived from surjectivity on the
principal localizations belonging to the actual lifted two-chart cover.  No
finite-generation hypothesis is required. -/
theorem coordinateMap_surjective_of_lifted_localizations
    {T : Type u} [CommRing T] [Algebra R T]
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (hleft : Ideal.span (Set.range leftElement) = ⊤)
    (hright : Ideal.span (Set.range rightElement) = ⊤)
    (coordinateMap : D.coordinateEqualizer →ₐ[R] T)
    (hlocal : ∀ i : Left ⊕ Right, Function.Surjective
      (Localization.awayMapₐ coordinateMap
        (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
          leftElement rightElement i))) :
    Function.Surjective coordinateMap := by
  apply surjective_of_awayMap_surjective_of_span_eq_top
    coordinateMap.toRingHom
    (Set.range (D.liftedChartCoverElement
      O π hπ R₀ R M₀ G Chart I h leftElement rightElement))
    (D.liftedChartCoverElement_span_eq_top
      O π hπ R₀ R M₀ G Chart I h
      leftElement rightElement hleft hright)
  rintro ⟨_, i, rfl⟩
  exact hlocal i

/-- Algebraic discharge of all localized-map bijectivity fields when the
global coordinate map itself is surjective.  Surjectivity persists under
localization automatically; the only per-principal-open inputs are the
explicit power-annihilation statements for its kernel. -/
noncomputable def rootBigCellPrincipalCoverOfKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (coordinateMap_surjective : Function.Surjective coordinateMap)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (kernelPower : ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer), coordinateMap x = 0 →
      ∃ n, (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfLiftedChartCovers
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ coordinateMap torus_smooth
    (fun i ↦ awayMap_bijective_of_surjective_of_kernel_power
      coordinateMap.toRingHom coordinateMap_surjective
      (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i)
      (kernelPower i))

/-- Version of the kernel-power constructor in which global surjectivity is
itself derived from surjectivity on the actual lifted principal cover.  Thus
the localized inputs are split into their automatic/compositional
surjectivity part and the genuinely new kernel-annihilation part. -/
noncomputable def rootBigCellPrincipalCoverOfLocalizedSurjectiveOfKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localizedSurjective : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Surjective
        (Localization.awayMapₐ coordinateMap
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i)))
    (kernelPower : ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer), coordinateMap x = 0 →
      ∃ n, (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfKernelPower
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ coordinateMap
    (D.coordinateMap_surjective_of_lifted_localizations
      O π hπ R₀ R M₀ G Chart I h
      cover₁.coverElement cover₂.coverElement
      cover₁.cover_span_eq_top cover₂.cover_span_eq_top
      coordinateMap localizedSurjective)
    torus_smooth kernelPower

/-- Final root-data gluing constructor.  The global coordinate map is no
longer an input: it is the common composite of the two actual chart root maps
constructed by `rootCoordinateMapOfCompatibleChartCovers`.  After the two
concrete domain comparisons and their equality on the equalizer, only the
away-map bijectivities at the lifted chart elements remain. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMaps
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localized : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Bijective
        (Localization.awayMapₐ
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible)
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i))) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfLiftedChartCovers
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂
    (D.rootCoordinateMapOfCompatibleChartCovers
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible)
    torus_smooth localized

/-- The exact closed-cover separation condition needed for uniqueness on the
tensor square.  It is strictly narrower than flatness of the whole coordinate
algebra. -/
abbrev TensorSquareCoverSeparated : Prop :=
  (I.ideal D.left •
      (⊤ : Submodule R (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))) ⊓
    (I.ideal D.right •
      (⊤ : Submodule R (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))) = ⊥

/-- Flatness of the actual global coordinate algebra implies the exact
tensor-square separation statement.  This internal lemma isolates the
module-theoretic step used by the standard geometric criteria below. -/
private theorem tensorSquareCoverSeparated_of_flat
    (hflat : Module.Flat R D.coordinateEqualizer) :
    D.TensorSquareCoverSeparated O π hπ R₀ R M₀ G Chart I h := by
  let E := D.coordinateEqualizer
  let M := E ⊗[R] E
  letI : Module.Flat R E := hflat
  haveI : Module.Flat R M := inferInstance
  apply le_antisymm
  · intro z hz
    change z = 0
    apply TwoIdealQuotientEqualizer.flatComponentPair_injective
      (I.ideal D.left) (I.ideal D.right) M
      (I.selected_inf_eq_bot D.left D.right D.exhaustive)
    rw [TwoIdealQuotientEqualizer.flatComponentPair_apply,
      TwoIdealQuotientEqualizer.flatComponentPair_apply]
    apply Prod.ext
    · have hzleft : z ∈ I.ideal D.left • (⊤ : Submodule R M) := hz.1
      rw [← LinearMap.ker_tensorProductMk] at hzleft
      simpa using! hzleft
    · have hzright : z ∈ I.ideal D.right • (⊤ : Submodule R M) := hz.2
      rw [← LinearMap.ker_tensorProductMk] at hzright
      simpa using! hzright
  · exact bot_le

/-- Projectivity of the actual global coordinate module is a standard
sufficient criterion for tensor-square cover separation. -/
theorem tensorSquareCoverSeparated_of_projective
    [Module.Projective R D.coordinateEqualizer] :
    D.TensorSquareCoverSeparated O π hπ R₀ R M₀ G Chart I h := by
  exact D.tensorSquareCoverSeparated_of_flat O π hπ R₀ R M₀ G Chart I h
    Module.Flat.of_projective

/-- Smoothness of the actual global coordinate algebra is a standard
geometric sufficient criterion for tensor-square cover separation. -/
theorem tensorSquareCoverSeparated_of_smooth
    (hsmooth : Algebra.Smooth R D.coordinateEqualizer) :
    D.TensorSquareCoverSeparated O π hπ R₀ R M₀ G Chart I h := by
  letI : Algebra.Smooth R D.coordinateEqualizer := hsmooth
  exact D.tensorSquareCoverSeparated_of_flat O π hπ R₀ R M₀ G Chart I h
    (Algebra.Smooth.flat R D.coordinateEqualizer)

/-- An actual root/big-cell principal-open cover of the global equalizer
implies tensor-square separation.  Unlike a chartwise smoothness field, this
uses the existing Zariski-local smoothness theorem on the concrete algebra. -/
theorem tensorSquareCoverSeparated_of_rootBigCellPrincipalCover
    {p s : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p s R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    [Algebra.FinitePresentation R D.coordinateEqualizer]
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) :
    D.TensorSquareCoverSeparated O π hπ R₀ R M₀ G Chart I h := by
  exact D.tensorSquareCoverSeparated_of_smooth O π hπ R₀ R M₀ G Chart I h
    cover.smooth

/-- Tensor evaluations are jointly injective from the exact tensor-square
closed-cover separation condition.  No flatness instance is used. -/
theorem tensorEvaluationsJointlyInjective_of_coverSeparated
    (hsep : D.TensorSquareCoverSeparated O π hπ R₀ R M₀ G Chart I h) :
    CrossBaseTensorDescent.TensorEvaluationsJointlyInjective
      (chartBase O π hπ R₀ R M₀ G Chart I h D)
      (chartCoord O π hπ R₀ R M₀ G Chart I h D)
      D.coordinateEqualizer
      (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
      (chartEvaluation O π hπ R₀ R M₀ G Chart I h D) := by
  obtain ⟨hleftCoord, hrightCoord⟩ :=
    D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
  have hleftTensor := nativeTensorComparison_bijective_of_coordinate_bijective
    O π hπ R₀ R M₀ G Chart I h D Side.left hleftCoord
  have hrightTensor := nativeTensorComparison_bijective_of_coordinate_bijective
    O π hπ R₀ R M₀ G Chart I h D Side.right hrightCoord
  intro z w hzw
  apply sub_eq_zero.mp
  have hleft : z - w ∈ I.ideal D.left •
      (⊤ : Submodule R (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)) := by
    rw [← LinearMap.ker_tensorProductMk]
    apply hleftTensor.injective
    have hunit (x : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
        (TensorProduct.mk R (componentBase I.ideal D.left)
          (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) 1) x =
          (1 : componentBase I.ideal D.left) ⊗ₜ[R] x := rfl
    rw [map_zero, map_sub, map_sub, hunit, hunit,
      nativeTensorComparison_one_tmul,
      nativeTensorComparison_one_tmul, hzw Side.left, sub_self]
  have hright : z - w ∈ I.ideal D.right •
      (⊤ : Submodule R (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)) := by
    rw [← LinearMap.ker_tensorProductMk]
    apply hrightTensor.injective
    have hunit (x : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
        (TensorProduct.mk R (componentBase I.ideal D.right)
          (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) 1) x =
          (1 : componentBase I.ideal D.right) ⊗ₜ[R] x := rfl
    rw [map_zero, map_sub, map_sub, hunit, hunit,
      nativeTensorComparison_one_tmul,
      nativeTensorComparison_one_tmul, hzw Side.right, sub_self]
  have hinter : z - w ∈
      (I.ideal D.left •
        (⊤ : Submodule R (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))) ⊓
      (I.ideal D.right •
        (⊤ : Submodule R (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))) :=
    ⟨hleft, hright⟩
  rw [hsep] at hinter
  exact hinter

/-- Range plus tensor-square closed-cover separation gives full native tensor
effectivity without assuming global flatness. -/
theorem tensorEffectivity_of_coverSeparated
    (hsep : D.TensorSquareCoverSeparated O π hπ R₀ R M₀ G Chart I h)
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D :=
  CrossBaseTensorDescent.effectivity_of_inRange_of_jointlyInjective
    (chartBase O π hπ R₀ R M₀ G Chart I h D)
    (chartCoord O π hπ R₀ R M₀ G Chart I h D)
    D.coordinateEqualizer
    (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
    (chartEvaluation O π hπ R₀ R M₀ G Chart I h D)
    (chartComul O π hπ R₀ R M₀ G Chart I h D)
    hrange
    (D.tensorEvaluationsJointlyInjective_of_coverSeparated
      O π hπ R₀ R M₀ G Chart I h hsep)

/-- Projectivity is a standard sufficient criterion for the preceding exact
cover-separation theorem. -/
theorem tensorEffectivity_of_projective
    [Module.Projective R D.coordinateEqualizer]
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D :=
  D.tensorEffectivity_of_coverSeparated O π hπ R₀ R M₀ G Chart I h
    (D.tensorSquareCoverSeparated_of_projective
      O π hπ R₀ R M₀ G Chart I h) hrange

/-- Smoothness of the actual global coordinate algebra supplies the
tensor-square uniqueness needed for effectivity. -/
theorem tensorEffectivity_of_smooth
    (hsmooth : Algebra.Smooth R D.coordinateEqualizer)
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D :=
  D.tensorEffectivity_of_coverSeparated O π hπ R₀ R M₀ G Chart I h
    (D.tensorSquareCoverSeparated_of_smooth
      O π hπ R₀ R M₀ G Chart I h hsmooth) hrange

/-- A root-built principal-open cover of the actual global equalizer gives
tensor effectivity once the already-separated range statement is known. -/
theorem tensorEffectivity_of_rootBigCellPrincipalCover
    {p s : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p s R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    [Algebra.FinitePresentation R D.coordinateEqualizer]
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell)
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D :=
  D.tensorEffectivity_of_coverSeparated O π hπ R₀ R M₀ G Chart I h
    (D.tensorSquareCoverSeparated_of_rootBigCellPrincipalCover
      O π hπ R₀ R M₀ G Chart I h rootData bigCell cover) hrange

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram
  O π hπ R₀ R M₀ G Chart I h)

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra
  overlapCoordRAlgebra leftCoordScalarTower rightCoordScalarTower
  overlapCoordScalarTower

/- The reduced-path constructed left restriction, viewed over the global base. -/
noncomputable def restrictLeftAlgHom :
    D.leftGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictLeft O π hπ R₀ R M₀ G Chart I h
  commutes' r := by
    exact ScalarExtensionAlgHom.commutes
      (componentToOverlapLeft I.ideal D.left D.right).toRingHom
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h D.left D.right)
      (componentQuotient I.ideal D.left r)

/- The reduced-path constructed right restriction, viewed over the global base. -/
noncomputable def restrictRightAlgHom :
    D.rightGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictRight O π hπ R₀ R M₀ G Chart I h
  commutes' r := by
    exact ScalarExtensionAlgHom.commutes
      (componentToOverlapRight I.ideal D.left D.right).toRingHom
      (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.reducedOverlap D.thickening)
      (componentQuotient I.ideal D.right r)

/- The reduced-path represented coordinate equalizer is the algebraic pullback
used by Milnor patching. -/
noncomputable def coordinateEqualizerEquivPullback :
    D.coordinateEqualizer ≃ₐ[R]
      Pullback
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/- The reduced-path constructed left restriction becomes an equivalence after
base change to the overlap. -/
theorem restrictLeft_baseChange_bijective :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
    Function.Bijective
      ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h D.left D.right).baseChange
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h D.left D.right
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData C D.left D.right)
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal D.left) (OverlapRing R Chart I D.left D.right) e

/- The reduced-path constructed right restriction likewise becomes an
equivalence after base change to the overlap, using reduced equality plus the
named nilpotent-thickening recovery theorem. -/
theorem restrictRight_baseChange_bijective :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I D.left D.right
    Function.Bijective
      ((quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
          D.left D.right D.reducedOverlap D.thickening).baseChange
        (componentToOverlapRight I.ideal D.left D.right).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h D.left D.right
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I D.left D.right
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData C D.left D.right)
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A :=
    representedFullOverlapEquality_ofReduced O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.reducedOverlap D.thickening
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I D.left D.right]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A).toAffineGroup.Coord :=
    AlgEquiv.cast
      (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord) heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal D.right) (OverlapRing R Chart I D.left D.right) (e.trans cast)

/- The right restriction kernel is generated by the left component ideal on
the reduced-overlap route. -/
theorem ker_restrictRightAlgHom :
    LinearMap.ker
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
      I.ideal D.left • (⊤ : Submodule R D.rightGroup.Coord) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I D.left D.right
  let composite : componentBase I.ideal D.right →+* D.overlapGroup.Coord :=
    (algebraMap (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord).comp
      (algebraMap (componentBase I.ideal D.right)
        (OverlapRing R Chart I D.left D.right))
  letI : Algebra (componentBase I.ideal D.right) D.overlapGroup.Coord :=
    composite.toAlgebra
  letI : IsScalarTower (componentBase I.ideal D.right)
      (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
    D.left D.right D.reducedOverlap D.thickening
  have hk := ker_scalarExtensionLinear_eq_smul_of_baseChange_injective
    (e := e)
    (componentToOverlapRight_surjective I.ideal D.left D.right)
    (D.restrictRight_baseChange_bijective O π hπ R₀ R M₀ G Chart I h).injective
  calc
    LinearMap.ker
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
        (LinearMap.ker
          (scalarExtensionLinear
            (algebraMap (componentBase I.ideal D.right)
              (OverlapRing R Chart I D.left D.right)) e rfl)).restrictScalars R := by
          ext x
          rfl
    _ = (RingHom.ker
          (algebraMap (componentBase I.ideal D.right)
            (OverlapRing R Chart I D.left D.right)) •
          (⊤ : Submodule (componentBase I.ideal D.right) D.rightGroup.Coord)).restrictScalars R :=
      congrArg (Submodule.restrictScalars R) hk
    _ = I.ideal D.left • (⊤ : Submodule R D.rightGroup.Coord) := by
      exact quotientFactorKernel_smul
        (I.ideal D.left) (I.ideal D.right) D.rightGroup.Coord

/- The left restriction kernel is generated by the right component ideal on
the reduced-overlap route. -/
theorem ker_restrictLeftAlgHom :
    LinearMap.ker
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
      I.ideal D.right • (⊤ : Submodule R D.leftGroup.Coord) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  let composite : componentBase I.ideal D.left →+* D.overlapGroup.Coord :=
    (algebraMap (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord).comp
      (algebraMap (componentBase I.ideal D.left)
        (OverlapRing R Chart I D.left D.right))
  letI : Algebra (componentBase I.ideal D.left) D.overlapGroup.Coord :=
    composite.toAlgebra
  letI : IsScalarTower (componentBase I.ideal D.left)
      (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
    D.left D.right
  have hk := ker_scalarExtensionLinear_eq_smul_of_baseChange_injective
    (e := e)
    (componentToOverlapLeft_surjective I.ideal D.left D.right)
    (D.restrictLeft_baseChange_bijective O π hπ R₀ R M₀ G Chart I h).injective
  calc
    LinearMap.ker
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap =
        (LinearMap.ker
          (scalarExtensionLinear
            (algebraMap (componentBase I.ideal D.left)
              (OverlapRing R Chart I D.left D.right)) e rfl)).restrictScalars R := by
          ext x
          rfl
    _ = (RingHom.ker
          (algebraMap (componentBase I.ideal D.left)
            (OverlapRing R Chart I D.left D.right)) •
          (⊤ : Submodule (componentBase I.ideal D.left) D.leftGroup.Coord)).restrictScalars R :=
      congrArg (Submodule.restrictScalars R) hk
    _ = I.ideal D.right • (⊤ : Submodule R D.leftGroup.Coord) := by
      exact quotientFactorKernel_smul_left
        (I.ideal D.left) (I.ideal D.right) D.leftGroup.Coord

/- Left evaluation of the reduced-path represented coordinate equalizer is
surjective. -/
theorem evaluateLeftData_surjective :
    Function.Surjective
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h) := by
  intro b
  obtain ⟨c, hc⟩ := quotientRestrictRightOfReduced_surjective
    O π hπ R₀ R M₀ G Chart I h
    D.left D.right D.reducedOverlap D.thickening
    (D.restrictLeft O π hπ R₀ R M₀ G Chart I h b)
  exact ⟨⟨(b, c), hc.symm⟩, rfl⟩

/- Right evaluation is surjective by the symmetric lifting argument. -/
theorem evaluateRightData_surjective :
    Function.Surjective
      (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h) := by
  intro c
  obtain ⟨b, hb⟩ := quotientRestrictLeft_surjective
    O π hπ R₀ R M₀ G Chart I h
    D.left D.right
    (D.restrictRight O π hπ R₀ R M₀ G Chart I h c)
  exact ⟨⟨(b, c), hb⟩, rfl⟩

/- The left evaluation kernel is the left chart ideal times the reduced-path
equalizer. -/
theorem ker_evaluateLeftData :
    LinearMap.ker
        (scalarExtensionLinear (componentQuotient I.ideal D.left)
          (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h) rfl) =
      I.ideal D.left • (⊤ : Submodule R D.coordinateEqualizer) := by
  let f := D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
  let g := D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
  let E := D.coordinateEqualizerEquivPullback O π hπ R₀ R M₀ G Chart I h
  have hI : ∀ r ∈ I.ideal D.left, algebraMap R D.leftGroup.Coord r = 0 := by
    intro r hr
    change algebraMap (componentBase I.ideal D.left) D.leftGroup.Coord
      (componentQuotient I.ideal D.left r) = 0
    have hq : componentQuotient I.ideal D.left r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [hq, map_zero]
  have hpull := ker_leftProjection_eq_smul (I.ideal D.left) f g hI
    (quotientRestrictLeft_surjective
      O π hπ R₀ R M₀ G Chart I h D.left D.right)
    (D.ker_restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h)
  ext x
  have hsmul := algEquiv_mem_ideal_smul_top_iff E (I.ideal D.left) x
  rw [← hsmul, ← hpull]
  rfl

/- The right evaluation kernel is the right chart ideal times the reduced-path
equalizer. -/
theorem ker_evaluateRightData :
    LinearMap.ker
        (scalarExtensionLinear (componentQuotient I.ideal D.right)
          (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h) rfl) =
      I.ideal D.right • (⊤ : Submodule R D.coordinateEqualizer) := by
  let f := D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
  let g := D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
  let E := D.coordinateEqualizerEquivPullback O π hπ R₀ R M₀ G Chart I h
  have hJ : ∀ r ∈ I.ideal D.right, algebraMap R D.rightGroup.Coord r = 0 := by
    intro r hr
    change algebraMap (componentBase I.ideal D.right) D.rightGroup.Coord
      (componentQuotient I.ideal D.right r) = 0
    have hq : componentQuotient I.ideal D.right r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [hq, map_zero]
  have hpull := ker_rightProjection_eq_smul (I.ideal D.right) f g hJ
    (quotientRestrictRightOfReduced_surjective
      O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.reducedOverlap D.thickening)
    (D.ker_restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
  ext x
  have hsmul := algEquiv_mem_ideal_smul_top_iff E (I.ideal D.right) x
  rw [← hsmul, ← hpull]
  rfl

/- Both canonical reduced-path represented chart comparisons are bijective.
This is the Milnor-patching input expected by native tensor descent. -/
theorem nativeCoordinateComparisons_bijective :
    Function.Bijective
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.left) ∧
      Function.Bijective
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.right) := by
  constructor
  · change Function.Bijective
      (quotientComparison (I.ideal D.left)
        (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h))
    exact quotientComparison_bijective (I.ideal D.left)
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h)
      (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
      (D.ker_evaluateLeftData O π hπ R₀ R M₀ G Chart I h)
  · change Function.Bijective
      (quotientComparison (I.ideal D.right)
        (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h))
    exact quotientComparison_bijective (I.ideal D.right)
      (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h)
      (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
      (D.ker_evaluateRightData O π hπ R₀ R M₀ G Chart I h)

/-! ## Reduced lifting of principal-cover elements -/

/- A canonical chosen lift of a reduced left-chart coordinate to the
source-ordered reduced equalizer. -/
noncomputable def liftLeftCoordinate (b : D.leftGroup.Coord) :
    D.coordinateEqualizer :=
  Function.surjInv
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h) b

@[simp]
theorem evaluateLeft_liftLeftCoordinate (b : D.leftGroup.Coord) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
        (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) = b :=
  Function.surjInv_eq
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h) b

/- A canonical chosen lift of a reduced right-chart coordinate. -/
noncomputable def liftRightCoordinate (b : D.rightGroup.Coord) :
    D.coordinateEqualizer :=
  Function.surjInv
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h) b

@[simp]
theorem evaluateRight_liftRightCoordinate (b : D.rightGroup.Coord) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h
        (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) = b :=
  Function.surjInv_eq
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h) b

/- A left-chart coordinate whose overlap restriction is zero has a canonical
lift with zero right coordinate.  This avoids the arbitrary `surjInv` choice
when the source principal element is known to vanish on the overlap. -/
noncomputable def liftLeftCoordinateWithRightZero
    (b : D.leftGroup.Coord)
    (hzero : D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    D.coordinateEqualizer :=
  ⟨(b, 0), by
    change
      D.restrictLeft O π hπ R₀ R M₀ G Chart I h b =
        D.restrictRight O π hπ R₀ R M₀ G Chart I h (0 : D.rightGroup.Coord)
    rw [map_zero]
    simpa [restrictLeftAlgHom] using! hzero⟩

@[simp]
theorem evaluateLeft_liftLeftCoordinateWithRightZero
    (b : D.leftGroup.Coord)
    (hzero : D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
        (D.liftLeftCoordinateWithRightZero O π hπ R₀ R M₀ G Chart I h
          b hzero) = b :=
  rfl

@[simp]
theorem evaluateRight_liftLeftCoordinateWithRightZero
    (b : D.leftGroup.Coord)
    (hzero : D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h
        (D.liftLeftCoordinateWithRightZero O π hπ R₀ R M₀ G Chart I h
          b hzero) = 0 :=
  rfl

/- Symmetric zero-left lift of a right-chart coordinate with zero overlap
restriction. -/
noncomputable def liftRightCoordinateWithLeftZero
    (b : D.rightGroup.Coord)
    (hzero : D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    D.coordinateEqualizer :=
  ⟨(0, b), by
    change
      D.restrictLeft O π hπ R₀ R M₀ G Chart I h (0 : D.leftGroup.Coord) =
        D.restrictRight O π hπ R₀ R M₀ G Chart I h b
    rw [map_zero]
    simpa [restrictRightAlgHom] using! hzero.symm⟩

@[simp]
theorem evaluateLeft_liftRightCoordinateWithLeftZero
    (b : D.rightGroup.Coord)
    (hzero : D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
        (D.liftRightCoordinateWithLeftZero O π hπ R₀ R M₀ G Chart I h
          b hzero) = 0 :=
  rfl

@[simp]
theorem evaluateRight_liftRightCoordinateWithLeftZero
    (b : D.rightGroup.Coord)
    (hzero : D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h
        (D.liftRightCoordinateWithLeftZero O π hπ R₀ R M₀ G Chart I h
          b hzero) = b :=
  rfl

/- Reduced left evaluation as an honest global-base algebra homomorphism. -/
noncomputable def evaluateLeftAlgHom :
    D.coordinateEqualizer →ₐ[R] D.leftGroup.Coord where
  toRingHom :=
    (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentQuotient I.ideal D.left)
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h) r

/- Reduced right evaluation as a global-base algebra homomorphism. -/
noncomputable def evaluateRightAlgHom :
    D.coordinateEqualizer →ₐ[R] D.rightGroup.Coord where
  toRingHom :=
    (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentQuotient I.ideal D.right)
      (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h) r

/- Localizing the reduced left evaluation at any chosen lifted chart element
is automatically surjective. -/
theorem localizedEvaluateLeft_surjective (b : D.leftGroup.Coord) :
    Function.Surjective
      (Localization.awayMapₐ
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_surjective_of_surjective
    (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)

/- Power-annihilation of the reduced left evaluation kernel is exactly the
additional algebraic input making its localized map bijective. -/
theorem localizedEvaluateLeft_bijective_of_kernelPower
    (b : D.leftGroup.Coord)
    (hker : ∀ x : D.coordinateEqualizer,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
        ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n * x = 0) :
    Function.Bijective
      (Localization.awayMapₐ
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_bijective_of_surjective_of_kernel_power
    (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) hker

/- Reduced right-chart version of automatic localized surjectivity. -/
theorem localizedEvaluateRight_surjective (b : D.rightGroup.Coord) :
    Function.Surjective
      (Localization.awayMapₐ
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_surjective_of_surjective
    (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)

/- The reduced right evaluation becomes an isomorphism after localization
under the corresponding concrete kernel-power condition. -/
theorem localizedEvaluateRight_bijective_of_kernelPower
    (b : D.rightGroup.Coord)
    (hker : ∀ x : D.coordinateEqualizer,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
        ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n * x = 0) :
    Function.Bijective
      (Localization.awayMapₐ
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
        (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)) :=
  awayMap_bijective_of_surjective_of_kernel_power
    (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) hker

/- A zero-right lift kills the left-evaluation kernel after one
multiplication. -/
theorem evaluateLeft_kernelPower_of_liftLeftCoordinateWithRightZero
    (b : D.leftGroup.Coord)
    (hzero : D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    ∀ x : D.coordinateEqualizer,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftLeftCoordinateWithRightZero
          O π hπ R₀ R M₀ G Chart I h b hzero) ^ n * x = 0 := by
  intro x hx
  refine ⟨1, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · have hxleft : x.1.1 = 0 := by
      simpa [evaluateLeftAlgHom] using! hx
    simp [liftLeftCoordinateWithRightZero, pow_one, hxleft]
  · simp [liftLeftCoordinateWithRightZero, pow_one]

/- A zero-left lift kills the right-evaluation kernel after one
multiplication. -/
theorem evaluateRight_kernelPower_of_liftRightCoordinateWithLeftZero
    (b : D.rightGroup.Coord)
    (hzero : D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h b = 0) :
    ∀ x : D.coordinateEqualizer,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftRightCoordinateWithLeftZero
          O π hπ R₀ R M₀ G Chart I h b hzero) ^ n * x = 0 := by
  intro x hx
  refine ⟨1, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · simp [liftRightCoordinateWithLeftZero, pow_one]
  · have hxright : x.1.2 = 0 := by
      simpa [evaluateRightAlgHom] using! hx
    simp [liftRightCoordinateWithLeftZero, pow_one, hxright]

/- Evaluation-kernel power annihilation on the left chart follows from the
computed left-evaluation kernel and scalar power-annihilation of the left
component ideal inside the reduced equalizer. -/
theorem evaluateLeft_kernelPower_of_componentIdeal_pow_torsion_of_lift
    (a : D.coordinateEqualizer)
    (hI : ∀ r ∈ I.ideal D.left,
      ∃ n, a ^ n * algebraMap R D.coordinateEqualizer r = 0) :
    ∀ x : D.coordinateEqualizer,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, a ^ n * x = 0 := by
  intro x hx
  have hxmem :
      x ∈ LinearMap.ker
        (scalarExtensionLinear (componentQuotient I.ideal D.left)
          (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h) rfl) := by
    change D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h x = 0
    simpa [evaluateLeftAlgHom] using! hx
  have hxI : x ∈ I.ideal D.left • (⊤ : Submodule R D.coordinateEqualizer) := by
    simpa [D.ker_evaluateLeftData O π hπ R₀ R M₀ G Chart I h] using! hxmem
  exact pow_torsion_of_mem_ideal_smul_top (I.ideal D.left) a hI x hxI

theorem evaluateLeft_kernelPower_of_componentIdeal_pow_torsion
    (b : D.leftGroup.Coord)
    (hI : ∀ r ∈ I.ideal D.left,
      ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n *
        algebraMap R D.coordinateEqualizer r = 0) :
    ∀ x : D.coordinateEqualizer,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n * x = 0 := by
  exact D.evaluateLeft_kernelPower_of_componentIdeal_pow_torsion_of_lift
    O π hπ R₀ R M₀ G Chart I h
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) hI

/- Symmetric right-chart evaluation-kernel power annihilation. -/
theorem evaluateRight_kernelPower_of_componentIdeal_pow_torsion_of_lift
    (a : D.coordinateEqualizer)
    (hI : ∀ r ∈ I.ideal D.right,
      ∃ n, a ^ n * algebraMap R D.coordinateEqualizer r = 0) :
    ∀ x : D.coordinateEqualizer,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, a ^ n * x = 0 := by
  intro x hx
  have hxmem :
      x ∈ LinearMap.ker
        (scalarExtensionLinear (componentQuotient I.ideal D.right)
          (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h) rfl) := by
    change D.evaluateRightData O π hπ R₀ R M₀ G Chart I h x = 0
    simpa [evaluateRightAlgHom] using! hx
  have hxI : x ∈ I.ideal D.right • (⊤ : Submodule R D.coordinateEqualizer) := by
    simpa [D.ker_evaluateRightData O π hπ R₀ R M₀ G Chart I h] using! hxmem
  exact pow_torsion_of_mem_ideal_smul_top (I.ideal D.right) a hI x hxI

theorem evaluateRight_kernelPower_of_componentIdeal_pow_torsion
    (b : D.rightGroup.Coord)
    (hI : ∀ r ∈ I.ideal D.right,
      ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n *
        algebraMap R D.coordinateEqualizer r = 0) :
    ∀ x : D.coordinateEqualizer,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n * x = 0 := by
  exact D.evaluateRight_kernelPower_of_componentIdeal_pow_torsion_of_lift
    O π hπ R₀ R M₀ G Chart I h
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) hI

/- Component-ideal scalar pow-torsion for a lifted left chart element can be
checked on the right chart: the left coordinate of every scalar from the left
component ideal is already zero. -/
theorem leftComponentIdeal_pow_torsion_of_rightCoordinate_lift
    (a : D.coordinateEqualizer)
    (hRight : ∀ r ∈ I.ideal D.left,
      ∃ n, ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a) ^ n *
        algebraMap R D.rightGroup.Coord r = 0) :
    ∀ r ∈ I.ideal D.left,
      ∃ n, a ^ n * algebraMap R D.coordinateEqualizer r = 0 := by
  intro r hr
  rcases hRight r hr with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (a ^ n * algebraMap R D.coordinateEqualizer r) = 0
    have hscalar : algebraMap R D.leftGroup.Coord r = 0 := by
      change algebraMap (componentBase I.ideal D.left) D.leftGroup.Coord
        (componentQuotient I.ideal D.left r) = 0
      have hq : componentQuotient I.ideal D.left r = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [hq, map_zero]
    rw [map_mul, map_pow, AlgHom.commutes, hscalar, mul_zero]
  · change
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
        (a ^ n * algebraMap R D.coordinateEqualizer r) = 0
    rw [map_mul, map_pow, AlgHom.commutes]
    exact hn

theorem leftComponentIdeal_pow_torsion_of_rightCoordinate
    (b : D.leftGroup.Coord)
    (hRight : ∀ r ∈ I.ideal D.left,
      ∃ n, ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)) ^ n *
        algebraMap R D.rightGroup.Coord r = 0) :
    ∀ r ∈ I.ideal D.left,
      ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n *
        algebraMap R D.coordinateEqualizer r = 0 := by
  exact D.leftComponentIdeal_pow_torsion_of_rightCoordinate_lift
    O π hπ R₀ R M₀ G Chart I h
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) hRight

/- Symmetric component-ideal scalar pow-torsion reduction for a lifted right
chart element. -/
theorem rightComponentIdeal_pow_torsion_of_leftCoordinate_lift
    (a : D.coordinateEqualizer)
    (hLeft : ∀ r ∈ I.ideal D.right,
      ∃ n, ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a) ^ n *
        algebraMap R D.leftGroup.Coord r = 0) :
    ∀ r ∈ I.ideal D.right,
      ∃ n, a ^ n * algebraMap R D.coordinateEqualizer r = 0 := by
  intro r hr
  rcases hLeft r hr with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
        (a ^ n * algebraMap R D.coordinateEqualizer r) = 0
    rw [map_mul, map_pow, AlgHom.commutes]
    exact hn
  · change
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
        (a ^ n * algebraMap R D.coordinateEqualizer r) = 0
    have hscalar : algebraMap R D.rightGroup.Coord r = 0 := by
      change algebraMap (componentBase I.ideal D.right) D.rightGroup.Coord
        (componentQuotient I.ideal D.right r) = 0
      have hq : componentQuotient I.ideal D.right r = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [hq, map_zero]
    rw [map_mul, map_pow, AlgHom.commutes, hscalar, mul_zero]

theorem rightComponentIdeal_pow_torsion_of_leftCoordinate
    (b : D.rightGroup.Coord)
    (hLeft : ∀ r ∈ I.ideal D.right,
      ∃ n, ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)) ^ n *
        algebraMap R D.leftGroup.Coord r = 0) :
    ∀ r ∈ I.ideal D.right,
      ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) ^ n *
        algebraMap R D.coordinateEqualizer r = 0 := by
  exact D.rightComponentIdeal_pow_torsion_of_leftCoordinate_lift
    O π hπ R₀ R M₀ G Chart I h
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) hLeft

/- Nilpotence of the chosen opposite coordinate is a source-shaped sufficient
condition for the left component-ideal scalar pow-torsion. -/
theorem leftOppositeCoordinatePowTorsion_of_rightCoordinate_nilpotent_lift
    (a : D.coordinateEqualizer)
    (hnil :
      IsNilpotent
        ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a)) :
    ∀ r ∈ I.ideal D.left,
      ∃ n, ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a) ^ n *
        algebraMap R D.rightGroup.Coord r = 0 := by
  rcases hnil with ⟨n, hn⟩
  intro r hr
  exact ⟨n, by rw [hn, zero_mul]⟩

theorem leftComponentIdeal_pow_torsion_of_rightCoordinate_nilpotent_lift
    (a : D.coordinateEqualizer)
    (hnil :
      IsNilpotent
        ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a)) :
    ∀ r ∈ I.ideal D.left,
      ∃ n, a ^ n * algebraMap R D.coordinateEqualizer r = 0 :=
  D.leftComponentIdeal_pow_torsion_of_rightCoordinate_lift
    O π hπ R₀ R M₀ G Chart I h a
    (D.leftOppositeCoordinatePowTorsion_of_rightCoordinate_nilpotent_lift
      O π hπ R₀ R M₀ G Chart I h a hnil)

/- Symmetric nilpotent-opposite-coordinate sufficient condition. -/
theorem rightOppositeCoordinatePowTorsion_of_leftCoordinate_nilpotent_lift
    (a : D.coordinateEqualizer)
    (hnil :
      IsNilpotent
        ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a)) :
    ∀ r ∈ I.ideal D.right,
      ∃ n, ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a) ^ n *
        algebraMap R D.leftGroup.Coord r = 0 := by
  rcases hnil with ⟨n, hn⟩
  intro r hr
  exact ⟨n, by rw [hn, zero_mul]⟩

theorem rightComponentIdeal_pow_torsion_of_leftCoordinate_nilpotent_lift
    (a : D.coordinateEqualizer)
    (hnil :
      IsNilpotent
        ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a)) :
    ∀ r ∈ I.ideal D.right,
      ∃ n, a ^ n * algebraMap R D.coordinateEqualizer r = 0 :=
  D.rightComponentIdeal_pow_torsion_of_leftCoordinate_lift
    O π hπ R₀ R M₀ G Chart I h a
    (D.rightOppositeCoordinatePowTorsion_of_leftCoordinate_nilpotent_lift
      O π hπ R₀ R M₀ G Chart I h a hnil)

/- Pulling nilpotence of a right opposite coordinate back from the overlap
requires nilpotence of the right restriction kernel. -/
theorem rightCoordinate_nilpotent_of_restrictRight_nilpotent_of_kernel_nilpotent
    (c : D.rightGroup.Coord)
    (hres :
      IsNilpotent
        ((D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h) c))
    (hker :
      ∀ y : D.rightGroup.Coord,
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h) y = 0 →
          IsNilpotent y) :
    IsNilpotent c :=
  isNilpotent_of_map_isNilpotent_of_kernel_nilpotent
    (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    hres hker

/- Symmetric bridge for left opposite coordinates. -/
theorem leftCoordinate_nilpotent_of_restrictLeft_nilpotent_of_kernel_nilpotent
    (b : D.leftGroup.Coord)
    (hres :
      IsNilpotent
        ((D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h) b))
    (hker :
      ∀ y : D.leftGroup.Coord,
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h) y = 0 →
          IsNilpotent y) :
    IsNilpotent b :=
  isNilpotent_of_map_isNilpotent_of_kernel_nilpotent
    (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
    hres hker

/- A vanishing power of the left component ideal makes the right restriction
kernel nilpotent.  This is a sufficient, and intentionally explicit, condition
for the overlap-nilradical pullback route. -/
theorem rightRestriction_kernel_nilpotent_of_leftIdeal_pow_eq_bot
    {n : ℕ} (hpow : (I.ideal D.left) ^ n = ⊥) :
    ∀ y : D.rightGroup.Coord,
      (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h) y = 0 →
        IsNilpotent y := by
  intro y hy
  have hyker :
      y ∈ LinearMap.ker
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap := by
    change (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h) y = 0
    exact hy
  have hymem :
      y ∈ I.ideal D.left • (⊤ : Submodule R D.rightGroup.Coord) := by
    simpa [D.ker_restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h] using! hyker
  exact isNilpotent_of_mem_ideal_smul_top_of_ideal_pow_eq_bot
    (I.ideal D.left) hpow hymem

/- Symmetric sufficient condition for the left restriction kernel. -/
theorem leftRestriction_kernel_nilpotent_of_rightIdeal_pow_eq_bot
    {n : ℕ} (hpow : (I.ideal D.right) ^ n = ⊥) :
    ∀ y : D.leftGroup.Coord,
      (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h) y = 0 →
        IsNilpotent y := by
  intro y hy
  have hyker :
      y ∈ LinearMap.ker
        (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toLinearMap := by
    change (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h) y = 0
    exact hy
  have hymem :
      y ∈ I.ideal D.right • (⊤ : Submodule R D.leftGroup.Coord) := by
    simpa [D.ker_restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h] using! hyker
  exact isNilpotent_of_mem_ideal_smul_top_of_ideal_pow_eq_bot
    (I.ideal D.right) hpow hymem

/- The left chart coordinate algebra is already over `R / I_left`, so
`I_left` generates the zero submodule there. -/
theorem leftComponentIdeal_smul_top_leftCoord_eq_bot :
    I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord) = ⊥ := by
  exact ideal_smul_top_eq_bot_of_algebraMap_eq_zero
    (I.ideal D.left)
    (A := D.leftGroup.Coord)
    (fun r hr ↦ by
      change algebraMap (componentBase I.ideal D.left) D.leftGroup.Coord
        (componentQuotient I.ideal D.left r) = 0
      have hq : componentQuotient I.ideal D.left r = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [hq, map_zero])

/- Symmetric trivial action of the right component ideal on the right chart
coordinate algebra. -/
theorem rightComponentIdeal_smul_top_rightCoord_eq_bot :
    I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord) = ⊥ := by
  exact ideal_smul_top_eq_bot_of_algebraMap_eq_zero
    (I.ideal D.right)
    (A := D.rightGroup.Coord)
    (fun r hr ↦ by
      change algebraMap (componentBase I.ideal D.right) D.rightGroup.Coord
        (componentQuotient I.ideal D.right r) = 0
      have hq : componentQuotient I.ideal D.right r = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [hq, map_zero])

/- Thus the ideal-membership shortcut for a lifted left cover element is
literally the zero-opposite-coordinate condition. -/
theorem leftOppositeCoordinateIdealMem_lift_iff_zero
    (a : D.coordinateEqualizer) :
    (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a ∈
        I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord) ↔
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a = 0 := by
  rw [D.rightComponentIdeal_smul_top_rightCoord_eq_bot
    O π hπ R₀ R M₀ G Chart I h]
  simp

/- Symmetric form for lifted right cover elements. -/
theorem rightOppositeCoordinateIdealMem_lift_iff_zero
    (a : D.coordinateEqualizer) :
    (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a ∈
        I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord) ↔
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a = 0 := by
  rw [D.leftComponentIdeal_smul_top_leftCoord_eq_bot
    O π hπ R₀ R M₀ G Chart I h]
  simp

/- If the right coordinate of a lifted left chart element is generated by the
right component ideal, then it annihilates all scalars from the left component
ideal.  This is the component-intersection input in its sharp submodule form. -/
theorem leftOppositeCoordinatePowTorsion_of_rightCoordinate_mem_rightIdeal_lift
    (a : D.coordinateEqualizer)
    (hmem :
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a ∈
        I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord)) :
    ∀ r ∈ I.ideal D.left,
      ∃ n, ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a) ^ n *
        algebraMap R D.rightGroup.Coord r = 0 := by
  intro r hr
  refine ⟨1, ?_⟩
  simpa using!
    ideal_smul_mul_scalar_eq_zero_of_inf_eq_bot
      (I.selected_inf_eq_bot D.left D.right D.exhaustive)
      hmem hr

theorem leftOppositeCoordinatePowTorsion_of_rightCoordinate_mem_rightIdeal
    (b : D.leftGroup.Coord)
    (hmem :
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) ∈
        I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord)) :
    ∀ r ∈ I.ideal D.left,
      ∃ n, ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b)) ^ n *
        algebraMap R D.rightGroup.Coord r = 0 := by
  exact D.leftOppositeCoordinatePowTorsion_of_rightCoordinate_mem_rightIdeal_lift
    O π hπ R₀ R M₀ G Chart I h
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h b) hmem

/- Symmetric sharp submodule form for a lifted right chart element. -/
theorem rightOppositeCoordinatePowTorsion_of_leftCoordinate_mem_leftIdeal_lift
    (a : D.coordinateEqualizer)
    (hmem :
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a ∈
        I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord)) :
    ∀ r ∈ I.ideal D.right,
      ∃ n, ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a) ^ n *
        algebraMap R D.leftGroup.Coord r = 0 := by
  intro r hr
  refine ⟨1, ?_⟩
  have hJI : I.ideal D.right ⊓ I.ideal D.left = ⊥ := by
    rw [inf_comm]
    exact I.selected_inf_eq_bot D.left D.right D.exhaustive
  simpa using!
    ideal_smul_mul_scalar_eq_zero_of_inf_eq_bot
      hJI hmem hr

theorem rightOppositeCoordinatePowTorsion_of_leftCoordinate_mem_leftIdeal
    (b : D.rightGroup.Coord)
    (hmem :
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) ∈
        I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord)) :
    ∀ r ∈ I.ideal D.right,
      ∃ n, ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b)) ^ n *
        algebraMap R D.leftGroup.Coord r = 0 := by
  exact D.rightOppositeCoordinatePowTorsion_of_leftCoordinate_mem_leftIdeal_lift
    O π hπ R₀ R M₀ G Chart I h
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h b) hmem

/- The combined family of chosen lifts of two reduced chartwise
principal-element families. -/
noncomputable def liftedChartCoverElement
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord) :
    Left ⊕ Right → D.coordinateEqualizer :=
  Sum.elim
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h ∘ leftElement)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h ∘ rightElement)

/- A combined family of zero-opposite lifts, available when the selected
chart elements vanish under the corresponding overlap restriction. -/
noncomputable def liftedChartCoverElementWithOppositeZero
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (hleftZero : ∀ i : Left,
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftElement i) = 0)
    (hrightZero : ∀ i : Right,
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightElement i) = 0) :
    Left ⊕ Right → D.coordinateEqualizer :=
  Sum.elim
    (fun i ↦ D.liftLeftCoordinateWithRightZero
      O π hπ R₀ R M₀ G Chart I h (leftElement i) (hleftZero i))
    (fun i ↦ D.liftRightCoordinateWithLeftZero
      O π hπ R₀ R M₀ G Chart I h (rightElement i) (hrightZero i))

/- The unit-ideal lifting argument only needs chosen lifts with the correct
left/right evaluations; it is independent of the particular `surjInv` lifts. -/
theorem liftedChartCoverElement_span_eq_top_of_lifts
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (leftLift : Left → D.coordinateEqualizer)
    (rightLift : Right → D.coordinateEqualizer)
    (hleftLift : ∀ i,
      D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        leftElement i)
    (hrightLift : ∀ i,
      D.evaluateRightData O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        rightElement i)
    (hleft : Ideal.span (Set.range leftElement) = ⊤)
    (hright : Ideal.span (Set.range rightElement) = ⊤) :
    Ideal.span (Set.range (Sum.elim leftLift rightLift)) = ⊤ := by
  let f := (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h).toRingHom
  let g := (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h).toRingHom
  have hker : RingHom.ker f ⊓ RingHom.ker g = ⊥ := by
    ext x
    constructor
    · intro hx
      have hxleft : x.1.1 = 0 := hx.1
      have hxright : x.1.2 = 0 := hx.2
      change x = 0
      apply Subtype.ext
      exact Prod.ext hxleft hxright
    · intro hx
      change x = 0 at hx
      subst x
      exact ⟨rfl, rfl⟩
  exact span_sum_lifts_eq_top f g
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
    leftElement rightElement leftLift rightLift
    hleftLift hrightLift hleft hright hker

/- Principal elements covering each reduced quotient chart lift to elements
which generate the unit ideal of the source-ordered reduced equalizer. -/
theorem liftedChartCoverElement_span_eq_top
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (hleft : Ideal.span (Set.range leftElement) = ⊤)
    (hright : Ideal.span (Set.range rightElement) = ⊤) :
    Ideal.span (Set.range
      (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        leftElement rightElement)) = ⊤ := by
  let f := (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h).toRingHom
  let g := (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h).toRingHom
  have hker : RingHom.ker f ⊓ RingHom.ker g = ⊥ := by
    ext x
    constructor
    · intro hx
      have hxleft : x.1.1 = 0 := hx.1
      have hxright : x.1.2 = 0 := hx.2
      change x = 0
      apply Subtype.ext
      exact Prod.ext hxleft hxright
    · intro hx
      change x = 0 at hx
      subst x
      exact ⟨rfl, rfl⟩
  exact span_sum_lifts_eq_top f g
    (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
    (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
    leftElement rightElement
    (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h ∘ leftElement)
    (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h ∘ rightElement)
    (fun i ↦ D.evaluateLeft_liftLeftCoordinate
      O π hπ R₀ R M₀ G Chart I h (leftElement i))
    (fun i ↦ D.evaluateRight_liftRightCoordinate
      O π hπ R₀ R M₀ G Chart I h (rightElement i))
    hleft hright hker

/- In particular, the principal elements of actual root/big-cell covers of
the two reduced native quotient charts lift to a unit-ideal family upstairs. -/
theorem liftedRootBigCellCoverElements_span_eq_top
    {p₁ s₁ p₂ s₂ : ℕ}
    {n₁ n₂ : Type u}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂) :
    Ideal.span (Set.range
      (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement)) = ⊤ :=
  D.liftedChartCoverElement_span_eq_top O π hπ R₀ R M₀ G Chart I h
    cover₁.coverElement cover₂.coverElement
    cover₁.cover_span_eq_top cover₂.cover_span_eq_top

/- If the chart cover elements vanish on the overlap, their zero-opposite
lifts still generate the unit ideal upstairs. -/
theorem liftedChartCoverElementWithOppositeZero_span_eq_top
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (hleftZero : ∀ i : Left,
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftElement i) = 0)
    (hrightZero : ∀ i : Right,
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightElement i) = 0)
    (hleft : Ideal.span (Set.range leftElement) = ⊤)
    (hright : Ideal.span (Set.range rightElement) = ⊤) :
    Ideal.span (Set.range
      (D.liftedChartCoverElementWithOppositeZero
        O π hπ R₀ R M₀ G Chart I h
        leftElement rightElement hleftZero hrightZero)) = ⊤ := by
  exact D.liftedChartCoverElement_span_eq_top_of_lifts
    O π hπ R₀ R M₀ G Chart I h leftElement rightElement
    (fun i ↦ D.liftLeftCoordinateWithRightZero
      O π hπ R₀ R M₀ G Chart I h (leftElement i) (hleftZero i))
    (fun i ↦ D.liftRightCoordinateWithLeftZero
      O π hπ R₀ R M₀ G Chart I h (rightElement i) (hrightZero i))
    (fun i ↦ D.evaluateLeft_liftLeftCoordinateWithRightZero
      O π hπ R₀ R M₀ G Chart I h (leftElement i) (hleftZero i))
    (fun i ↦ D.evaluateRight_liftRightCoordinateWithLeftZero
      O π hπ R₀ R M₀ G Chart I h (rightElement i) (hrightZero i))
    hleft hright

/- Glue two reduced chart-root coordinate maps with a common target along the
actual reduced equalizer evaluations. -/
noncomputable def coordinateMapOfCompatibleCharts
    {T : Type u} [CommRing T] [Algebra R T]
    (leftMap : D.leftGroup.Coord →+* T)
    (rightMap : D.rightGroup.Coord →+* T)
    (hleftBase : ∀ r : R,
      leftMap (algebraMap R D.leftGroup.Coord r) = algebraMap R T r)
    (_hrightBase : ∀ r : R,
      rightMap (algebraMap R D.rightGroup.Coord r) = algebraMap R T r)
    (_compatible : leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    D.coordinateEqualizer →ₐ[R] T where
  toRingHom := leftMap.comp
    (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r := by
    change leftMap
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (algebraMap R D.coordinateEqualizer r)) = algebraMap R T r
    rw [(D.evaluateLeftAlgHom
      O π hπ R₀ R M₀ G Chart I h).commutes]
    exact hleftBase r

theorem coordinateMapOfCompatibleCharts_eq_left
    {T : Type u} [CommRing T] [Algebra R T]
    (leftMap : D.leftGroup.Coord →+* T)
    (rightMap : D.rightGroup.Coord →+* T)
    (hleftBase : ∀ r : R,
      leftMap (algebraMap R D.leftGroup.Coord r) = algebraMap R T r)
    (hrightBase : ∀ r : R,
      rightMap (algebraMap R D.rightGroup.Coord r) = algebraMap R T r)
    (compatible : leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    (D.coordinateMapOfCompatibleCharts O π hπ R₀ R M₀ G Chart I h
      leftMap rightMap hleftBase hrightBase compatible).toRingHom =
      leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom :=
  rfl

theorem coordinateMapOfCompatibleCharts_eq_right
    {T : Type u} [CommRing T] [Algebra R T]
    (leftMap : D.leftGroup.Coord →+* T)
    (rightMap : D.rightGroup.Coord →+* T)
    (hleftBase : ∀ r : R,
      leftMap (algebraMap R D.leftGroup.Coord r) = algebraMap R T r)
    (hrightBase : ∀ r : R,
      rightMap (algebraMap R D.rightGroup.Coord r) = algebraMap R T r)
    (compatible : leftMap.comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    (D.coordinateMapOfCompatibleCharts O π hπ R₀ R M₀ G Chart I h
      leftMap rightMap hleftBase hrightBase compatible).toRingHom =
      rightMap.comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom :=
  compatible

/- The reduced global root/big-cell coordinate map constructed from the two
native chart maps and ring maps comparing their root-built domains with one
common global root-built domain. -/
noncomputable def rootCoordinateMapOfCompatibleChartCovers
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord := by
  apply D.coordinateMapOfCompatibleCharts O π hπ R₀ R M₀ G Chart I h
    (compare₁.comp cover₁.coordinateMap.toRingHom)
    (compare₂.comp cover₂.coordinateMap.toRingHom) _ _ compatible
  · intro r
    change compare₁
      (cover₁.coordinateMap (algebraMap R D.leftGroup.Coord r)) = _
    change compare₁
      (cover₁.coordinateMap
        (algebraMap (componentBase I.ideal D.left) D.leftGroup.Coord
          (componentQuotient I.ideal D.left r))) = _
    rw [cover₁.coordinateMap.commutes]
    exact hbase₁ r
  · intro r
    change compare₂
      (cover₂.coordinateMap (algebraMap R D.rightGroup.Coord r)) = _
    change compare₂
      (cover₂.coordinateMap
        (algebraMap (componentBase I.ideal D.right) D.rightGroup.Coord
          (componentQuotient I.ideal D.right r))) = _
    rw [cover₂.coordinateMap.commutes]
    exact hbase₂ r

theorem rootCoordinateMapOfCompatibleChartCovers_eq_left
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    (D.rootCoordinateMapOfCompatibleChartCovers
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible).toRingHom =
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom :=
  rfl

theorem rootCoordinateMapOfCompatibleChartCovers_eq_right
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    (D.rootCoordinateMapOfCompatibleChartCovers
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible).toRingHom =
      (compare₂.comp cover₂.coordinateMap.toRingHom).comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom :=
  compatible

/- Localized surjectivity of the reduced root-coordinate map follows from
localized chart recovery plus localized comparison equivalences for the two
root-built chart domains. -/
theorem rootCoordinateMapOfCompatibleChartCovers_localizedSurjective
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i))) :
    ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Surjective
        (Localization.awayMapₐ
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible)
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i)) := by
  intro i
  cases i with
  | inl i =>
      have heval :
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
              (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
                (cover₁.coverElement i)) =
            cover₁.coverElement i := by
        simpa [evaluateLeftAlgHom] using!
          D.evaluateLeft_liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i)
      have hcover :
          cover₁.coordinateMap.toRingHom
              ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
                (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
                  (cover₁.coverElement i))) =
          cover₁.coordinateMap (cover₁.coverElement i) := by
        change cover₁.coordinateMap.toRingHom
            ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
              (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
                (cover₁.coverElement i))) =
          cover₁.coordinateMap (cover₁.coverElement i)
        rw [heval]
        rfl
      have hcoverFun :
          cover₁.coordinateMap
              ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
                (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
                  (cover₁.coverElement i))) =
            cover₁.coordinateMap (cover₁.coverElement i) := by
        rw [heval]
      have hf :
          Function.Surjective
            (Localization.awayMap
              (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
              (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
                (cover₁.coverElement i))) := by
        simpa [Localization.awayMapₐ] using!
          D.localizedEvaluateLeft_surjective O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i)
      have hg :
          Function.Surjective
            (Localization.awayMap cover₁.coordinateMap.toRingHom
              ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
                (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
                  (cover₁.coverElement i)))) := by
        rw [heval]
        simpa [Localization.awayMapₐ] using!
          (cover₁.localizedBigCell_bijective i).2
      have hsurj :=
        awayMap_three_comp_surjective_of_localizedAlgEquiv_of_eq
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
          cover₁.coordinateMap.toRingHom compare₁
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i))
          (cover₁.coordinateMap (cover₁.coverElement i))
          hcover hf hg
          (compareLeftLocalized i) (hcompareLeftLocalized i)
      change Function.Surjective
        (Localization.awayMap
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible).toRingHom
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i)))
      rw [rootCoordinateMapOfCompatibleChartCovers_eq_left]
      simpa [RingHom.comp_assoc] using! hsurj
  | inr i =>
      have heval :
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
              (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
                (cover₂.coverElement i)) =
            cover₂.coverElement i := by
        simpa [evaluateRightAlgHom] using!
          D.evaluateRight_liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i)
      have hcover :
          cover₂.coordinateMap.toRingHom
              ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
                (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
                  (cover₂.coverElement i))) =
          cover₂.coordinateMap (cover₂.coverElement i) := by
        change cover₂.coordinateMap.toRingHom
            ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
              (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
                (cover₂.coverElement i))) =
          cover₂.coordinateMap (cover₂.coverElement i)
        rw [heval]
        rfl
      have hcoverFun :
          cover₂.coordinateMap
              ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
                (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
                  (cover₂.coverElement i))) =
            cover₂.coordinateMap (cover₂.coverElement i) := by
        rw [heval]
      have hf :
          Function.Surjective
            (Localization.awayMap
              (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
              (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
                (cover₂.coverElement i))) := by
        simpa [Localization.awayMapₐ] using!
          D.localizedEvaluateRight_surjective O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i)
      have hg :
          Function.Surjective
            (Localization.awayMap cover₂.coordinateMap.toRingHom
              ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
                (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
                  (cover₂.coverElement i)))) := by
        rw [heval]
        simpa [Localization.awayMapₐ] using!
          (cover₂.localizedBigCell_bijective i).2
      have hsurj :=
        awayMap_three_comp_surjective_of_localizedAlgEquiv_of_eq
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
          cover₂.coordinateMap.toRingHom compare₂
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i))
          (cover₂.coordinateMap (cover₂.coverElement i))
          hcover hf hg
          (compareRightLocalized i) (hcompareRightLocalized i)
      change Function.Surjective
        (Localization.awayMap
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible).toRingHom
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i)))
      rw [rootCoordinateMapOfCompatibleChartCovers_eq_right]
      simpa [RingHom.comp_assoc] using! hsurj

/- The same localized-surjectivity argument works for any chosen lift family
whose left/right evaluations are the corresponding chart cover elements. -/
theorem rootCoordinateMapOfCompatibleChartCovers_localizedSurjective_of_lifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i))) :
    ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Surjective
        (Localization.awayMapₐ
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible)
          (Sum.elim leftLift rightLift i)) := by
  intro i
  cases i with
  | inl i =>
      have heval := hleftLift i
      have hcover :
          cover₁.coordinateMap.toRingHom
              ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
                (leftLift i)) =
          cover₁.coordinateMap (cover₁.coverElement i) := by
        change cover₁.coordinateMap.toRingHom
            ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
              (leftLift i)) =
          cover₁.coordinateMap (cover₁.coverElement i)
        rw [heval]
        rfl
      have hf :
          Function.Surjective
            (Localization.awayMap
              (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
              (leftLift i)) := by
        simpa [Localization.awayMapₐ] using!
          awayMap_surjective_of_surjective
            (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
            (D.evaluateLeftData_surjective O π hπ R₀ R M₀ G Chart I h)
            (leftLift i)
      have hg :
          Function.Surjective
            (Localization.awayMap cover₁.coordinateMap.toRingHom
              ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
                (leftLift i))) := by
        rw [heval]
        simpa [Localization.awayMapₐ] using!
          (cover₁.localizedBigCell_bijective i).2
      have hsurj :=
        awayMap_three_comp_surjective_of_localizedAlgEquiv_of_eq
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
          cover₁.coordinateMap.toRingHom compare₁
          (leftLift i)
          (cover₁.coordinateMap (cover₁.coverElement i))
          hcover hf hg
          (compareLeftLocalized i) (hcompareLeftLocalized i)
      change Function.Surjective
        (Localization.awayMap
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible).toRingHom
          (leftLift i))
      rw [rootCoordinateMapOfCompatibleChartCovers_eq_left]
      simpa [RingHom.comp_assoc] using! hsurj
  | inr i =>
      have heval := hrightLift i
      have hcover :
          cover₂.coordinateMap.toRingHom
              ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
                (rightLift i)) =
          cover₂.coordinateMap (cover₂.coverElement i) := by
        change cover₂.coordinateMap.toRingHom
            ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
              (rightLift i)) =
          cover₂.coordinateMap (cover₂.coverElement i)
        rw [heval]
        rfl
      have hf :
          Function.Surjective
            (Localization.awayMap
              (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
              (rightLift i)) := by
        simpa [Localization.awayMapₐ] using!
          awayMap_surjective_of_surjective
            (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
            (D.evaluateRightData_surjective O π hπ R₀ R M₀ G Chart I h)
            (rightLift i)
      have hg :
          Function.Surjective
            (Localization.awayMap cover₂.coordinateMap.toRingHom
              ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
                (rightLift i))) := by
        rw [heval]
        simpa [Localization.awayMapₐ] using!
          (cover₂.localizedBigCell_bijective i).2
      have hsurj :=
        awayMap_three_comp_surjective_of_localizedAlgEquiv_of_eq
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
          cover₂.coordinateMap.toRingHom compare₂
          (rightLift i)
          (cover₂.coordinateMap (cover₂.coverElement i))
          hcover hf hg
          (compareRightLocalized i) (hcompareRightLocalized i)
      change Function.Surjective
        (Localization.awayMap
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible).toRingHom
          (rightLift i))
      rw [rootCoordinateMapOfCompatibleChartCovers_eq_right]
      simpa [RingHom.comp_assoc] using! hsurj

/- Kernel-power for the reduced global root-coordinate map reduces to the
corresponding localized-evaluation kernel-power statements on the two reduced
charts.  The chart root-coordinate covers and the localized comparison
equivalences provide the two remaining injectivity steps. -/
theorem rootCoordinateMapOfCompatibleChartCovers_kernelPower_of_evaluation
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftEvaluationKernelPower : ∀ (i : cover₁.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₁.coverElement i)) ^ n * x = 0)
    (rightEvaluationKernelPower : ∀ (i : cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₂.coverElement i)) ^ n * x = 0) :
    ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.rootCoordinateMapOfCompatibleChartCovers
          O π hπ R₀ R M₀ G Chart I h root root₁ root₂
          bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
          hbase₁ hbase₂ compatible x = 0 →
      ∃ n, (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i) ^ n * x = 0 := by
  intro i x hx
  cases i with
  | inl i =>
      let a := D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₁.coverElement i)
      let y := D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x
      have ha :
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a =
            cover₁.coverElement i := by
        simpa [a, evaluateLeftAlgHom] using!
          D.evaluateLeft_liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i)
      have hleftZero : compare₁ (cover₁.coordinateMap y) = 0 := by
        change
          ((compare₁.comp cover₁.coordinateMap.toRingHom).comp
              (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) x = 0
        rw [← rootCoordinateMapOfCompatibleChartCovers_eq_left
          (D := D) (root := root) (root₁ := root₁) (root₂ := root₂)
          (bigCell := bigCell) (bigCell₁ := bigCell₁) (bigCell₂ := bigCell₂)
          (cover₁ := cover₁) (cover₂ := cover₂) (compare₁ := compare₁)
          (compare₂ := compare₂) (hbase₁ := hbase₁) (hbase₂ := hbase₂)
          (compatible := compatible)]
        simpa using! hx
      have hcompareInj :
          Function.Injective
            (Localization.awayMap compare₁
              (cover₁.coordinateMap (cover₁.coverElement i))) := by
        rw [← hcompareLeftLocalized i]
        exact (compareLeftLocalized i).toRingEquiv.injective
      rcases (Localization.awayMap_injective_iff.mp hcompareInj
          (cover₁.coordinateMap y) hleftZero) with ⟨n, hn⟩
      have hchartZero :
          cover₁.coordinateMap (cover₁.coverElement i ^ n * y) = 0 := by
        simpa [map_mul, map_pow] using! hn
      rcases (Localization.awayMap_injective_iff.mp
          (cover₁.localizedBigCell_bijective i).1
          (cover₁.coverElement i ^ n * y) hchartZero) with ⟨m, hm⟩
      have hy : cover₁.coverElement i ^ (m + n) * y = 0 := by
        simpa [pow_add, mul_assoc] using! hm
      have hz :
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
              (a ^ (m + n) * x) = 0 := by
        rw [map_mul, map_pow, ha]
        exact hy
      rcases leftEvaluationKernelPower i (a ^ (m + n) * x) hz with ⟨r, hr⟩
      refine ⟨r + (m + n), ?_⟩
      change a ^ (r + (m + n)) * x = 0
      rw [pow_add, mul_assoc]
      exact hr
  | inr i =>
      let a := D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₂.coverElement i)
      let y := D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x
      have ha :
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a =
            cover₂.coverElement i := by
        simpa [a, evaluateRightAlgHom] using!
          D.evaluateRight_liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i)
      have hrightZero : compare₂ (cover₂.coordinateMap y) = 0 := by
        change
          ((compare₂.comp cover₂.coordinateMap.toRingHom).comp
              (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) x = 0
        rw [← rootCoordinateMapOfCompatibleChartCovers_eq_right
          (D := D) (root := root) (root₁ := root₁) (root₂ := root₂)
          (bigCell := bigCell) (bigCell₁ := bigCell₁) (bigCell₂ := bigCell₂)
          (cover₁ := cover₁) (cover₂ := cover₂) (compare₁ := compare₁)
          (compare₂ := compare₂) (hbase₁ := hbase₁) (hbase₂ := hbase₂)
          (compatible := compatible)]
        simpa using! hx
      have hcompareInj :
          Function.Injective
            (Localization.awayMap compare₂
              (cover₂.coordinateMap (cover₂.coverElement i))) := by
        rw [← hcompareRightLocalized i]
        exact (compareRightLocalized i).toRingEquiv.injective
      rcases (Localization.awayMap_injective_iff.mp hcompareInj
          (cover₂.coordinateMap y) hrightZero) with ⟨n, hn⟩
      have hchartZero :
          cover₂.coordinateMap (cover₂.coverElement i ^ n * y) = 0 := by
        simpa [map_mul, map_pow] using! hn
      rcases (Localization.awayMap_injective_iff.mp
          (cover₂.localizedBigCell_bijective i).1
          (cover₂.coverElement i ^ n * y) hchartZero) with ⟨m, hm⟩
      have hy : cover₂.coverElement i ^ (m + n) * y = 0 := by
        simpa [pow_add, mul_assoc] using! hm
      have hz :
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
              (a ^ (m + n) * x) = 0 := by
        rw [map_mul, map_pow, ha]
        exact hy
      rcases rightEvaluationKernelPower i (a ^ (m + n) * x) hz with ⟨r, hr⟩
      refine ⟨r + (m + n), ?_⟩
      change a ^ (r + (m + n)) * x = 0
      rw [pow_add, mul_assoc]
      exact hr

/- Arbitrary-lift version of the global root-coordinate kernel-power
reduction. -/
theorem rootCoordinateMapOfCompatibleChartCovers_kernelPower_of_evaluation_lifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftEvaluationKernelPower : ∀ (i : cover₁.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (leftLift i) ^ n * x = 0)
    (rightEvaluationKernelPower : ∀ (i : cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (rightLift i) ^ n * x = 0) :
    ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.rootCoordinateMapOfCompatibleChartCovers
          O π hπ R₀ R M₀ G Chart I h root root₁ root₂
          bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
          hbase₁ hbase₂ compatible x = 0 →
      ∃ n, (Sum.elim leftLift rightLift i) ^ n * x = 0 := by
  intro i x hx
  cases i with
  | inl i =>
      let a := leftLift i
      let y := D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x
      have ha :
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) a =
            cover₁.coverElement i := hleftLift i
      have hleftZero : compare₁ (cover₁.coordinateMap y) = 0 := by
        change
          ((compare₁.comp cover₁.coordinateMap.toRingHom).comp
              (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) x = 0
        rw [← rootCoordinateMapOfCompatibleChartCovers_eq_left
          (D := D) (root := root) (root₁ := root₁) (root₂ := root₂)
          (bigCell := bigCell) (bigCell₁ := bigCell₁) (bigCell₂ := bigCell₂)
          (cover₁ := cover₁) (cover₂ := cover₂) (compare₁ := compare₁)
          (compare₂ := compare₂) (hbase₁ := hbase₁) (hbase₂ := hbase₂)
          (compatible := compatible)]
        simpa using! hx
      have hcompareInj :
          Function.Injective
            (Localization.awayMap compare₁
              (cover₁.coordinateMap (cover₁.coverElement i))) := by
        rw [← hcompareLeftLocalized i]
        exact (compareLeftLocalized i).toRingEquiv.injective
      rcases (Localization.awayMap_injective_iff.mp hcompareInj
          (cover₁.coordinateMap y) hleftZero) with ⟨n, hn⟩
      have hchartZero :
          cover₁.coordinateMap (cover₁.coverElement i ^ n * y) = 0 := by
        simpa [map_mul, map_pow] using! hn
      rcases (Localization.awayMap_injective_iff.mp
          (cover₁.localizedBigCell_bijective i).1
          (cover₁.coverElement i ^ n * y) hchartZero) with ⟨m, hm⟩
      have hy : cover₁.coverElement i ^ (m + n) * y = 0 := by
        simpa [pow_add, mul_assoc] using! hm
      have hz :
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
              (a ^ (m + n) * x) = 0 := by
        rw [map_mul, map_pow, ha]
        exact hy
      rcases leftEvaluationKernelPower i (a ^ (m + n) * x) hz with ⟨r, hr⟩
      refine ⟨r + (m + n), ?_⟩
      change a ^ (r + (m + n)) * x = 0
      rw [pow_add, mul_assoc]
      exact hr
  | inr i =>
      let a := rightLift i
      let y := D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x
      have ha :
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) a =
            cover₂.coverElement i := hrightLift i
      have hrightZero : compare₂ (cover₂.coordinateMap y) = 0 := by
        change
          ((compare₂.comp cover₂.coordinateMap.toRingHom).comp
              (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) x = 0
        rw [← rootCoordinateMapOfCompatibleChartCovers_eq_right
          (D := D) (root := root) (root₁ := root₁) (root₂ := root₂)
          (bigCell := bigCell) (bigCell₁ := bigCell₁) (bigCell₂ := bigCell₂)
          (cover₁ := cover₁) (cover₂ := cover₂) (compare₁ := compare₁)
          (compare₂ := compare₂) (hbase₁ := hbase₁) (hbase₂ := hbase₂)
          (compatible := compatible)]
        simpa using! hx
      have hcompareInj :
          Function.Injective
            (Localization.awayMap compare₂
              (cover₂.coordinateMap (cover₂.coverElement i))) := by
        rw [← hcompareRightLocalized i]
        exact (compareRightLocalized i).toRingEquiv.injective
      rcases (Localization.awayMap_injective_iff.mp hcompareInj
          (cover₂.coordinateMap y) hrightZero) with ⟨n, hn⟩
      have hchartZero :
          cover₂.coordinateMap (cover₂.coverElement i ^ n * y) = 0 := by
        simpa [map_mul, map_pow] using! hn
      rcases (Localization.awayMap_injective_iff.mp
          (cover₂.localizedBigCell_bijective i).1
          (cover₂.coverElement i ^ n * y) hchartZero) with ⟨m, hm⟩
      have hy : cover₂.coverElement i ^ (m + n) * y = 0 := by
        simpa [pow_add, mul_assoc] using! hm
      have hz :
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
              (a ^ (m + n) * x) = 0 := by
        rw [map_mul, map_pow, ha]
        exact hy
      rcases rightEvaluationKernelPower i (a ^ (m + n) * x) hz with ⟨r, hr⟩
      refine ⟨r + (m + n), ?_⟩
      change a ^ (r + (m + n)) * x = 0
      rw [pow_add, mul_assoc]
      exact hr

/- Assemble a root/big-cell principal cover of the reduced equalizer from
the two lifted reduced chart covers once the concrete global coordinate map is
known to be bijective on those precise principal localizations. -/
noncomputable def rootBigCellPrincipalCoverOfLiftedChartCovers
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localized : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Bijective
        (Localization.awayMapₐ coordinateMap
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i))) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell where
  coordinateMap := coordinateMap
  torus_smooth := torus_smooth
  Cover := cover₁.Cover ⊕ cover₂.Cover
  coverElement := D.liftedChartCoverElement
    O π hπ R₀ R M₀ G Chart I h cover₁.coverElement cover₂.coverElement
  cover_span_eq_top := D.liftedRootBigCellCoverElements_span_eq_top
    O π hπ R₀ R M₀ G Chart I h
    root₁ root₂ bigCell₁ bigCell₂ cover₁ cover₂
  localizedBigCell_bijective := localized

/- Arbitrary-lift version of `rootBigCellPrincipalCoverOfLiftedChartCovers`. -/
noncomputable def rootBigCellPrincipalCoverOfLiftedChartCoversOfLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localized : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Bijective
        (Localization.awayMapₐ coordinateMap
          (Sum.elim leftLift rightLift i))) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell where
  coordinateMap := coordinateMap
  torus_smooth := torus_smooth
  Cover := cover₁.Cover ⊕ cover₂.Cover
  coverElement := Sum.elim leftLift rightLift
  cover_span_eq_top := D.liftedChartCoverElement_span_eq_top_of_lifts
    O π hπ R₀ R M₀ G Chart I h
    cover₁.coverElement cover₂.coverElement leftLift rightLift
    (fun i ↦ by simpa [evaluateLeftAlgHom] using! hleftLift i)
    (fun i ↦ by simpa [evaluateRightAlgHom] using! hrightLift i)
    cover₁.cover_span_eq_top cover₂.cover_span_eq_top
  localizedBigCell_bijective := localized

/- Surjectivity of a reduced coordinate map is derived from surjectivity on
the principal localizations belonging to the actual lifted two-chart cover. -/
theorem coordinateMap_surjective_of_lifted_localizations
    {T : Type u} [CommRing T] [Algebra R T]
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (hleft : Ideal.span (Set.range leftElement) = ⊤)
    (hright : Ideal.span (Set.range rightElement) = ⊤)
    (coordinateMap : D.coordinateEqualizer →ₐ[R] T)
    (hlocal : ∀ i : Left ⊕ Right, Function.Surjective
      (Localization.awayMapₐ coordinateMap
        (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
          leftElement rightElement i))) :
    Function.Surjective coordinateMap := by
  apply surjective_of_awayMap_surjective_of_span_eq_top
    coordinateMap.toRingHom
    (Set.range (D.liftedChartCoverElement
      O π hπ R₀ R M₀ G Chart I h leftElement rightElement))
    (D.liftedChartCoverElement_span_eq_top
      O π hπ R₀ R M₀ G Chart I h
      leftElement rightElement hleft hright)
  rintro ⟨_, i, rfl⟩
  exact hlocal i

/- Same local-to-global surjectivity statement for an arbitrary family of
chosen lifts with the correct chart evaluations. -/
theorem coordinateMap_surjective_of_lifted_localizations_of_lifts
    {T : Type u} [CommRing T] [Algebra R T]
    {Left Right : Type*}
    (leftElement : Left → D.leftGroup.Coord)
    (rightElement : Right → D.rightGroup.Coord)
    (leftLift : Left → D.coordinateEqualizer)
    (rightLift : Right → D.coordinateEqualizer)
    (hleftLift : ∀ i,
      D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        leftElement i)
    (hrightLift : ∀ i,
      D.evaluateRightData O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        rightElement i)
    (hleft : Ideal.span (Set.range leftElement) = ⊤)
    (hright : Ideal.span (Set.range rightElement) = ⊤)
    (coordinateMap : D.coordinateEqualizer →ₐ[R] T)
    (hlocal : ∀ i : Left ⊕ Right, Function.Surjective
      (Localization.awayMapₐ coordinateMap (Sum.elim leftLift rightLift i))) :
    Function.Surjective coordinateMap := by
  apply surjective_of_awayMap_surjective_of_span_eq_top
    coordinateMap.toRingHom
    (Set.range (Sum.elim leftLift rightLift))
    (D.liftedChartCoverElement_span_eq_top_of_lifts
      O π hπ R₀ R M₀ G Chart I h
      leftElement rightElement leftLift rightLift
      hleftLift hrightLift hleft hright)
  rintro ⟨_, i, rfl⟩
  exact hlocal i

/- Algebraic discharge of all reduced localized-map bijectivity fields when
the global coordinate map itself is surjective. -/
noncomputable def rootBigCellPrincipalCoverOfKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (coordinateMap_surjective : Function.Surjective coordinateMap)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (kernelPower : ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer), coordinateMap x = 0 →
      ∃ n, (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfLiftedChartCovers
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ coordinateMap torus_smooth
    (fun i ↦ awayMap_bijective_of_surjective_of_kernel_power
      coordinateMap.toRingHom coordinateMap_surjective
      (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i)
      (kernelPower i))

/- Version of the reduced kernel-power constructor in which global
surjectivity is itself derived from surjectivity on the lifted principal
cover. -/
noncomputable def rootBigCellPrincipalCoverOfLocalizedSurjectiveOfKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localizedSurjective : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Surjective
        (Localization.awayMapₐ coordinateMap
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i)))
    (kernelPower : ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer), coordinateMap x = 0 →
      ∃ n, (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfKernelPower
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ coordinateMap
    (D.coordinateMap_surjective_of_lifted_localizations
      O π hπ R₀ R M₀ G Chart I h
      cover₁.coverElement cover₂.coverElement
      cover₁.cover_span_eq_top cover₂.cover_span_eq_top
      coordinateMap localizedSurjective)
    torus_smooth kernelPower

/- Arbitrary-lift version of the localized-surjective/kernel-power
constructor. -/
noncomputable def rootBigCellPrincipalCoverOfLocalizedSurjectiveOfKernelPowerLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (coordinateMap : D.coordinateEqualizer →ₐ[R]
      (representedBigCellDomain root bigCell.Torus).Coord)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localizedSurjective : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Surjective
        (Localization.awayMapₐ coordinateMap (Sum.elim leftLift rightLift i)))
    (kernelPower : ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer), coordinateMap x = 0 →
      ∃ n, (Sum.elim leftLift rightLift i) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfLiftedChartCoversOfLifts
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
    hleftLift hrightLift coordinateMap torus_smooth
    (fun i ↦ awayMap_bijective_of_surjective_of_kernel_power
      coordinateMap.toRingHom
      (D.coordinateMap_surjective_of_lifted_localizations_of_lifts
        O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement leftLift rightLift
        (fun i ↦ by simpa [evaluateLeftAlgHom] using! hleftLift i)
        (fun i ↦ by simpa [evaluateRightAlgHom] using! hrightLift i)
        cover₁.cover_span_eq_top cover₂.cover_span_eq_top
        coordinateMap localizedSurjective)
      (Sum.elim leftLift rightLift i)
      (kernelPower i))

/- Final reduced root-data gluing constructor.  The global coordinate map is
the common composite of the two actual reduced chart root maps. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMaps
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localized : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Bijective
        (Localization.awayMapₐ
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible)
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i))) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfLiftedChartCovers
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂
    (D.rootCoordinateMapOfCompatibleChartCovers
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible)
    torus_smooth localized

/- Kernel-power version of the final reduced root-data gluing constructor.
This is the source-shaped smooth-cover frontier: for the actual reduced
root-coordinate map, localized surjectivity plus nilpotent/kernel-power
annihilation supplies the principal-open smooth cover. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localizedSurjective : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Surjective
        (Localization.awayMapₐ
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible)
          (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
            cover₁.coverElement cover₂.coverElement i)))
    (kernelPower : ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.rootCoordinateMapOfCompatibleChartCovers
          O π hπ R₀ R M₀ G Chart I h root root₁ root₂
          bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
          hbase₁ hbase₂ compatible x = 0 →
      ∃ n, (D.liftedChartCoverElement O π hπ R₀ R M₀ G Chart I h
        cover₁.coverElement cover₂.coverElement i) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfLocalizedSurjectiveOfKernelPower
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂
    (D.rootCoordinateMapOfCompatibleChartCovers
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible)
    torus_smooth localizedSurjective kernelPower

/- Arbitrary-lift version of the compatible-chart kernel-power constructor. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfKernelPowerLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (localizedSurjective : ∀ i : cover₁.Cover ⊕ cover₂.Cover,
      Function.Surjective
        (Localization.awayMapₐ
          (D.rootCoordinateMapOfCompatibleChartCovers
            O π hπ R₀ R M₀ G Chart I h root root₁ root₂
            bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
            hbase₁ hbase₂ compatible)
          (Sum.elim leftLift rightLift i)))
    (kernelPower : ∀ (i : cover₁.Cover ⊕ cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.rootCoordinateMapOfCompatibleChartCovers
          O π hπ R₀ R M₀ G Chart I h root root₁ root₂
          bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
          hbase₁ hbase₂ compatible x = 0 →
      ∃ n, (Sum.elim leftLift rightLift i) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfLocalizedSurjectiveOfKernelPowerLifts
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
    hleftLift hrightLift
    (D.rootCoordinateMapOfCompatibleChartCovers
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible)
    torus_smooth localizedSurjective kernelPower

/-- Source-shaped reduced root-data gluing constructor with the global
localized surjectivity and kernel-power hypotheses discharged from chart
localized comparison equivalences plus the remaining evaluation-kernel
power-annihilation statements. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfEvaluationKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftEvaluationKernelPower : ∀ (i : cover₁.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₁.coverElement i)) ^ n * x = 0)
    (rightEvaluationKernelPower : ∀ (i : cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₂.coverElement i)) ^ n * x = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfKernelPower
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
    hbase₁ hbase₂ compatible torus_smooth
    (D.rootCoordinateMapOfCompatibleChartCovers_localizedSurjective
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized)
    (D.rootCoordinateMapOfCompatibleChartCovers_kernelPower_of_evaluation
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized
      leftEvaluationKernelPower rightEvaluationKernelPower)

/-- Zero-opposite-lift form of the source-shaped reduced root-data gluing
constructor.  If the chosen left chart cover functions vanish on the overlap
after left restriction, and symmetrically on the right, then the explicit
`(b, 0)` and `(0, b)` lifts supply the evaluation-kernel-power hypotheses. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfZeroOppositeLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (hleftZero : ∀ i : cover₁.Cover,
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (cover₁.coverElement i) = 0)
    (hrightZero : ∀ i : cover₂.Cover,
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (cover₂.coverElement i) = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  let leftLift : cover₁.Cover → D.coordinateEqualizer := fun i ↦
    D.liftLeftCoordinateWithRightZero O π hπ R₀ R M₀ G Chart I h
      (cover₁.coverElement i) (hleftZero i)
  let rightLift : cover₂.Cover → D.coordinateEqualizer := fun i ↦
    D.liftRightCoordinateWithLeftZero O π hπ R₀ R M₀ G Chart I h
      (cover₂.coverElement i) (hrightZero i)
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfKernelPowerLifts
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
    (fun i ↦ by
      simpa [leftLift, evaluateLeftAlgHom] using!
        D.evaluateLeft_liftLeftCoordinateWithRightZero
          O π hπ R₀ R M₀ G Chart I h
          (cover₁.coverElement i) (hleftZero i))
    (fun i ↦ by
      simpa [rightLift, evaluateRightAlgHom] using!
        D.evaluateRight_liftRightCoordinateWithLeftZero
          O π hπ R₀ R M₀ G Chart I h
          (cover₂.coverElement i) (hrightZero i))
    compare₁ compare₂ hbase₁ hbase₂ compatible torus_smooth
    (D.rootCoordinateMapOfCompatibleChartCovers_localizedSurjective_of_lifts
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
      (fun i ↦ by
        simpa [leftLift, evaluateLeftAlgHom] using!
          D.evaluateLeft_liftLeftCoordinateWithRightZero
            O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i) (hleftZero i))
      (fun i ↦ by
        simpa [rightLift, evaluateRightAlgHom] using!
          D.evaluateRight_liftRightCoordinateWithLeftZero
            O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i) (hrightZero i))
      compare₁ compare₂ hbase₁ hbase₂ compatible
      compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized)
    (D.rootCoordinateMapOfCompatibleChartCovers_kernelPower_of_evaluation_lifts
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
      (fun i ↦ by
        simpa [leftLift, evaluateLeftAlgHom] using!
          D.evaluateLeft_liftLeftCoordinateWithRightZero
            O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i) (hleftZero i))
      (fun i ↦ by
        simpa [rightLift, evaluateRightAlgHom] using!
          D.evaluateRight_liftRightCoordinateWithLeftZero
            O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i) (hrightZero i))
      compare₁ compare₂ hbase₁ hbase₂ compatible
      compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized
      (fun i ↦
        D.evaluateLeft_kernelPower_of_liftLeftCoordinateWithRightZero
          O π hπ R₀ R M₀ G Chart I h
          (cover₁.coverElement i) (hleftZero i))
      (fun i ↦
        D.evaluateRight_kernelPower_of_liftRightCoordinateWithLeftZero
          O π hπ R₀ R M₀ G Chart I h
          (cover₂.coverElement i) (hrightZero i)))

/-- A unit-ideal component root-big-cell cover cannot have every principal
element vanish on the reduced overlap unless the overlap coordinate ring is
the zero ring.  This rules out using zero-opposite lifts for an arbitrary
nonzero overlap cover. -/
theorem overlapCoord_subsingleton_of_left_coverElement_restrict_zero
    {p₁ s₁ : ℕ}
    {n₁ : Type u}
    [Fintype n₁] [DecidableEq n₁]
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (hleftZero : ∀ i : cover₁.Cover,
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (cover₁.coverElement i) = 0) :
    Subsingleton D.overlapGroup.Coord :=
  cover₁.codomain_subsingleton_of_coverElement_maps_zero
    (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom hleftZero

/-- Symmetric obstruction for right component covers. -/
theorem overlapCoord_subsingleton_of_right_coverElement_restrict_zero
    {p₂ s₂ : ℕ}
    {n₂ : Type u}
    [Fintype n₂] [DecidableEq n₂]
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (hrightZero : ∀ i : cover₂.Cover,
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (cover₂.coverElement i) = 0) :
    Subsingleton D.overlapGroup.Coord :=
  cover₂.codomain_subsingleton_of_coverElement_maps_zero
    (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom hrightZero

/-- Arbitrary-lift component-ideal form of the reduced root-data gluing
constructor.  This is the viable smoothness-cover interface when the source
argument supplies chosen equalizer lifts, rather than the canonical `surjInv`
lifts, together with scalar pow-torsion for the relevant component ideals. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfComponentIdealPowTorsionLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftComponentIdealPowTorsion : ∀ i : cover₁.Cover,
      ∀ r ∈ I.ideal D.left,
        ∃ n, (leftLift i) ^ n *
          algebraMap R D.coordinateEqualizer r = 0)
    (rightComponentIdealPowTorsion : ∀ i : cover₂.Cover,
      ∀ r ∈ I.ideal D.right,
        ∃ n, (rightLift i) ^ n *
          algebraMap R D.coordinateEqualizer r = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfKernelPowerLifts
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
    hleftLift hrightLift compare₁ compare₂ hbase₁ hbase₂ compatible
    torus_smooth
    (D.rootCoordinateMapOfCompatibleChartCovers_localizedSurjective_of_lifts
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
      hleftLift hrightLift compare₁ compare₂ hbase₁ hbase₂ compatible
      compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized)
    (D.rootCoordinateMapOfCompatibleChartCovers_kernelPower_of_evaluation_lifts
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
      hleftLift hrightLift compare₁ compare₂ hbase₁ hbase₂ compatible
      compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized
      (fun i ↦
        D.evaluateLeft_kernelPower_of_componentIdeal_pow_torsion_of_lift
          O π hπ R₀ R M₀ G Chart I h (leftLift i)
          (leftComponentIdealPowTorsion i))
      (fun i ↦
        D.evaluateRight_kernelPower_of_componentIdeal_pow_torsion_of_lift
          O π hπ R₀ R M₀ G Chart I h (rightLift i)
          (rightComponentIdealPowTorsion i)))

/-- Arbitrary-lift opposite-coordinate pow-torsion form.  It reduces
component-ideal scalar torsion in the equalizer to the corresponding
opposite-coordinate torsion of the chosen lifts. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinatePowTorsionLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftOppositeCoordinatePowTorsion : ∀ i : cover₁.Cover,
      ∀ r ∈ I.ideal D.left,
        ∃ n, ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (leftLift i)) ^ n *
          algebraMap R D.rightGroup.Coord r = 0)
    (rightOppositeCoordinatePowTorsion : ∀ i : cover₂.Cover,
      ∀ r ∈ I.ideal D.right,
        ∃ n, ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (rightLift i)) ^ n *
          algebraMap R D.leftGroup.Coord r = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfComponentIdealPowTorsionLifts
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
    hleftLift hrightLift compare₁ compare₂ hbase₁ hbase₂ compatible
    torus_smooth compareLeftLocalized hcompareLeftLocalized
    compareRightLocalized hcompareRightLocalized
    (fun i ↦ D.leftComponentIdeal_pow_torsion_of_rightCoordinate_lift
      O π hπ R₀ R M₀ G Chart I h (leftLift i)
      (leftOppositeCoordinatePowTorsion i))
    (fun i ↦ D.rightComponentIdeal_pow_torsion_of_leftCoordinate_lift
      O π hπ R₀ R M₀ G Chart I h (rightLift i)
      (rightOppositeCoordinatePowTorsion i))

/-- Arbitrary-lift nilpotent-opposite-coordinate form.  This is the form
closest to the nilradical-thickening source mathematics: if each chosen lift's
opposite coordinate is nilpotent in the opposite quotient chart, then the
component-ideal scalar pow-torsion required for the global root cover follows. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfNilpotentOppositeLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftOppositeNilpotent : ∀ i : cover₁.Cover,
      IsNilpotent
        ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) (leftLift i)))
    (rightOppositeNilpotent : ∀ i : cover₂.Cover,
      IsNilpotent
        ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) (rightLift i))) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinatePowTorsionLifts
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
    hleftLift hrightLift compare₁ compare₂ hbase₁ hbase₂ compatible
    torus_smooth compareLeftLocalized hcompareLeftLocalized
    compareRightLocalized hcompareRightLocalized
    (fun i ↦
      D.leftOppositeCoordinatePowTorsion_of_rightCoordinate_nilpotent_lift
        O π hπ R₀ R M₀ G Chart I h (leftLift i)
        (leftOppositeNilpotent i))
    (fun i ↦
      D.rightOppositeCoordinatePowTorsion_of_leftCoordinate_nilpotent_lift
        O π hπ R₀ R M₀ G Chart I h (rightLift i)
        (rightOppositeNilpotent i))

/-- Arbitrary-lift ideal-membership form.  This is the sharpest chosen-lift
interface: it is enough to place each chosen lift's opposite coordinate in the
opposite component-ideal generated submodule. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinateIdealMemLifts
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (leftLift : cover₁.Cover → D.coordinateEqualizer)
    (rightLift : cover₂.Cover → D.coordinateEqualizer)
    (hleftLift : ∀ i : cover₁.Cover,
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h (leftLift i) =
        cover₁.coverElement i)
    (hrightLift : ∀ i : cover₂.Cover,
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h (rightLift i) =
        cover₂.coverElement i)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftOppositeCoordinateIdealMem : ∀ i : cover₁.Cover,
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h) (leftLift i) ∈
        I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord))
    (rightOppositeCoordinateIdealMem : ∀ i : cover₂.Cover,
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h) (rightLift i) ∈
        I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord)) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinatePowTorsionLifts
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ leftLift rightLift
    hleftLift hrightLift compare₁ compare₂ hbase₁ hbase₂ compatible
    torus_smooth compareLeftLocalized hcompareLeftLocalized
    compareRightLocalized hcompareRightLocalized
    (fun i ↦
      D.leftOppositeCoordinatePowTorsion_of_rightCoordinate_mem_rightIdeal_lift
        O π hπ R₀ R M₀ G Chart I h (leftLift i)
        (leftOppositeCoordinateIdealMem i))
    (fun i ↦
      D.rightOppositeCoordinatePowTorsion_of_leftCoordinate_mem_leftIdeal_lift
        O π hπ R₀ R M₀ G Chart I h (rightLift i)
        (rightOppositeCoordinateIdealMem i))

/-- Component-ideal form of the final reduced root-data gluing constructor.
The remaining input is now the scalar power-annihilation of the relevant
component ideal in the reduced equalizer on each lifted principal chart. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfComponentIdealPowTorsion
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftComponentIdealPowTorsion : ∀ i : cover₁.Cover,
      ∀ r ∈ I.ideal D.left,
        ∃ n, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
          (cover₁.coverElement i)) ^ n *
          algebraMap R D.coordinateEqualizer r = 0)
    (rightComponentIdealPowTorsion : ∀ i : cover₂.Cover,
      ∀ r ∈ I.ideal D.right,
        ∃ n, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
          (cover₂.coverElement i)) ^ n *
          algebraMap R D.coordinateEqualizer r = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfEvaluationKernelPower
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
    hbase₁ hbase₂ compatible torus_smooth
    compareLeftLocalized hcompareLeftLocalized
    compareRightLocalized hcompareRightLocalized
    (fun i ↦ D.evaluateLeft_kernelPower_of_componentIdeal_pow_torsion
      O π hπ R₀ R M₀ G Chart I h (cover₁.coverElement i)
      (leftComponentIdealPowTorsion i))
    (fun i ↦ D.evaluateRight_kernelPower_of_componentIdeal_pow_torsion
      O π hπ R₀ R M₀ G Chart I h (cover₂.coverElement i)
      (rightComponentIdealPowTorsion i))

/-- Opposite-coordinate form of the reduced root-data gluing constructor.
This exposes the remaining component-intersection mathematics on the actual
opposite quotient chart coordinates. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinatePowTorsion
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftOppositeCoordinatePowTorsion : ∀ i : cover₁.Cover,
      ∀ r ∈ I.ideal D.left,
        ∃ n, ((D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i))) ^ n *
          algebraMap R D.rightGroup.Coord r = 0)
    (rightOppositeCoordinatePowTorsion : ∀ i : cover₂.Cover,
      ∀ r ∈ I.ideal D.right,
        ∃ n, ((D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i))) ^ n *
          algebraMap R D.leftGroup.Coord r = 0) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfComponentIdealPowTorsion
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
    hbase₁ hbase₂ compatible torus_smooth
    compareLeftLocalized hcompareLeftLocalized
    compareRightLocalized hcompareRightLocalized
    (fun i ↦ D.leftComponentIdeal_pow_torsion_of_rightCoordinate
      O π hπ R₀ R M₀ G Chart I h (cover₁.coverElement i)
      (leftOppositeCoordinatePowTorsion i))
    (fun i ↦ D.rightComponentIdeal_pow_torsion_of_leftCoordinate
      O π hπ R₀ R M₀ G Chart I h (cover₂.coverElement i)
      (rightOppositeCoordinatePowTorsion i))

/-- Ideal-membership form of the reduced root-data gluing constructor.  The
remaining source input is now the geometric statement that the opposite
coordinate of each lifted chart cover element lies in the opposite component
ideal-generated submodule. -/
noncomputable def rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinateIdealMem
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftOppositeCoordinateIdealMem : ∀ i : cover₁.Cover,
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₁.coverElement i)) ∈
        I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord))
    (rightOppositeCoordinateIdealMem : ∀ i : cover₂.Cover,
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (cover₂.coverElement i)) ∈
        I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord)) :
    H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer root bigCell :=
  D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinatePowTorsion
    O π hπ R₀ R M₀ G Chart I h root root₁ root₂
    bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
    hbase₁ hbase₂ compatible torus_smooth
    compareLeftLocalized hcompareLeftLocalized
    compareRightLocalized hcompareRightLocalized
    (fun i ↦ D.leftOppositeCoordinatePowTorsion_of_rightCoordinate_mem_rightIdeal
      O π hπ R₀ R M₀ G Chart I h (cover₁.coverElement i)
      (leftOppositeCoordinateIdealMem i))
    (fun i ↦ D.rightOppositeCoordinatePowTorsion_of_leftCoordinate_mem_leftIdeal
      O π hπ R₀ R M₀ G Chart I h (cover₂.coverElement i)
      (rightOppositeCoordinateIdealMem i))

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
