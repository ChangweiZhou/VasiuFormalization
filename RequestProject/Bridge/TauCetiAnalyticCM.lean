import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.ScalarMap
import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Place
import TauCeti.Analysis.SpecialFunctions.Elliptic.Endomorphism
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic

/-!
# The analytic complex multiplication of `E_Λ` as algebraic endomorphisms over `ℂ`

For a period pair `L` with lattice `Λ` and a multiplier `α` (`α Λ ⊆ Λ`, `α ≠ 0`), the pullback
of functions along `z ↦ α z` is an isogeny of the Weierstrass curve `E_Λ` over `ℂ` in TauCeti's
sense. Its action on points is `P(z) ↦ P(α z)`. With `0 ↦ 0` this gives a faithful action
`TauCeti.CMAction` of the multiplier ring `L.lattice.leftOrder` on `E_Λ` over `ℂ`.

This is step (i-a) of CM-4e in the CM main theorem plan.
-/

open Filter Function Set Topology TauCeti TauCeti.RiemannSurface WeierstrassCurve.Affine

-- TauCeti is built with the default transparency setting; this file follows it.
set_option backward.isDefEq.respectTransparency true

namespace VasiuICM.TauCetiBridge

namespace AnalyticCM

variable {L L' : PeriodPair}

/-- The pullback along `z ↦ a z` has order at the class of `z` equal to the order of `F` at the
class of `a z`. -/
theorem order_affineComap_mk (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice)
    (F : MeromorphicFunction (AddAction.orbitRel.Quotient L'.lattice ℂ)) (z : ℂ) :
    MeromorphicFunction.order (Quotient.mk (AddAction.orbitRel L.lattice ℂ) z)
        (PeriodPair.affineComap a 0 h F) =
      MeromorphicFunction.order (Quotient.mk (AddAction.orbitRel L'.lattice ℂ) ((a : ℂ) * z)) F := by
  have e1 := (PeriodPair.isEllipticFunction_finitePart_comp_mk
    (PeriodPair.affineComap a 0 h F)).order_toMeromorphicFunction_mk z
  rw [PeriodPair.toMeromorphicFunction_finitePart_comp_mk] at e1
  have e2 := (PeriodPair.isEllipticFunction_finitePart_comp_mk F).order_toMeromorphicFunction_mk
    ((a : ℂ) * z)
  rw [PeriodPair.toMeromorphicFunction_finitePart_comp_mk] at e2
  rw [e1, e2]
  have hfun : ((PeriodPair.affineComap a 0 h F).finitePart ∘
      Quotient.mk (AddAction.orbitRel L.lattice ℂ)) =
      (F.finitePart ∘ Quotient.mk (AddAction.orbitRel L'.lattice ℂ)) ∘ (fun w ↦ (a : ℂ) * w) := by
    funext w
    simp [PeriodPair.finitePart_affineComap_mk]
  rw [hfun, meromorphicOrderAt_comp_of_deriv_ne_zero]
  · fun_prop
  · simp

/-- **Valuations under the scalar pullback.** The valuation at `P(z)` of the pullback of `f` along
`z ↦ a z` is the valuation of `f` at `P(a z)`. -/
theorem valuation_scalarFunctionFieldHom (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice)
    (z : ℂ) (f : L'.weierstrassCurve.toAffine.FunctionField) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.valuation
        (PeriodPair.scalarFunctionFieldHom a h f) =
      (L'.weierstrassCurve.toAffine.pointEquivDegreeOnePlace
        (L'.weierstrassPoint ((a : ℂ) * z))).val.valuation f := by
  rw [PeriodPair.valuation_pointEquivDegreeOnePlace_weierstrassPoint,
    PeriodPair.valuation_pointEquivDegreeOnePlace_weierstrassPoint,
    PeriodPair.functionFieldEquiv_scalarFunctionFieldHom, MeromorphicFunction.valuation_place,
    MeromorphicFunction.valuation_place]
  simp only [AddValuation.expNeg_apply, order_affineComap_mk]
  rfl

/-- The valuation at infinity of the pullback of `f` along `z ↦ a z` is that of `f`. -/
theorem infinityPlace_scalarFunctionFieldHom (a : ℂˣ)
    (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice)
    (f : L'.weierstrassCurve.toAffine.FunctionField) :
    L.weierstrassCurve.toAffine.infinityPlace (PeriodPair.scalarFunctionFieldHom a h f) =
      L'.weierstrassCurve.toAffine.infinityPlace f := by
  have h0 := valuation_scalarFunctionFieldHom a h 0 f
  rw [mul_zero, L.weierstrassPoint_of_mem L.lattice.zero_mem,
    L'.weierstrassPoint_of_mem L'.lattice.zero_mem, Point.zero_def,
    coe_pointEquivDegreeOnePlace_zero, Point.zero_def, coe_pointEquivDegreeOnePlace_zero,
    Place.valuation_infinity, Place.valuation_infinity] at h0
  exact h0

/-- The coordinate pullback of the scalar isogeny `z ↦ a z`. -/
noncomputable def scalarPullback (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    CoordinatePullback L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine :=
  (PeriodPair.scalarFunctionFieldHom a h).comp
    (IsScalarTower.toAlgHom ℂ L'.weierstrassCurve.toAffine.CoordinateRing
      L'.weierstrassCurve.toAffine.FunctionField)

theorem scalarPullback_apply (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice)
    (x : L'.weierstrassCurve.toAffine.CoordinateRing) :
    scalarPullback a h x = PeriodPair.scalarFunctionFieldHom a h
      (algebraMap L'.weierstrassCurve.toAffine.CoordinateRing
        L'.weierstrassCurve.toAffine.FunctionField x) := by
  simp [scalarPullback]

/-- The scalar pullback sends the point at infinity to the point at infinity. -/
theorem scalarPullback_mapsInfinity (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    (scalarPullback a h).MapsInfinity := by
  have hid := (CoordinatePullback.mapsInfinity_iff_one_lt_infinityPlace
    (CoordinatePullback.id L'.weierstrassCurve.toAffine)).1
    ((CoordinatePullback.mapsInfinity_iff _).2
      (CoordinatePullback.mapsInfinity_id L'.weierstrassCurve.toAffine))
  rw [CoordinatePullback.id_apply] at hid
  rw [CoordinatePullback.mapsInfinity_iff_one_lt_infinityPlace, scalarPullback_apply,
    infinityPlace_scalarFunctionFieldHom]
  exact hid

/-- The scalar isogeny `E_Λ → E_Λ'` of `a`, with `a Λ ⊆ Λ'`, over `ℂ`. -/
noncomputable def scalarIsogeny (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine :=
  ⟨scalarPullback a h, scalarPullback_mapsInfinity a h⟩

/-- Its function-field pullback is the analytic pullback along `z ↦ a z`. -/
theorem fieldPullback_scalarIsogeny (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    (scalarIsogeny a h).fieldPullback = PeriodPair.scalarFunctionFieldHom a h :=
  ((scalarIsogeny a h).fieldPullback_unique _ fun x ↦ (scalarPullback_apply a h x).symm).symm

/-- **The scalar isogeny acts on points by `P(z) ↦ P(a z)`.** -/
theorem pointMap_scalarIsogeny_weierstrassPoint (a : ℂˣ)
    (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) (z : ℂ) :
    (Isogeny.Hom.ofIsogeny (scalarIsogeny a h)).pointMap (L.weierstrassPoint z) =
      L'.weierstrassPoint ((a : ℂ) * z) := by
  rw [Isogeny.Hom.pointMap_ofIsogeny_eq_iff, fieldPullback_scalarIsogeny]
  have : ((L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace
      (L.weierstrassPoint z)).val.valuation.comap
      ((PeriodPair.scalarFunctionFieldHom a h : _ →ₐ[ℂ] _) : _ →+* _)) =
      (L'.weierstrassCurve.toAffine.pointEquivDegreeOnePlace
        (L'.weierstrassPoint ((a : ℂ) * z))).val.valuation := by
    ext f
    exact valuation_scalarFunctionFieldHom a h z f
  rw [this]

/-- The scalar isogeny acts on points as `PeriodPair.scalarPointHom`. -/
theorem pointMap_scalarIsogeny (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice)
    (P : L.weierstrassCurve.toAffine.Point) :
    (Isogeny.Hom.ofIsogeny (scalarIsogeny a h)).pointMap P =
      PeriodPair.scalarPointHom (a : ℂ) h P := by
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [pointMap_scalarIsogeny_weierstrassPoint, PeriodPair.scalarPointHom_weierstrassPoint]

variable (L)

/-- The algebraic endomorphism of `E_Λ` over `ℂ` given by a multiplier `α` of the lattice:
the scalar isogeny of `α` for `α ≠ 0`, and `0` for `α = 0`. -/
noncomputable def analyticEnd (α : L.lattice.leftOrder) :
    Isogeny.Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine :=
  if hα : (α : ℂ) = 0 then 0 else
    Isogeny.Hom.ofIsogeny (scalarIsogeny (Units.mk0 (α : ℂ) hα)
      (Submodule.mem_leftOrder_iff.mp α.property))

/-- **The algebraic endomorphism of `α` acts on points as the analytic endomorphism of `α`.** -/
theorem pointMap_analyticEnd (α : L.lattice.leftOrder) (P : L.weierstrassCurve.toAffine.Point) :
    (analyticEnd L α).pointMap P = L.endRingHom α P := by
  unfold analyticEnd
  split_ifs with hα
  · have : α = 0 := Subtype.ext hα
    subst this
    rw [Isogeny.Hom.zero_pointMap, map_zero]
    rfl
  · rw [pointMap_scalarIsogeny, PeriodPair.endRingHom_apply]
    rfl

theorem analyticEnd_ext {f g : Isogeny.Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine}
    (h : ∀ P, f.pointMap P = g.pointMap P) : f = g :=
  Isogeny.Hom.ext_pointMap h

/-- The multiplier ring of `Λ` acts on `E_Λ` over `ℂ` by algebraic endomorphisms. -/
noncomputable def analyticEndRingHom :
    L.lattice.leftOrder →+* Isogeny.Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine where
  toFun := analyticEnd L
  map_one' := analyticEnd_ext L fun P ↦ by
    rw [pointMap_analyticEnd, map_one, Isogeny.Hom.one_def, Isogeny.Hom.id_pointMap]
    rfl
  map_mul' α β := analyticEnd_ext L fun P ↦ by
    rw [pointMap_analyticEnd, map_mul, Isogeny.Hom.mul_def, Isogeny.Hom.comp_pointMap,
      pointMap_analyticEnd, pointMap_analyticEnd]
    rfl
  map_zero' := analyticEnd_ext L fun P ↦ by
    rw [pointMap_analyticEnd, map_zero, Isogeny.Hom.zero_pointMap]
    rfl
  map_add' α β := analyticEnd_ext L fun P ↦ by
    rw [pointMap_analyticEnd, map_add, Isogeny.Hom.add_pointMap, pointMap_analyticEnd,
      pointMap_analyticEnd]
    rfl

theorem analyticEndRingHom_injective : Function.Injective (analyticEndRingHom L) := by
  intro α β hαβ
  apply L.endRingHom_injective
  ext P
  have := congrArg (fun f ↦ Isogeny.Hom.pointMap f P) hαβ
  simpa [analyticEndRingHom, pointMap_analyticEnd] using this

/-- **The analytic complex multiplication is algebraic over `ℂ`**: the multiplier ring of `Λ`
acts faithfully on the Weierstrass curve `E_Λ` over `ℂ` by TauCeti endomorphisms, `α` acting on
points by `P(z) ↦ P(α z)`. -/
noncomputable def analyticCMAction : CMAction L.lattice.leftOrder L.weierstrassCurve.toAffine :=
  ⟨analyticEndRingHom L, analyticEndRingHom_injective L⟩

theorem analyticCMAction_pointMap_weierstrassPoint (α : L.lattice.leftOrder) (z : ℂ) :
    (analyticCMAction L α).pointMap (L.weierstrassPoint z) = L.weierstrassPoint ((α : ℂ) * z) := by
  change (analyticEnd L α).pointMap _ = _
  rw [pointMap_analyticEnd, PeriodPair.endRingHom_weierstrassPoint]

end AnalyticCM

end VasiuICM.TauCetiBridge
