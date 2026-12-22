import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Intermediate varying-source square receiver. Actual marked-family and
section comparisons are explicit here; coefficient/classifier compatibility
is DERIVED, not an additional input. Original-stage applications must produce
those geometric comparisons from the actual cyclic quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

theorem classifierPrescribedPoint_varyingSource_square
    (R0 : Type) [CommRing R0] {T S : Type} [CommRing T] [CommRing S]
    [Algebra R0 T] [Algebra R0 S]
    (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily S) (phi : T →ₐ[R0] S)
    (e : L.family.carrier ≅ (M.baseChange phi.toRingHom).family.carrier)
    (he : OriginalMarkedCarrierComparison L.family (M.baseChange phi.toRingHom).family
      L.first L.second (M.baseChange phi.toRingHom).first (M.baseChange phi.toRingHom).second e)
    {i j : UnitDrinfeldLevel R0} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R0 i) (E : OriginalPrescribedDrinfeldAlgebra R0 j)
    (U₀ V₀ : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (U V : SchemeHomOver (𝟙 (Spec (.of S))) L.family.hom)
    (hU : (L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/i.val) U).val ≫ e.hom =
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi.toRingHom)) U₀).val)
    (hV : (L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (j.val/i.val) V).val ≫ e.hom =
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi.toRingHom)) V₀).val)
    (l : Spec (.of T) ⟶ Spec (.of D.carrier)) (u : Spec (.of S) ⟶ Spec (.of E.carrier))
    (hl : l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))
    (hu : u ≫ E.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 L).toRingHom))
    (hlP : l ≫ D.first.val = (classifierProjectedSection R0 M U₀).val)
    (hlQ : l ≫ D.second.val = (classifierProjectedSection R0 M V₀).val)
    (huP : u ≫ E.first.val = (classifierProjectedSection R0 L U).val)
    (huQ : u ≫ E.second.val = (classifierProjectedSection R0 L V).val) :
    u ≫ originalPrescribedDrinfeldTransitionMap R0 hij hthree D E =
      Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ l := by
  let k := Spec.map (CommRingCat.ofHom phi.toRingHom)
  let G := (universalAbelianScheme R0).toCommGroupSchemeOver
  have hc : classifierAlgHom R0 L = phi.comp (classifierAlgHom R0 M) :=
    ((classifierAlgHom_eq_iff R0 L (M.baseChange phi.toRingHom)).2 ⟨e,he⟩).trans
      (classifierAlgHom_baseChange R0 M phi)
  have hcs : Spec.map (CommRingCat.ofHom (classifierAlgHom R0 L).toRingHom) =
      k ≫ Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) := by
    rw [hc,nativeAlgHomSpec_comp]
  have hUP : (classifierProjectedSection R0 L U).val ≫ G.mulByN (j.val/i.val) =
      k ≫ (classifierProjectedSection R0 M U₀).val := by
    rw [← G.native_nsmul_val,← classifierProjected_nsmul]
    exact (classifierProjectedSection_markedIso R0 L (M.baseChange phi.toRingHom) e he _ _ hU).trans
      (classifierProjectedSection_baseChange R0 M phi U₀)
  have hVQ : (classifierProjectedSection R0 L V).val ≫ G.mulByN (j.val/i.val) =
      k ≫ (classifierProjectedSection R0 M V₀).val := by
    rw [← G.native_nsmul_val,← classifierProjected_nsmul]
    exact (classifierProjectedSection_markedIso R0 L (M.baseChange phi.toRingHom) e he _ _ hV).trans
      (classifierProjectedSection_baseChange R0 M phi V₀)
  letI : Algebra (CoordinateRing R0) S := (classifierAlgHom R0 L).toRingHom.toAlgebra
  apply D.points_ext
    (u ≫ originalPrescribedDrinfeldTransitionMap R0 hij hthree D E) (k ≫ l)
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_over]
    exact hu
  · rw [Category.assoc,hl]
    exact hcs.symm
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_first,
      G.native_nsmul_val,← Category.assoc,huP,Category.assoc,hlP]
    exact hUP
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_second,
      G.native_nsmul_val,← Category.assoc,huQ,Category.assoc,hlQ]
    exact hVQ

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierPrescribedPoint_varyingSource_square
