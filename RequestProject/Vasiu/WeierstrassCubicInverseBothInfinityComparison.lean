import RequestProject.Vasiu.WeierstrassCubicInverseLineAlgebra
import RequestProject.Vasiu.WeierstrassCubicProjectiveNegationOrigin
import RequestProject.Vasiu.WeierstrassCubicBothInfinityCommutativity

/-! # Inverse inputs on the genuine both-infinite addition chart -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem bothInfinity_inverse_output_ringHom {R : Type u} [CommRing R]
    (f : BothInfinityRing W →+* R) (g : NegationYRing W →+* R)
    (hleft : f.comp (bothInfinityInputLeft W) = g.comp (negationYMap W))
    (hright : f.comp (bothInfinityInputRight W) = g.comp (negationYOutput W)) :
    f.comp (bothInfinitySumRingHom W) =
      (f.comp (bothInfinityBaseMap W)).comp (yOriginRingHom W) := by
  let fD := f.comp (algebraMap (BothInfinityDRing W) (BothInfinityRing W))
  let b := fD.comp (bothInfinityDBase W)
  let u := fD (bothInfinityDInput W 0)
  let v := fD (bothInfinityDInput W 1)
  let s := fD (bothInfinityDInput W 2)
  let t := fD (bothInfinityDInput W 3)
  let n := g (negationYN W)
  have hb : b = g.comp (negationYBase W) := by
    apply RingHom.ext
    intro a
    have he := RingHom.congr_fun hleft ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
    change fD (bothInfinityDInputLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _ at he
    rw [bothInfinityDInputLeft_base] at he
    exact he
  have hu0 : u = g (negationYU W) := RingHom.congr_fun hleft (affineU W)
  have hv0 : v = g (negationYV W) := RingHom.congr_fun hleft (affineV W)
  have hs : s = g (negationYU W)*g (negationYInv W) := by
    simpa only [RingHom.comp_apply, negationYOutput_U, map_mul] using!
      RingHom.congr_fun hright (affineU W)
  have ht : t = g (negationYV W)*g (negationYInv W) := by
    simpa only [RingHom.comp_apply, negationYOutput_V, map_mul] using!
      RingHom.congr_fun hright (affineV W)
  have hn : n = -1-(W.map b).a₁*u-(W.map b).a₃*v := by
    have he := congrArg g (negationYN_formula W)
    simp only [RingHom.map_sub g, RingHom.map_neg g, RingHom.map_one g,
      RingHom.map_mul g] at he
    rw [← hu0, ← hv0] at he
    simpa only [WeierstrassCurve.map, hb, RingHom.comp_apply] using! he
  have hni : n*g (negationYInv W) = 1 := by
    simpa only [map_mul, map_one] using! congrArg g (negationYInv_spec W)
  have hu : s*n = u := by rw [hs, hu0]; linear_combination g (negationYU W)*hni
  have hv : t*n = v := by rw [ht, hv0]; linear_combination g (negationYV W)*hni
  have hline := bothInfinityLineData_map W fD
  have hq : BothInfinityAlgebra.equation (W.map b) s t = 0 := by
    dsimp only [s, t, b]
    rw [hline.second, BothInfinityAlgebra.equation_line, hline.quadratic,
      hline.linear, hline.constant]
    ring
  have hi : BothInfinityAlgebra.differenceDenominator (W.map b) u v t*
      fD (bothInfinityDAInv W) = 1 := by
    simpa [BothInfinityAlgebra.differenceDenominator, WeierstrassCurve.map,
      b, u, v, t, RingHom.comp_apply] using congrArg fD (bothInfinityD_A_inverse W)
  have hm : fD (bothInfinityLineIntercept W) = 0 := by
    have he := BothInfinityOverlapAlgebra.inverse_intercept (W.map b) u v s t n
      (fD (bothInfinityDAInv W)) hq hn hu hv hi
    simpa [bothInfinityLineIntercept, bothInfinityLineSlope,
      BothInfinityAlgebra.differenceNumerator, WeierstrassCurve.map,
      b, u, s, t, RingHom.comp_apply] using he
  have hj : BothInfinityAlgebra.leadingDenominator (W.map b)
      (fD (bothInfinityLineSlope W))*fD (bothInfinityDInv W) = 1 := by
    simpa [BothInfinityAlgebra.leadingDenominator, BothInfinityAlgebra.differenceNumerator,
      WeierstrassCurve.map, bothInfinityLineSlope, b, RingHom.comp_apply] using
      congrArg fD (bothInfinityD_D_inverse W)
  have hnu : s*(-1-(W.map b).a₁*u-(W.map b).a₃*v) = u := by rw [← hn]; exact hu
  obtain ⟨hx, hz⟩ := BothInfinityOverlapAlgebra.LineData.inverse_third_zero
    _ _ _ _ _ _ _ _ _ _ hline hm hnu hj
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change f (bothInfinitySumRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
        f (bothInfinityBaseMap W (yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)))
      rw [bothInfinitySumRingHom_base, yOriginRingHom_base]
    · change f (bothInfinitySumRingHom W (affineU W)) = _
      rw [bothInfinitySumRingHom_U, bothInfinityOutput, map_mul]
      change fD (bothInfinityCoordinates W 0)*_ =
        f (bothInfinityBaseMap W (yOriginRingHom W (affineU W)))
      rw [hx, zero_mul, yOriginRingHom_U, map_zero, map_zero]
  · change f (bothInfinitySumRingHom W (affineV W)) = _
    rw [bothInfinitySumRingHom_V, bothInfinityOutput, map_mul]
    change fD (bothInfinityCoordinates W 2)*_ =
      f (bothInfinityBaseMap W (yOriginRingHom W (affineV W)))
    rw [hz, zero_mul, yOriginRingHom_V, map_zero, map_zero]

theorem bothInfinitySum_inverse {T : Scheme.{u}}
    (l : T ⟶ bothInfinityScheme W) (q : T ⟶ negationYScheme W)
    (hleft : l ≫ bothInfinityOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) = q ≫ negationYInclusion W)
    (hright : l ≫ bothInfinityOpenInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) =
        q ≫ negationY W ≫ negationYInclusion W) :
    l ≫ bothInfinitySum W = l ≫ bothInfinityOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W ≫ yOriginSection W := by
  apply T.affineOpenCover.openCover.hom_ext
  intro k
  let f := Spec.preimage (T.affineOpenCover.f k ≫ l)
  let g := Spec.preimage (T.affineOpenCover.f k ≫ q)
  have hf : Spec.map f = T.affineOpenCover.f k ≫ l := Spec.map_preimage _
  have hg : Spec.map g = T.affineOpenCover.f k ≫ q := Spec.map_preimage _
  have hl : f.hom.comp (bothInfinityInputLeft W) = g.hom.comp (negationYMap W) := by
    have he := congrArg (fun a => T.affineOpenCover.f k ≫ a) hleft
    rw [bothInfinityOpenInclusion_fst, negationYInclusion] at he
    have he' : Spec.map f ≫ Spec.map (CommRingCat.ofHom (bothInfinityInputLeft W)) =
        Spec.map g ≫ Spec.map (CommRingCat.ofHom (negationYMap W)) := by
      apply (cancel_mono (inputYChartInclusion W)).mp
      simpa only [hf, hg, Category.assoc] using! he
    simp only [← Spec.map_comp] at he'
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he')
  have hr : f.hom.comp (bothInfinityInputRight W) = g.hom.comp (negationYOutput W) := by
    have he := congrArg (fun a => T.affineOpenCover.f k ≫ a) hright
    rw [bothInfinityOpenInclusion_snd, negationYInclusion, negationY] at he
    have hn : Spec.map (CommRingCat.ofHom (negationYEnd W)) ≫
        Spec.map (CommRingCat.ofHom (negationYMap W)) =
          Spec.map (CommRingCat.ofHom (negationYOutput W)) := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext (negationYEnd_map W)
    have he' : Spec.map f ≫ Spec.map (CommRingCat.ofHom (bothInfinityInputRight W)) =
        Spec.map g ≫ Spec.map (CommRingCat.ofHom (negationYOutput W)) := by
      apply (cancel_mono (inputYChartInclusion W)).mp
      simpa only [hf, hg, Category.assoc, ← hn] using! he
    simp only [← Spec.map_comp] at he'
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he')
  have hs : Spec.map f ≫ bothInfinitySum W =
      Spec.map f ≫ Spec.map (CommRingCat.ofHom (bothInfinityBaseMap W)) ≫ yOriginSection W := by
    simp only [bothInfinitySum, yOriginSection, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (f.hom.comp (bothInfinitySumRingHom W))) ≫ _ =
      Spec.map (CommRingCat.ofHom ((f.hom.comp (bothInfinityBaseMap W)).comp (yOriginRingHom W))) ≫ _
    rw [bothInfinity_inverse_output_ringHom W f.hom g.hom hl hr]
  rw [← bothInfinityOpenInclusion_over] at hs
  simpa only [hf, Category.assoc] using! hs

end VasiuICM.WeierstrassCubic
