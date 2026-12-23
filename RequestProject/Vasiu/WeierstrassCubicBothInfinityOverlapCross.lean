import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapChart
import RequestProject.Vasiu.WeierstrassCubicAffinePairSwap

/-! # Actual cross-minor identities on the second-affine overlap

These statements hold after any further ring restriction of the actual D(t)
intersection. The affine comparison requires only the literal coordinate
values of the actual affine pair map, all of which will be proved for the
localization maps in the geometric comparison.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


theorem bothInfinitySecondAffineToMixed_coordinates (i : Fin 3) :
    bothInfinitySecondAffineToMixed W (inputInfinityCoordinates W i) =
      InputInfinityAlgebra.coordinates (W.map (bothInfinitySecondAffineBase W))
        (bothInfinitySecondAffineInput W 0) (bothInfinitySecondAffineInput W 1)
        (bothInfinitySecondAffineInput W 2*bothInfinitySecondAffineInvT W)
        (bothInfinitySecondAffineInvT W) i := by
  have hb : (bothInfinitySecondAffineToMixed W).comp
      (algebraMap A (InputInfinityPairRing W)) = bothInfinitySecondAffineBase W :=
    RingHom.ext (bothInfinitySecondAffineToMixed_base W)
  have h := InputInfinityAlgebra.coordinates_map (K := BothInfinitySecondAffineRing W)
    (W.map (algebraMap A (InputInfinityPairRing W)))
    (inputInfinityPairLeft W (affineU W)) (inputInfinityPairLeft W (affineV W))
    (inputInfinityPairRight W (affineX W)) (inputInfinityPairRight W (affineY W))
    (bothInfinitySecondAffineToMixed W) i
  simpa only [WeierstrassCurve.map_map,hb,bothInfinitySecondAffineToMixed_left,
    bothInfinitySecondAffineToMixed_right,bothInfinitySecondAffineSecond_X,
    bothInfinitySecondAffineSecond_Y] using! h

variable {K : Type u} [CommRing K]

theorem bothInfinitySecondAffine_mappedInvT (f : BothInfinitySecondAffineRing W →+* K) :
    f (bothInfinitySecondAffineInput W 3)*f (bothInfinitySecondAffineInvT W) = 1 := by
  simpa only [RingHom.map_mul,RingHom.map_one] using!
    congrArg f (bothInfinitySecondAffineInvT_spec W)

theorem bothInfinitySecondAffine_mappedYInv (f : BothInfinitySecondAffineRing W →+* K) :
    f (bothInfinitySecondAffineCoordinates W 1)*f (bothInfinitySecondAffineYInv W) = 1 := by
  simpa only [RingHom.map_mul,RingHom.map_one] using!
    congrArg f (bothInfinitySecondAffineYInv_spec W)

/-- The normalized output is literally the original triple divided by its Y unit. -/
theorem bothInfinitySecondAffineOutput_map_form (f : BothInfinitySecondAffineRing W →+* K) :
    ![(f.comp (bothInfinitySecondAffineOutput W)) (affineU W),1,
      (f.comp (bothInfinitySecondAffineOutput W)) (affineV W)] =
      fun i => f (bothInfinitySecondAffineCoordinates W i)*f (bothInfinitySecondAffineYInv W) := by
  ext i
  fin_cases i
  · change f (bothInfinitySecondAffineOutput W (affineU W)) =
      f (bothInfinitySecondAffineCoordinates W 0)*f (bothInfinitySecondAffineYInv W)
    rw [bothInfinitySecondAffineOutput_U,RingHom.map_mul]
  · exact (bothInfinitySecondAffine_mappedYInv W f).symm
  · change f (bothInfinitySecondAffineOutput W (affineV W)) =
      f (bothInfinitySecondAffineCoordinates W 2)*f (bothInfinitySecondAffineYInv W)
    rw [bothInfinitySecondAffineOutput_V,RingHom.map_mul]

/-- All cross minors with the actual mixed-input formula vanish after restriction. -/
theorem bothInfinitySecondAffine_mixed_cross (f : BothInfinitySecondAffineRing W →+* K)
    (i j : Fin 3) :
    f (bothInfinitySecondAffineCoordinates W i)*
        (f.comp (bothInfinitySecondAffineToMixed W)) (inputInfinityCoordinates W j) =
      f (bothInfinitySecondAffineCoordinates W j)*
        (f.comp (bothInfinitySecondAffineToMixed W)) (inputInfinityCoordinates W i) := by
  have hd := bothInfinityLineData_map W (K := K) (f.comp (bothInfinitySecondAffineFromD W))
  have hp := bothInfinityCoordinates_map_form W (K := K) (f.comp (bothInfinitySecondAffineFromD W))
  have hc := BothInfinityOverlapAlgebra.mixed_coordinates_cross _ _ _ _ _ _ _ _ _
    (f (bothInfinitySecondAffineInvT W)) hd (bothInfinitySecondAffine_mappedInvT W f) i j
  have hq (k : Fin 3) :
      (f.comp (bothInfinitySecondAffineToMixed W)) (inputInfinityCoordinates W k) =
        InputInfinityAlgebra.coordinates (W.map (f.comp (bothInfinitySecondAffineBase W)))
          (f (bothInfinitySecondAffineInput W 0)) (f (bothInfinitySecondAffineInput W 1))
          (f (bothInfinitySecondAffineInput W 2)*f (bothInfinitySecondAffineInvT W))
          (f (bothInfinitySecondAffineInvT W)) k := by
    rw [RingHom.comp_apply,bothInfinitySecondAffineToMixed_coordinates,
      InputInfinityAlgebra.coordinates_map (K := K),WeierstrassCurve.map_map,RingHom.map_mul]
  have hp' (k : Fin 3) : f (bothInfinitySecondAffineCoordinates W k) =
      ![f (bothInfinitySecondAffineCoordinates W 0),
        -1-(W.map (f.comp (bothInfinitySecondAffineBase W))).a₁*
          f (bothInfinitySecondAffineCoordinates W 0)-
          (W.map (f.comp (bothInfinitySecondAffineBase W))).a₃*
            f (bothInfinitySecondAffineCoordinates W 2),
        f (bothInfinitySecondAffineCoordinates W 2)] k := by
    simpa only [WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃] using! congrFun hp k
  rw [hp' i,hp' j,hq i,hq j]
  exact hc

/-- Secant and tangent cleared triples both have zero cross minors against the
new output, for any actual affine pair with these normalized input values. -/
theorem bothInfinitySecondAffine_affine_cross
    (f : BothInfinitySecondAffineRing W →+* K) (g : SecantPairRing W →+* K) (iv : K)
    (hb : ∀ a, g (algebraMap A (SecantPairRing W) a) = f (bothInfinitySecondAffineBase W a))
    (hx₁ : g (tangentPairLeft W (affineX W)) = f (bothInfinitySecondAffineInput W 0)*iv)
    (hy₁ : g (tangentPairLeft W (affineY W)) = iv)
    (hx₂ : g (tangentPairRight W (affineX W)) =
      f (bothInfinitySecondAffineInput W 2)*f (bothInfinitySecondAffineInvT W))
    (hy₂ : g (tangentPairRight W (affineY W)) = f (bothInfinitySecondAffineInvT W))
    (hvi : f (bothInfinitySecondAffineInput W 1)*iv = 1)
    (b : Bool) (i j : Fin 3) :
    f (bothInfinitySecondAffineCoordinates W i)*g (affineAdditionTriple W b j) =
      f (bothInfinitySecondAffineCoordinates W j)*g (affineAdditionTriple W b i) := by
  let V := W.map (f.comp (bothInfinitySecondAffineBase W))
  let u := f (bothInfinitySecondAffineInput W 0)
  let v := f (bothInfinitySecondAffineInput W 1)
  let s := f (bothInfinitySecondAffineInput W 2)
  let t := f (bothInfinitySecondAffineInput W 3)
  let l := (f.comp (bothInfinitySecondAffineFromD W)) (bothInfinityLineSlope W)
  let m := (f.comp (bothInfinitySecondAffineFromD W)) (bothInfinityLineIntercept W)
  let r := f (bothInfinitySecondAffineCoordinates W 0)
  let z := f (bothInfinitySecondAffineCoordinates W 2)
  let it := f (bothInfinitySecondAffineInvT W)
  have hd : BothInfinityOverlapAlgebra.LineData V u v s t l m r z :=
    bothInfinityLineData_map W (K := K) (f.comp (bothInfinitySecondAffineFromD W))
  have hti : t*it = 1 := bothInfinitySecondAffine_mappedInvT W f
  have hline : m*g (affineAdditionNumerator W b)+l*g (affineAdditionDenominator W b) = 0 := by
    cases b
    · change m*g (tangentPairLeft W (affineY W)-tangentPairRight W (affineY W))+
        l*g (tangentPairLeft W (affineX W)-tangentPairRight W (affineX W)) = 0
      rw [RingHom.map_sub,RingHom.map_sub,hx₁,hy₁,hx₂,hy₂]
      exact BothInfinityOverlapAlgebra.affine_secant_line u v s t l m iv it
        hd.first hd.second hvi hti
    · simp only [affineAdditionNumerator,affineAdditionDenominator,tangentNumerator,
        tangentDenominator,RingHom.map_sub,RingHom.map_add,RingHom.map_mul,
        RingHom.map_pow,hb,hx₁,hy₁,hx₂,hy₂]
      exact BothInfinityOverlapAlgebra.affine_tangent_line V u v s t l m r z iv it hd hvi hti
  have hc := BothInfinityOverlapAlgebra.affine_coordinates_cross V u v s t l m r z iv it
    (g (affineAdditionDenominator W b)) (g (affineAdditionNumerator W b)) hd hvi hti hline i j
  have hp := bothInfinityCoordinates_map_form W (K := K) (f.comp (bothInfinitySecondAffineFromD W))
  have hq (k : Fin 3) : g (affineAdditionTriple W b k) =
      clearedAdditionPolynomialTriple V.a₁ V.a₂ V.a₃ (u*iv) (s*it) iv
        (g (affineAdditionDenominator W b)) (g (affineAdditionNumerator W b)) k := by
    rw [affineAdditionTriple_map]
    simp only [hb,hx₁,hy₁,hx₂]
    rfl
  have hp' (k : Fin 3) : f (bothInfinitySecondAffineCoordinates W k) =
      ![r,-1-V.a₁*r-V.a₃*z,z] k := by
    simpa only [V,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃] using! congrFun hp k
  rw [hp' i,hp' j,hq i,hq j]
  exact hc

/-- The affine-sum comparison adapter's normalized form of the same actual minors. -/
theorem bothInfinitySecondAffine_affine_normalized_cross
    (f : BothInfinitySecondAffineRing W →+* K) (g : SecantPairRing W →+* K) (iv : K)
    (hb : ∀ a, g (algebraMap A (SecantPairRing W) a) = f (bothInfinitySecondAffineBase W a))
    (hx₁ : g (tangentPairLeft W (affineX W)) = f (bothInfinitySecondAffineInput W 0)*iv)
    (hy₁ : g (tangentPairLeft W (affineY W)) = iv)
    (hx₂ : g (tangentPairRight W (affineX W)) =
      f (bothInfinitySecondAffineInput W 2)*f (bothInfinitySecondAffineInvT W))
    (hy₂ : g (tangentPairRight W (affineY W)) = f (bothInfinitySecondAffineInvT W))
    (hvi : f (bothInfinitySecondAffineInput W 1)*iv = 1)
    (b : Bool) (i j : Fin 3) :
    g (affineAdditionTriple W b i)*
        (![(f.comp (bothInfinitySecondAffineOutput W)) (affineU W),1,
          (f.comp (bothInfinitySecondAffineOutput W)) (affineV W)] j) =
      g (affineAdditionTriple W b j)*
        (![(f.comp (bothInfinitySecondAffineOutput W)) (affineU W),1,
          (f.comp (bothInfinitySecondAffineOutput W)) (affineV W)] i) := by
  have hc := bothInfinitySecondAffine_affine_cross W f g iv hb hx₁ hy₁ hx₂ hy₂ hvi b i j
  rw [bothInfinitySecondAffineOutput_map_form]
  linear_combination -f (bothInfinitySecondAffineYInv W)*hc

end VasiuICM.WeierstrassCubic
