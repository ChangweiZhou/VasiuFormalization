import RequestProject.Vasiu.WeierstrassCubicBothInfinityFirstOverlapChart
import RequestProject.Vasiu.WeierstrassCubicAffinePairSwap

/-! # Actual cross-minor identities on the first-affine reversed overlap

These statements hold after any further ring restriction of the actual D(v)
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


theorem bothInfinityFirstAffineToMixed_coordinates (i : Fin 3) :
    bothInfinityFirstAffineToMixed W (inputInfinityCoordinates W i) =
      InputInfinityAlgebra.coordinates (W.map (bothInfinityFirstAffineBase W))
        (bothInfinityFirstAffineInput W 0) (bothInfinityFirstAffineInput W 1)
        (bothInfinityFirstAffineInput W 2*bothInfinityFirstAffineInvT W)
        (bothInfinityFirstAffineInvT W) i := by
  have hb : (bothInfinityFirstAffineToMixed W).comp
      (algebraMap A (InputInfinityPairRing W)) = bothInfinityFirstAffineBase W :=
    RingHom.ext (bothInfinityFirstAffineToMixed_base W)
  have h := InputInfinityAlgebra.coordinates_map (K := BothInfinityFirstAffineRing W)
    (W.map (algebraMap A (InputInfinityPairRing W)))
    (inputInfinityPairLeft W (affineU W)) (inputInfinityPairLeft W (affineV W))
    (inputInfinityPairRight W (affineX W)) (inputInfinityPairRight W (affineY W))
    (bothInfinityFirstAffineToMixed W) i
  simpa only [WeierstrassCurve.map_map,hb,bothInfinityFirstAffineToMixed_left,
    bothInfinityFirstAffineToMixed_right,bothInfinityFirstAffineSecond_X,
    bothInfinityFirstAffineSecond_Y] using! h

variable {K : Type u} [CommRing K]

theorem bothInfinityFirstAffine_mappedInvT (f : BothInfinityFirstAffineRing W →+* K) :
    f (bothInfinityFirstAffineInput W 3)*f (bothInfinityFirstAffineInvT W) = 1 := by
  simpa only [RingHom.map_mul,RingHom.map_one] using!
    congrArg f (bothInfinityFirstAffineInvT_spec W)

theorem bothInfinityFirstAffine_mappedYInv (f : BothInfinityFirstAffineRing W →+* K) :
    f (bothInfinityFirstAffineCoordinates W 1)*f (bothInfinityFirstAffineYInv W) = 1 := by
  simpa only [RingHom.map_mul,RingHom.map_one] using!
    congrArg f (bothInfinityFirstAffineYInv_spec W)

/-- The normalized output is literally the original triple divided by its Y unit. -/
theorem bothInfinityFirstAffineOutput_map_form (f : BothInfinityFirstAffineRing W →+* K) :
    ![(f.comp (bothInfinityFirstAffineOutput W)) (affineU W),1,
      (f.comp (bothInfinityFirstAffineOutput W)) (affineV W)] =
      fun i => f (bothInfinityFirstAffineCoordinates W i)*f (bothInfinityFirstAffineYInv W) := by
  ext i
  fin_cases i
  · change f (bothInfinityFirstAffineOutput W (affineU W)) =
      f (bothInfinityFirstAffineCoordinates W 0)*f (bothInfinityFirstAffineYInv W)
    rw [bothInfinityFirstAffineOutput_U,RingHom.map_mul]
  · exact (bothInfinityFirstAffine_mappedYInv W f).symm
  · change f (bothInfinityFirstAffineOutput W (affineV W)) =
      f (bothInfinityFirstAffineCoordinates W 2)*f (bothInfinityFirstAffineYInv W)
    rw [bothInfinityFirstAffineOutput_V,RingHom.map_mul]

/-- All cross minors with the actual mixed-input formula vanish after restriction. -/
theorem bothInfinityFirstAffine_mixed_cross (f : BothInfinityFirstAffineRing W →+* K)
    (i j : Fin 3) :
    f (bothInfinityFirstAffineCoordinates W i)*
        (f.comp (bothInfinityFirstAffineToMixed W)) (inputInfinityCoordinates W j) =
      f (bothInfinityFirstAffineCoordinates W j)*
        (f.comp (bothInfinityFirstAffineToMixed W)) (inputInfinityCoordinates W i) := by
  have hd := bothInfinityFirstLineData_map W (K := K) (f.comp (bothInfinityFirstAffineFromD W))
  have hp := bothInfinityCoordinates_map_form W (K := K) (f.comp (bothInfinityFirstAffineFromD W))
  have hc := BothInfinityOverlapAlgebra.mixed_coordinates_cross _ _ _ _ _ _ _ _ _
    (f (bothInfinityFirstAffineInvT W)) hd (bothInfinityFirstAffine_mappedInvT W f) i j
  have hq (k : Fin 3) :
      (f.comp (bothInfinityFirstAffineToMixed W)) (inputInfinityCoordinates W k) =
        InputInfinityAlgebra.coordinates (W.map (f.comp (bothInfinityFirstAffineBase W)))
          (f (bothInfinityFirstAffineInput W 0)) (f (bothInfinityFirstAffineInput W 1))
          (f (bothInfinityFirstAffineInput W 2)*f (bothInfinityFirstAffineInvT W))
          (f (bothInfinityFirstAffineInvT W)) k := by
    rw [RingHom.comp_apply,bothInfinityFirstAffineToMixed_coordinates,
      InputInfinityAlgebra.coordinates_map (K := K),WeierstrassCurve.map_map,RingHom.map_mul]
  have hp' (k : Fin 3) : f (bothInfinityFirstAffineCoordinates W k) =
      ![f (bothInfinityFirstAffineCoordinates W 0),
        -1-(W.map (f.comp (bothInfinityFirstAffineBase W))).a₁*
          f (bothInfinityFirstAffineCoordinates W 0)-
          (W.map (f.comp (bothInfinityFirstAffineBase W))).a₃*
            f (bothInfinityFirstAffineCoordinates W 2),
        f (bothInfinityFirstAffineCoordinates W 2)] k := by
    simpa only [WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃] using! congrFun hp k
  rw [hp' i,hp' j,hq i,hq j]
  exact hc

/-- Secant and tangent cleared triples both have zero cross minors against the
new output, for any actual affine pair with these normalized input values. -/
theorem bothInfinityFirstAffine_affine_cross
    (f : BothInfinityFirstAffineRing W →+* K) (g : SecantPairRing W →+* K) (iv : K)
    (hb : ∀ a, g (algebraMap A (SecantPairRing W) a) = f (bothInfinityFirstAffineBase W a))
    (hx₁ : g (tangentPairLeft W (affineX W)) = f (bothInfinityFirstAffineInput W 0)*iv)
    (hy₁ : g (tangentPairLeft W (affineY W)) = iv)
    (hx₂ : g (tangentPairRight W (affineX W)) =
      f (bothInfinityFirstAffineInput W 2)*f (bothInfinityFirstAffineInvT W))
    (hy₂ : g (tangentPairRight W (affineY W)) = f (bothInfinityFirstAffineInvT W))
    (hvi : f (bothInfinityFirstAffineInput W 1)*iv = 1)
    (b : Bool) (i j : Fin 3) :
    f (bothInfinityFirstAffineCoordinates W i)*g (affineAdditionTriple W b j) =
      f (bothInfinityFirstAffineCoordinates W j)*g (affineAdditionTriple W b i) := by
  let V := W.map (f.comp (bothInfinityFirstAffineBase W))
  let u := f (bothInfinityFirstAffineInput W 0)
  let v := f (bothInfinityFirstAffineInput W 1)
  let s := f (bothInfinityFirstAffineInput W 2)
  let t := f (bothInfinityFirstAffineInput W 3)
  let l := (f.comp (bothInfinityFirstAffineFromD W)) (bothInfinityLineSlope W)
  let m := (f.comp (bothInfinityFirstAffineFromD W)) (bothInfinityLineIntercept W)
  let r := f (bothInfinityFirstAffineCoordinates W 0)
  let z := f (bothInfinityFirstAffineCoordinates W 2)
  let it := f (bothInfinityFirstAffineInvT W)
  have hd : BothInfinityOverlapAlgebra.LineData V u v s t l m r z :=
    bothInfinityFirstLineData_map W (K := K) (f.comp (bothInfinityFirstAffineFromD W))
  have hti : t*it = 1 := bothInfinityFirstAffine_mappedInvT W f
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
  have hp := bothInfinityCoordinates_map_form W (K := K) (f.comp (bothInfinityFirstAffineFromD W))
  have hq (k : Fin 3) : g (affineAdditionTriple W b k) =
      clearedAdditionPolynomialTriple V.a₁ V.a₂ V.a₃ (u*iv) (s*it) iv
        (g (affineAdditionDenominator W b)) (g (affineAdditionNumerator W b)) k := by
    rw [affineAdditionTriple_map]
    simp only [hb,hx₁,hy₁,hx₂]
    rfl
  have hp' (k : Fin 3) : f (bothInfinityFirstAffineCoordinates W k) =
      ![r,-1-V.a₁*r-V.a₃*z,z] k := by
    simpa only [V,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃] using! congrFun hp k
  rw [hp' i,hp' j,hq i,hq j]
  exact hc

/-- The affine-sum comparison adapter's normalized form of the same actual minors. -/
theorem bothInfinityFirstAffine_affine_normalized_cross
    (f : BothInfinityFirstAffineRing W →+* K) (g : SecantPairRing W →+* K) (iv : K)
    (hb : ∀ a, g (algebraMap A (SecantPairRing W) a) = f (bothInfinityFirstAffineBase W a))
    (hx₁ : g (tangentPairLeft W (affineX W)) = f (bothInfinityFirstAffineInput W 0)*iv)
    (hy₁ : g (tangentPairLeft W (affineY W)) = iv)
    (hx₂ : g (tangentPairRight W (affineX W)) =
      f (bothInfinityFirstAffineInput W 2)*f (bothInfinityFirstAffineInvT W))
    (hy₂ : g (tangentPairRight W (affineY W)) = f (bothInfinityFirstAffineInvT W))
    (hvi : f (bothInfinityFirstAffineInput W 1)*iv = 1)
    (b : Bool) (i j : Fin 3) :
    g (affineAdditionTriple W b i)*
        (![(f.comp (bothInfinityFirstAffineOutput W)) (affineU W),1,
          (f.comp (bothInfinityFirstAffineOutput W)) (affineV W)] j) =
      g (affineAdditionTriple W b j)*
        (![(f.comp (bothInfinityFirstAffineOutput W)) (affineU W),1,
          (f.comp (bothInfinityFirstAffineOutput W)) (affineV W)] i) := by
  have hc := bothInfinityFirstAffine_affine_cross W f g iv hb hx₁ hy₁ hx₂ hy₂ hvi b i j
  rw [bothInfinityFirstAffineOutput_map_form]
  linear_combination -f (bothInfinityFirstAffineYInv W)*hc

end VasiuICM.WeierstrassCubic
