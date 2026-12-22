import RequestProject.Vasiu.WeierstrassCubicInputYZTransition
import RequestProject.Vasiu.WeierstrassCubicClearedCrossIdentities

/-! # Equality of normalized Y and Z chart morphisms

These adapters compare actual maps into the original cubic. Their hypotheses
are ring-coordinate equations and cross minors; they assume no scheme-map
compatibility, intersection universal property, or density condition.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)
variable {R : Type u} [CommRing R]

theorem normalizedYY_compare
    (P Q : Fin 3 → R) (s t : R)
    (hs : P 1 * s = 1) (ht : Q 1 * t = 1)
    (hc : ∀ i j, P i * Q j = P j * Q i)
    (f g : YAffineRing W →+* R)
    (hb : ∀ a, f ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      g ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
    (fx : f (affineU W) = P 0 * s) (fz : f (affineV W) = P 2 * s)
    (gx : g (affineU W) = Q 0 * t) (gz : g (affineV W) = Q 2 * t) :
    Spec.map (CommRingCat.ofHom f) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι =
      Spec.map (CommRingCat.ofHom g) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι := by
  have hfg : f = g := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        exact hb a
      · change f (affineU W) = g (affineU W)
        rw [fx, gx]
        exact clearedCross_normalize _ _ _ _ s t (hc 0 1) hs ht
    · change f (affineV W) = g (affineV W)
      rw [fz, gz]
      exact clearedCross_normalize _ _ _ _ s t (hc 2 1) hs ht
  rw [hfg]

theorem normalizedZZ_compare
    (P Q : Fin 3 → R) (s t : R)
    (hs : P 2 * s = 1) (ht : Q 2 * t = 1)
    (hc : ∀ i j, P i * Q j = P j * Q i)
    (f g : AffineCoordinateRing W →+* R)
    (hb : ∀ a, f (algebraMap A (AffineCoordinateRing W) a) =
      g (algebraMap A (AffineCoordinateRing W) a))
    (fx : f (affineX W) = P 0 * s) (fy : f (affineY W) = P 1 * s)
    (gx : g (affineX W) = Q 0 * t) (gy : g (affineY W) = Q 1 * t) :
    Spec.map (CommRingCat.ofHom f) ≫ affineChartInclusion W =
      Spec.map (CommRingCat.ofHom g) ≫ affineChartInclusion W := by
  have hfg : f = g := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        exact hb a
      · change f (affineX W) = g (affineX W)
        rw [fx, gx]
        exact clearedCross_normalize _ _ _ _ s t (hc 0 2) hs ht
    · change f (affineY W) = g (affineY W)
      rw [fy, gy]
      exact clearedCross_normalize _ _ _ _ s t (hc 1 2) hs ht
  rw [hfg]

private theorem normalized_mixed_inverse {S : Type*} [CommRing S]
    (P Q : Fin 3 → S) (s t : S)
    (hs : P 1 * s = 1) (ht : Q 2 * t = 1)
    (hc : P 2 * Q 1 = P 1 * Q 2) :
    (Q 1 * t) * (P 2 * s) = 1 := by
  linear_combination s * t * hc + Q 2 * t * hs + ht

private theorem normalized_mixed_x {S : Type*} [CommRing S]
    (P Q : Fin 3 → S) (s t : S)
    (ht : Q 2 * t = 1) (hc : P 0 * Q 2 = P 2 * Q 0) :
    P 0 * s = (Q 0 * t) * (P 2 * s) := by
  linear_combination s * t * hc - P 0 * s * ht

private theorem normalized_dehom_x : dehomCubic W (coord W 0) = affineX W := by
  simp [coord, affineX, dehomogenize]

private theorem normalized_dehom_y : dehomCubic W (coord W 1) = affineY W := by
  simp [coord, affineY, dehomogenize]

private theorem normalized_dehom_z : dehomCubic W (coord W 2) = 1 := by
  simp [coord, dehomogenize]

private theorem normalized_dehom_base (a : A) :
    dehomCubic W (quotientMap W (MvPolynomial.C a)) =
      algebraMap A (AffineCoordinateRing W) a := by
  simp only [dehomCubic_quotientMap, dehomogenize, MvPolynomial.eval₂Hom_C,
    RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (affineIdeal W)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

theorem normalizedYZ_compare
    (P Q : Fin 3 → R) (s t : R)
    (hs : P 1 * s = 1) (ht : Q 2 * t = 1)
    (hc : ∀ i j, P i * Q j = P j * Q i)
    (f : YAffineRing W →+* R) (g : AffineCoordinateRing W →+* R)
    (hb : ∀ a, f ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      g (algebraMap A (AffineCoordinateRing W) a))
    (fx : f (affineU W) = P 0 * s) (fz : f (affineV W) = P 2 * s)
    (gx : g (affineX W) = Q 0 * t) (gy : g (affineY W) = Q 1 * t) :
    Spec.map (CommRingCat.ofHom f) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι =
      Spec.map (CommRingCat.ofHom g) ≫ affineChartInclusion W := by
  let φ := g.comp (dehomCubic W)
  have hx : φ (coord W 0) = g (affineX W) := by
    simp only [φ, RingHom.comp_apply, normalized_dehom_x]
  have hy : φ (coord W 1) = g (affineY W) := by
    simp only [φ, RingHom.comp_apply, normalized_dehom_y]
  have hz : φ (coord W 2) = 1 := by
    simp only [φ, RingHom.comp_apply, normalized_dehom_z, map_one]
  have hb' : ∀ a, φ (quotientMap W (MvPolynomial.C a)) =
      g (algebraMap A (AffineCoordinateRing W) a) := by
    intro a
    simp only [φ, RingHom.comp_apply, normalized_dehom_base]
  apply inputYz_compare W φ (P 2 * s) 1
      (by
        change φ (coord W 1) * (P 2 * s) = 1
        rw [hy, gy]
        exact normalized_mixed_inverse P Q s t hs ht (hc 2 1))
      (by
        change φ (coord W 2) * 1 = 1
        rw [hz, mul_one]) f g
  · intro a
    rw [hb', hb]
  · rw [fx, hx, gx]
    exact normalized_mixed_x P Q s t ht (hc 0 2)
  · rw [fz, hz, one_mul]
  · intro a
    rw [hb']
  · rw [hx, mul_one]
  · rw [hy, mul_one]

end VasiuICM.WeierstrassCubic
