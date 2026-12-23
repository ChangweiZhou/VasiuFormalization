import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra
import Mathlib.RingTheory.Flat.Stability

/-! # Flatness of the actual Y-coordinate ring over the coefficient ring

A second presentation treats U as the root of a monic cubic over A[V].
The two quotient-ring maps are proved inverse on the original coordinates.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


def ySwappedPolynomial : A[X][X] :=
  Cubic.toPoly ⟨1,Polynomial.C W.a₂*Polynomial.X,
    Polynomial.C W.a₄*Polynomial.X^2-Polynomial.C W.a₁*Polynomial.X,
    Polynomial.C W.a₆*Polynomial.X^3-Polynomial.C W.a₃*Polynomial.X^2-Polynomial.X⟩

theorem ySwappedPolynomial_monic : (ySwappedPolynomial W).Monic :=
  Cubic.monic_of_a_eq_one'

abbrev YSwappedRing := AdjoinRoot (ySwappedPolynomial W)

def ySwappedBase : A →+* YSwappedRing W :=
  (AdjoinRoot.of (ySwappedPolynomial W)).comp Polynomial.C

def ySwappedU : YSwappedRing W := AdjoinRoot.root (ySwappedPolynomial W)
def ySwappedV : YSwappedRing W := AdjoinRoot.of (ySwappedPolynomial W) Polynomial.X

private theorem ySwapped_relation_iff {R : Type u} [CommRing R]
    (b : A →+* R) (u v : R) :
    (ySwappedPolynomial W).eval₂ (Polynomial.eval₂RingHom b v) u = 0 ↔
      (W.map b).toProjective.Equation ![u,1,v] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [WeierstrassCurve.Projective.fin3_def_ext,one_pow,one_mul,mul_one]
  simp [ySwappedPolynomial,Cubic.toPoly,WeierstrassCurve.map]
  have hX : (Polynomial.eval₂RingHom b v) Polynomial.X = v := Polynomial.eval₂_X _ _
  constructor <;> intro h <;>
    simp only [Polynomial.eval₂_pow,Polynomial.eval₂_C,hX] at h ⊢ <;>
    linear_combination -h

def ySwappedToOriginal : YSwappedRing W →+* YAffineRing W :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) (affineV W))
    (affineU W) ((ySwapped_relation_iff W _ _ _).mpr (by
      simpa only [RingHom.id_comp,RingHom.id_apply] using!
        yCoordinateRing_equation_map W (RingHom.id (YAffineRing W))))

@[simp] theorem ySwappedToOriginal_U : ySwappedToOriginal W (ySwappedU W) = affineU W :=
  AdjoinRoot.lift_root _
@[simp] theorem ySwappedToOriginal_of (p : A[X]) :
    ySwappedToOriginal W (AdjoinRoot.of (ySwappedPolynomial W) p) =
      Polynomial.eval₂ ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) (affineV W) p :=
  AdjoinRoot.lift_of _
@[simp] theorem ySwappedToOriginal_V : ySwappedToOriginal W (ySwappedV W) = affineV W := by
  rw [ySwappedV,ySwappedToOriginal_of,Polynomial.eval₂_X]
@[simp] theorem ySwappedToOriginal_base (a : A) :
    ySwappedToOriginal W (ySwappedBase W a) = (algebraMap A (YAffineRing W) : A →+* YAffineRing W) a := by
  change ySwappedToOriginal W (AdjoinRoot.of (ySwappedPolynomial W) (Polynomial.C a)) = _
  rw [ySwappedToOriginal_of,Polynomial.eval₂_C]

private theorem ySwapped_equation :
    (W.map (ySwappedBase W)).toProjective.Equation ![ySwappedU W,1,ySwappedV W] := by
  apply (ySwapped_relation_iff W _ _ _).mp
  have he : Polynomial.eval₂RingHom (ySwappedBase W) (ySwappedV W) =
      AdjoinRoot.of (ySwappedPolynomial W) := by
    apply Polynomial.ringHom_ext
    · intro a
      exact Polynomial.eval₂_C _ _
    · exact Polynomial.eval₂_X _ _
  change (ySwappedPolynomial W).eval₂ (Polynomial.eval₂RingHom (ySwappedBase W) (ySwappedV W))
    (AdjoinRoot.root (ySwappedPolynomial W)) = 0
  rw [he]
  exact AdjoinRoot.eval₂_root _

def yOriginalToSwapped : YAffineRing W →+* YSwappedRing W :=
  negationYLift W (ySwappedBase W) (ySwappedU W) (ySwappedV W) (ySwapped_equation W)

@[simp] theorem yOriginalToSwapped_U : yOriginalToSwapped W (affineU W) = ySwappedU W :=
  negationYLift_U ..
@[simp] theorem yOriginalToSwapped_V : yOriginalToSwapped W (affineV W) = ySwappedV W :=
  negationYLift_V ..
@[simp] theorem yOriginalToSwapped_base (a : A) :
    yOriginalToSwapped W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = ySwappedBase W a :=
  negationYLift_base ..

theorem ySwappedToOriginal_left_inv :
    (yOriginalToSwapped W).comp (ySwappedToOriginal W) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change yOriginalToSwapped W (ySwappedToOriginal W (ySwappedBase W a)) = ySwappedBase W a
      rw [ySwappedToOriginal_base,yOriginalToSwapped_base]
    · change yOriginalToSwapped W (ySwappedToOriginal W (ySwappedV W)) = ySwappedV W
      rw [ySwappedToOriginal_V,yOriginalToSwapped_V]
  · change yOriginalToSwapped W (ySwappedToOriginal W (ySwappedU W)) = ySwappedU W
    rw [ySwappedToOriginal_U,yOriginalToSwapped_U]

theorem ySwappedToOriginal_right_inv :
    (ySwappedToOriginal W).comp (yOriginalToSwapped W) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change ySwappedToOriginal W (yOriginalToSwapped W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
        (algebraMap A (YAffineRing W) : A →+* YAffineRing W) a
      rw [yOriginalToSwapped_base,ySwappedToOriginal_base]
    · change ySwappedToOriginal W (yOriginalToSwapped W (affineU W)) = affineU W
      rw [yOriginalToSwapped_U,ySwappedToOriginal_U]
  · change ySwappedToOriginal W (yOriginalToSwapped W (affineV W)) = affineV W
    rw [yOriginalToSwapped_V,ySwappedToOriginal_V]

def ySwappedRingEquiv : YSwappedRing W ≃+* YAffineRing W where
  __ := ySwappedToOriginal W
  invFun := yOriginalToSwapped W
  left_inv := DFunLike.congr_fun (ySwappedToOriginal_left_inv W)
  right_inv := DFunLike.congr_fun (ySwappedToOriginal_right_inv W)

/-- The actual Y ring is flat over A; no ellipticity or reducedness is used. -/
theorem yAffineRing_flat_over_base : Module.Flat A (YAffineRing W) := by
  letI : Module.Free A[X] (YSwappedRing W) :=
    (ySwappedPolynomial_monic W).free_adjoinRoot
  letI : Module.Flat A (YSwappedRing W) :=
    Module.Flat.trans A A[X] (YSwappedRing W)
  let e : YSwappedRing W ≃ₐ[A] YAffineRing W :=
    { __ := ySwappedRingEquiv W
      commutes' := fun a => by
        change ySwappedToOriginal W (ySwappedBase W a) = (algebraMap A (YAffineRing W) : A →+* YAffineRing W) a
        exact ySwappedToOriginal_base W a }
  exact Module.Flat.of_linearEquiv e.toLinearEquiv.symm

end VasiuICM.WeierstrassCubic
