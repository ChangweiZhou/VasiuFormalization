import RequestProject.Vasiu.WeierstrassCubicGeometricDrinfeldBasis
import RequestProject.Crystalline.IntrinsicDrinfeldLevelLowering

/-! # Exact combinations in geometric bases on the original curve

These identities connect modular coefficient lifting with the original
section-scaling operation used in genuine level forgetting.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.WeierstrassCubic
variable {A K : Type u} [CommRing A] [Field K] [DecidableEq K]
  (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* K)
local notation "G" => projectiveCommGroupScheme W
local notation "t" => Spec.map (CommRingCat.ofHom f)
variable {n : ℕ}
  (e : ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ (W.map f).toAffine.Point (n : ℤ))

def geometricRelativeBasisSection (z : ZMod n × ZMod n) : SchemeHomOver t (G).hom :=
  coefficientSection W f (geometricBasisSection (W.map f) e z)

theorem geometricRelativeBasisSection_nsmul (a : ℕ) (z : ZMod n × ZMod n) :
    (G).toAnthropicRelativeGroupLaw.nsmul t a (geometricRelativeBasisSection W f e z) =
      geometricRelativeBasisSection W f e (a • z) := by
  rw [geometricRelativeBasisSection, ← coefficientSection_nsmul,
    geometricBasisSection_nsmul]
  rfl

theorem geometricRelativeBasisSection_linComb (a b : ℕ) :
    (G).toAnthropicRelativeGroupLaw.linCombOver t
      (geometricRelativeBasisSection W f e (1, 0))
      (geometricRelativeBasisSection W f e (0, 1)) a b =
    geometricRelativeBasisSection W f e ((a : ZMod n), (b : ZMod n)) := by
  simp only [geometricRelativeBasisSection, ← coefficientSection_linComb,
    geometricBasisSection_linComb]

theorem geometricRelativeBasisSection_index [NeZero n]
    (hP : (schemeHomOverToOverHom (geometricRelativeBasisSection W f e (1, 0))) ^ n = 1)
    (hQ : (schemeHomOverToOverHom (geometricRelativeBasisSection W f e (0, 1))) ^ n = 1)
    (z : ZMod n × ZMod n) :
    (G).drinfeldIndexHom t
      (geometricRelativeBasisSection W f e (1, 0))
      (geometricRelativeBasisSection W f e (0, 1)) hP hQ (Multiplicative.ofAdd z) =
      schemeHomOverToOverHom (geometricRelativeBasisSection W f e z) := by
  rw [(G).drinfeldIndexHom_apply, geometricRelativeBasisSection_linComb,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem geometricRelativeBasisSection_lower_linComb
    {m : ℕ} [NeZero m] [NeZero n] (z : ZMod m × ZMod m) :
    (G).toAnthropicRelativeGroupLaw.linCombOver t
      ((G).toAnthropicRelativeGroupLaw.nsmul t (n / m)
        (geometricRelativeBasisSection W f e (1, 0)))
      ((G).toAnthropicRelativeGroupLaw.nsmul t (n / m)
        (geometricRelativeBasisSection W f e (0, 1))) z.1.val z.2.val =
      geometricRelativeBasisSection W f e
        (DrinfeldIndex.lower (n := n) z.1, DrinfeldIndex.lower (n := n) z.2) := by
  rw [(G).toAnthropicRelativeGroupLaw_linComb_scaled,
    geometricRelativeBasisSection_linComb]
  rfl

end VasiuICM.WeierstrassCubic
