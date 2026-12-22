import RequestProject.Crystalline.IntrinsicDrinfeldLevelLowering
import RequestProject.Vasiu.WeierstrassCubicGeometricBasisCombinations
import RequestProject.Crystalline.IntrinsicDrinfeldBasisChange
import RequestProject.Crystalline.DrinfeldLinearEquivLifting

/-! # Lifting a prescribed genuine geometric lower-level basis

An arbitrary upper torsion basis supplies a lower basis. The unique change
of coordinates from that basis to the prescribed one is an invertible modular
matrix. The licensed matrix lift and the exact scalar/reduction identity then
lift the prescribed pair under the original level-forgetting operation.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.WeierstrassCubic
variable {A K : Type u} [CommRing A] [Field K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* K)
local notation "G" => projectiveCommGroupScheme W
local notation "t" => Spec.map (CommRingCat.ofHom f)

/-- Every prescribed lower divisor basis lifts under actual section scaling.
No coprimality between the lower level and the quotient is assumed. -/
theorem exists_geometricDrinfeldBasis_lifting
    {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (hnK : (n : K) ≠ 0)
    [IsSeparated (G).hom] [SmoothOfRelativeDimension 1 (G).hom]
    [IsFinite ((G).torsion n).hom]
    [Etale ((G).torsion m).hom] [Etale ((G).torsion n).hom]
    (P Q : SchemeHomOver t (G).hom) (hPQ : (G).IsDrinfeldBasisOver m t P Q) :
    ∃ U V : SchemeHomOver t (G).hom,
      (G).IsDrinfeldBasisOver n t U V ∧
      (G).toAnthropicRelativeGroupLaw.nsmul t (n / m) U = P ∧
      (G).toAnthropicRelativeGroupLaw.nsmul t (n / m) V = Q := by
  obtain ⟨e⟩ := nonempty_geometricTorsionBasis (W.map f) hnK
  let s := geometricRelativeBasisSection W f e
  have h0 : (G).IsDrinfeldBasisOver n t (s (1, 0)) (s (0, 1)) :=
    geometricTorsionBasis_isDrinfeldBasis W f n e
  let Pm := (G).toAnthropicRelativeGroupLaw.nsmul t (n / m) (s (1, 0))
  let Qm := (G).toAnthropicRelativeGroupLaw.nsmul t (n / m) (s (0, 1))
  have hl : (G).IsDrinfeldBasisOver m t Pm Qm := h0.lower_schemeTest (G) t hm hn hmn
  let a := (G).drinfeldBasisChangeLinearEquiv t hl hPQ hm
  obtain ⟨b, hb1, hb2⟩ := DrinfeldIndex.exists_linearEquiv_lift_generators hmn a
  let e' := b.toAddEquiv.trans e
  let s' := geometricRelativeBasisSection W f e'
  have hnew : (G).IsDrinfeldBasisOver n t (s' (1, 0)) (s' (0, 1)) :=
    geometricTorsionBasis_isDrinfeldBasis W f n e'
  have hcoord (z : ZMod m × ZMod m) :
      (G).toAnthropicRelativeGroupLaw.linCombOver t Pm Qm z.1.val z.2.val =
        s (DrinfeldIndex.lower (n := n) z.1, DrinfeldIndex.lower (n := n) z.2) :=
    geometricRelativeBasisSection_lower_linComb W f e z
  have hchange (z : ZMod m × ZMod m) :
      s (DrinfeldIndex.lower (n := n) (a z).1, DrinfeldIndex.lower (n := n) (a z).2) =
        (G).toAnthropicRelativeGroupLaw.linCombOver t P Q z.1.val z.2.val := by
    apply (schemeHomOverEquivOverHom t (G).hom).injective
    have hh := (G).drinfeldBasisChange_evaluation t hl hPQ hm z
    rw [(G).drinfeldIndexHom_apply, (G).drinfeldIndexHom_apply, hcoord] at hh
    exact hh
  have hs' (z : ZMod n × ZMod n) : s' z = s (b z) := rfl
  have hscale (z : ZMod n × ZMod n) :
      (G).toAnthropicRelativeGroupLaw.nsmul t (n / m) (s' z) =
        s (DrinfeldIndex.lower (n := n) (DrinfeldIndex.reducePair hmn (b z)).1,
          DrinfeldIndex.lower (n := n) (DrinfeldIndex.reducePair hmn (b z)).2) := by
    rw [hs']
    change (G).toAnthropicRelativeGroupLaw.nsmul t (n / m)
      (geometricRelativeBasisSection W f e (b z)) = _
    rw [geometricRelativeBasisSection_nsmul]
    exact congrArg s (DrinfeldIndex.lower_castHom_pair hmn (b z)).symm
  letI : Fact (1 < m) := ⟨by omega⟩
  refine ⟨s' (1, 0), s' (0, 1), hnew, ?_, ?_⟩
  · rw [hscale, hb1]
    simpa only [Prod.fst, Prod.snd, ZMod.val_one, ZMod.val_zero,
      RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
      RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.mul_one] using hchange (1, 0)
  · rw [hscale, hb2]
    simpa only [Prod.fst, Prod.snd, ZMod.val_one, ZMod.val_zero,
      RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
      RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.one_mul] using hchange (0, 1)

end VasiuICM.WeierstrassCubic
