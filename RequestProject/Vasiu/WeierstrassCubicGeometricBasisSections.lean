import RequestProject.Vasiu.WeierstrassCubicIntrinsicFieldTorsion
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionBasis
import RequestProject.Crystalline.DrinfeldIndexArithmetic

/-! # Actual kernel sections from the geometric torsion group basis

The licensed group-structure theorem supplies an additive basis, using the
cardinality of every divisor torsion subgroup. The existing projective point
comparison then realizes its linear combinations on the literal kernel.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.WeierstrassCubic

variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
local notation "S" => Spec (CommRingCat.of F)
local notation "G" => projectiveCommGroupScheme W

/-- The existing affine torsion group is the two-generator constant group. -/
theorem nonempty_geometricTorsionBasis [IsAlgClosed F] {n : ℕ} (hn : (n : F) ≠ 0) :
    Nonempty (ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ W.toAffine.Point (n : ℤ)) := by
  simpa only [WeierstrassCurve.baseChange, Algebra.algebraMap_self,
    WeierstrassCurve.map_id] using
    (VasiuFLT.DivisionPolynomialTorsion.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
      (F := F) (K := F) W hn)

variable {n : ℕ}
  (e : ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ W.toAffine.Point (n : ℤ))

/-- The original projective section associated to an index in the torsion basis. -/
def geometricBasisSection (z : ZMod n × ZMod n) : SchemeHomOver (𝟙 S) (G).hom :=
  affinePointToSection W (e z).1

theorem geometricBasisSection_add (z w : ZMod n × ZMod n) :
    (G).toAnthropicRelativeGroupLaw.mul (𝟙 S)
      (geometricBasisSection W e z) (geometricBasisSection W e w) =
        geometricBasisSection W e (z + w) := by
  simp only [geometricBasisSection, affinePointToSection_add, map_add, Submodule.coe_add]

theorem geometricBasisSection_nsmul (m : ℕ) (z : ZMod n × ZMod n) :
    (G).toAnthropicRelativeGroupLaw.nsmul (𝟙 S) m (geometricBasisSection W e z) =
      geometricBasisSection W e (m • z) := by
  simp only [geometricBasisSection, affinePointToSection_nsmul, map_nsmul]
  rfl

theorem geometricBasisSection_linComb (a b : ℕ) :
    (G).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S)
      (geometricBasisSection W e (1, 0)) (geometricBasisSection W e (0, 1)) a b =
        geometricBasisSection W e ((a : ZMod n), (b : ZMod n)) := by
  rw [RelativeGroupLaw.linCombOver, geometricBasisSection_nsmul,
    geometricBasisSection_nsmul, geometricBasisSection_add]
  congr 1
  ext <;> simp [nsmul_eq_mul]

theorem geometricBasisSection_basisTuple [NeZero n] (z : ZMod n × ZMod n) :
    (G).toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S)
      (geometricBasisSection W e (1, 0)) (geometricBasisSection W e (0, 1))
      (DrinfeldIndex.pairEquiv z) = (geometricBasisSection W e z).1 := by
  simp only [RelativeGroupLaw.basisTupleOver, DrinfeldIndex.pairEquiv_val_div,
    DrinfeldIndex.pairEquiv_val_mod, geometricBasisSection_linComb,
    ZMod.natCast_zmod_val]

/-- The basis enumerates every section of the actual intrinsic kernel. -/
def geometricKernelSectionEquiv : ZMod n × ZMod n ≃
    SchemeHomOver (𝟙 S) ((G).torsion n).hom :=
  e.toEquiv.trans ((Equiv.subtypeEquivRight fun P => by
    change P ∈ Submodule.torsionBy ℤ W.toAffine.Point (n : ℤ) ↔ n • P = 0
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]).trans
      (intrinsicFieldTorsionSectionEquiv W n))

@[reassoc] theorem geometricKernelSectionEquiv_incl (z : ZMod n × ZMod n) :
    (geometricKernelSectionEquiv W e z).1 ≫ (G).torsionIncl n =
      (geometricBasisSection W e z).1 := by
  exact affineTorsionToKernelSection_incl W n _

end VasiuICM.WeierstrassCubic
