import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel

/-! Literal first-stage kernel generator is the d-th power of the direct
product-degree generator. This is native section arithmetic, not a subgroup
cardinality argument. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

theorem nativeCyclicHigherKernelFirst_multiple_power (d N : ℕ)
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom) :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W (d*N) A) =
      (schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A))^d := by
  let G := projectiveCommGroupScheme W
  calc
    _ = (schemeHomOverToOverHom A)^(3*(d*N)) :=
      (G.nestedThreeLowerSection_power (d*N) A).symm
    _ = ((schemeHomOverToOverHom A)^(3*N))^d := by
      rw [← pow_mul]
      congr 1
      ac_rfl
    _ = _ := congrArg (fun a => a^d) (G.nestedThreeLowerSection_power N A)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherKernelFirst_multiple_power
