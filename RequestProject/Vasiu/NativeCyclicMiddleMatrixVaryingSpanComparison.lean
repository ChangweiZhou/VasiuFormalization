import RequestProject.Vasiu.NativeCyclicMiddleMatrixVaryingSpanFactor
import RequestProject.Vasiu.EqualModulusCoefficientSubgroupTransport
import RequestProject.Vasiu.EpiMutualFactorizationIso

/-! Actual varying-factor quotient comparison from explicit transported span equality.
No ordered marking or total-degree-only independence is claimed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (h : e*d = e'*d') (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "hu2" => cyclicMiddleMatrix_equalProduct_unit
  (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (hu:=hu)
local notation "hb2" => cyclicMiddleMatrix_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (A:=A) (B:=B) (hb:=hb)
local notation "q2" => cyclicMiddleMatrixCompositeHom R0 W e' d' N he' hd' hu2 A B hb2 C'

theorem cyclicMiddleMatrixVaryingSpan_exists_comparison
    (hspan : (middleMatrixKernelCoefficientSpan e d N C.val).map
      (equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq h).symm) =
        middleMatrixKernelCoefficientSpan e' d' N C'.val) :
    ∃ c : (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ≅
      (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C').family.carrier,
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫ c.hom = (q2).left ∧
      (q2).left ≫ c.inv = (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left := by
  letI := cyclicMiddleMatrixCompositeHom_epi R0 W e d N he hd hu A B hb C
  letI := cyclicMiddleMatrixCompositeHom_epi R0 W e' d' N he' hd' hu2 A B hb2 C'
  obtain ⟨f,hf,_⟩ := cyclicMiddleMatrixVaryingSpan_factor
    R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan.le
  have hreverse := equalModulusCoefficientSubgroup_reverse
    (cyclicMiddleMatrix_level_eq h)
    (middleMatrixKernelCoefficientSpan e d N C.val)
    (middleMatrixKernelCoefficientSpan e' d' N C'.val) hspan
  obtain ⟨g,hg,_⟩ := cyclicMiddleMatrixVaryingSpan_factor
    R0 W e' d' e d N he' hd' he hd h.symm hu2 A B hb2 C' C hreverse.le
  exact ⟨(epiMutualFactorizationIso _ _ f g hf hg).symm, hf, hg⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpan_exists_comparison
