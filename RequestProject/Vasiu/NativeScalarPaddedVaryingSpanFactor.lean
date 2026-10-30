import RequestProject.Vasiu.NativeScalarPaddedSpanDescent
import RequestProject.Vasiu.NativeScalarPaddedEqualProductInput

/-! Scalar-balanced span inclusion produces an actual factorization of
padded native quotients; the second basis and unit are transported from
one original source, rather than supplied independently. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d b e' d' b' N : ℕ)
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b'] [NeZero N]
variable (he : 2≤e) (hd : 2≤d) (hb : 2≤b) (he' : 2≤e') (hd' : 2≤d') (hb' : 2≤b')
variable (h : b*b*(e*d)=b'*b'*(e'*d'))
variable (hu : IsUnit ((e*(3*(d*N))*(b*b):ℕ):R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "M" => e*(3*(d*N))*(b*b)
local notation "M2" => e'*(3*(d'*N))*(b'*b')
local notation "hu2" => nativeScalarPadded_equalProduct_unit
  (e:=e) (d:=d) (b:=b) (e':=e') (d':=d') (b':=b') (N:=N) (h:=h) (hu:=hu)
local notation "hAB2" => nativeScalarPadded_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (b:=b) (e':=e') (d':=d') (b':=b') (N:=N)
  (h:=h) (A:=A) (B:=B) (hAB:=hAB)
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu A B hAB C
local notation "Q2" => nativeScalarPaddedMiddleHom R0 W e' d' N b' he' hd' hu2 A B hAB2 C'
local notation "F" => nativeScalarPaddedSourceIndexHom W e d N b he A B hAB
local notation "K" => scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N)
  (ZMod.val (Units.val C 0 0)) (ZMod.val (Units.val C 1 0))
local notation "K2" => scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N)
  (ZMod.val (Units.val C' 0 0)) (ZMod.val (Units.val C' 1 0))

include hb hb' in
theorem nativeScalarPaddedVaryingSpan_factor
    (hspan : (K).map (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq h))) ≤ K2) :
    ∃! f, (Q).left ≫ f = (Q2).left := by
  apply nativeScalarPaddedMiddle_span_descent R0 W e d N b he hd hb hu A B hAB C
  intro z hz
  have hz2 : equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq h)) z ∈ K2 :=
    hspan ⟨z,hz,rfl⟩
  have hv := nativeScalarPaddedMiddleHom_span_invariant R0 W e' d' N b' he' hd' hb' hu2 A B hAB2 C' _ hz2
  have heq := nativeScalarPaddedSourceIndexHom_equalProduct
    W e' d' b' e d b N he' he h.symm A B hAB2 hAB z
  have hval := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶ (projectiveCommGroupScheme W).overObj =>
    (GrpObj.mulRight a).hom.left ≫ (Q2).left) heq
  exact hval.symm.trans hv

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedVaryingSpan_factor
