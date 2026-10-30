import RequestProject.Vasiu.NativeScalarPaddedVaryingSpanFactor
import RequestProject.Vasiu.EqualModulusCoefficientSubgroupTransport
import RequestProject.Vasiu.EpiMutualFactorizationIso

/-! Actual unmarked scalar-padded quotient comparison from transported
kernel-span equality. Ordered label preservation remains a separate proof. -/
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
theorem nativeScalarPaddedVaryingSpan_exists_comparison
    (hspan : (K).map (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq h))) = K2) :
    ∃ c : _ ≅ _, (Q).left ≫ c.hom = (Q2).left ∧ (Q2).left ≫ c.inv = (Q).left := by
  have hq := nativeScalarPaddedMiddleHom_finiteEtale_surjective R0 W e d N b he hd hu A B hAB C
  have hq2 := nativeScalarPaddedMiddleHom_finiteEtale_surjective R0 W e' d' N b' he' hd' hu2 A B hAB2 C'
  letI : Etale (Q).left := hq.2.1
  letI : Surjective (Q).left := hq.2.2
  letI : Epi (Q).left := Flat.epi_of_flat_of_surjective _
  letI : Etale (Q2).left := hq2.2.1
  letI : Surjective (Q2).left := hq2.2.2
  letI : Epi (Q2).left := Flat.epi_of_flat_of_surjective _
  obtain ⟨f,hf,_⟩ := nativeScalarPaddedVaryingSpan_factor
    R0 W e d b e' d' b' N he hd hb he' hd' hb' h hu A B hAB C C' hspan.le
  have hreverse := equalModulusCoefficientSubgroup_reverse
    (scalarPaddedMiddle_level_eq h) K K2 hspan
  obtain ⟨g,hg,_⟩ := nativeScalarPaddedVaryingSpan_factor
    R0 W e' d' b' e d b N he' hd' hb' he hd hb h.symm hu2 A B hAB2 C' C hreverse.le
  exact ⟨(epiMutualFactorizationIso _ _ f g hf hg).symm,hf,hg⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedVaryingSpan_exists_comparison
