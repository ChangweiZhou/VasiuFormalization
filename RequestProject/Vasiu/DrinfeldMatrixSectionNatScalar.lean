import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic

/-! Actual scalar-matrix columns equal scalar multiples of original
sections, using the existing finite coefficient hom and proved torsion. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
variable {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1) (hQ : (schemeHomOverToOverHom Q)^n=1)

include hP hQ in
theorem matrixFirstSection_nat_scalar (b : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.matrixFirstSection t P Q ((b:ZMod n) • A) =
      G.toAnthropicRelativeGroupLaw.nsmul t b (G.matrixFirstSection t P Q A) := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  have hh := (G.drinfeldIndexHom t P Q hP hQ).map_pow
    (Multiplicative.ofAdd (A 0 0,A 1 0)) b
  rw [← ofAdd_nsmul] at hh
  simpa only [drinfeldIndexHom_apply,matrixFirstSection,toAnthropicRelativeGroupLaw_nsmul,
    Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul,Matrix.smul_apply,smul_eq_mul,
    Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast] using hh

include hP hQ in
theorem matrixSecondSection_nat_scalar (b : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.matrixSecondSection t P Q ((b:ZMod n) • A) =
      G.toAnthropicRelativeGroupLaw.nsmul t b (G.matrixSecondSection t P Q A) := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  have hh := (G.drinfeldIndexHom t P Q hP hQ).map_pow
    (Multiplicative.ofAdd (A 0 1,A 1 1)) b
  rw [← ofAdd_nsmul] at hh
  simpa only [drinfeldIndexHom_apply,matrixSecondSection,toAnthropicRelativeGroupLaw_nsmul,
    Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul,Matrix.smul_apply,smul_eq_mul,
    Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast] using hh

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_nat_scalar
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_nat_scalar
