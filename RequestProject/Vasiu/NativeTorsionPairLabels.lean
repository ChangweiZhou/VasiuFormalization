import RequestProject.Crystalline.DrinfeldSectionArithmetic
import Mathlib.AlgebraicGeometry.Limits

/-! The literal pair of universal n-torsion sections, and its linear-combination
labels in the pullback of the SAME native torsion scheme. No basis, covering,
flatness, or representation premise is imposed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 def torsionLabelOver {T : Scheme.{u}} (t : T ⟶ S) (n : ℕ)
    (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) (i : Fin (n*n)) :
    T ⟶ (G.torsion n).carrier :=
  pullback.lift (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i) t (by
    let C := G.toAnthropicRelativeGroupLaw.linCombOver t P Q (i.val / n) (i.val % n)
    have hc : (schemeHomOverToOverHom C)^n = 1 := by
      rw [G.toAnthropicRelativeGroupLaw_linComb, mul_pow]
      rw [← pow_mul, Nat.mul_comm (i.val / n) n, pow_mul, hP, one_pow,
        ← pow_mul, Nat.mul_comm (i.val % n) n, pow_mul, hQ, one_pow, one_mul]
    exact (G.section_pow_eq_one_iff t C n).mp hc)

 @[reassoc] theorem torsionLabelOver_incl {T : Scheme.{u}} (t : T ⟶ S) (n : ℕ)
    (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) (i : Fin (n*n)) :
    G.torsionLabelOver t n P Q hP hQ i ≫ G.torsionIncl n =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i :=
  pullback.lift_fst _ _ _

 @[reassoc] theorem torsionLabelOver_over {T : Scheme.{u}} (t : T ⟶ S) (n : ℕ)
    (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1) (i : Fin (n*n)) :
    G.torsionLabelOver t n P Q hP hQ i ≫ (G.torsion n).hom = t :=
  pullback.lift_snd _ _ _

 theorem basisTupleOver_precompose {T U : Scheme.{u}} (t : T ⟶ S)
    (v : U ⟶ T) (n : ℕ) (P Q : SchemeHomOver t G.hom) (i : Fin (n*n)) :
    v ≫ G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (v ≫ t)
        (schemeHomOverComp v rfl P) (schemeHomOverComp v rfl Q) i := by
  unfold RelativeGroupLaw.basisTupleOver RelativeGroupLaw.linCombOver
  rw [← schemeHomOverComp_coe v rfl, G.toAnthropicRelativeGroupLaw.mul_natural,
    G.toAnthropicRelativeGroupLaw.nsmul_natural, G.toAnthropicRelativeGroupLaw.nsmul_natural]

 abbrev torsionPair (n : ℕ) : Scheme.{u} :=
  pullback (G.torsion n).hom (G.torsion n).hom

 def torsionPairBase (n : ℕ) : G.torsionPair n ⟶ S :=
  pullback.fst (G.torsion n).hom (G.torsion n).hom ≫ (G.torsion n).hom

 def torsionPairFirst (n : ℕ) : SchemeHomOver (G.torsionPairBase n) G.hom :=
  ⟨pullback.fst (G.torsion n).hom (G.torsion n).hom ≫ G.torsionIncl n, by
    rw [Category.assoc, G.torsionIncl_comp_hom]; rfl⟩

 def torsionPairSecond (n : ℕ) : SchemeHomOver (G.torsionPairBase n) G.hom :=
  ⟨pullback.snd (G.torsion n).hom (G.torsion n).hom ≫ G.torsionIncl n, by
    rw [Category.assoc, G.torsionIncl_comp_hom]
    exact pullback.condition.symm⟩

 theorem torsionPairFirst_pow (n : ℕ) :
    (schemeHomOverToOverHom (G.torsionPairFirst n))^n = 1 := by
  apply (G.section_pow_eq_one_iff _ _ n).mpr
  change (pullback.fst _ _ ≫ G.torsionIncl n) ≫ G.mulByN n = _
  rw [Category.assoc, G.torsionIncl_comp_mulByN]
  simp only [torsionPairBase, Category.assoc, torsion_hom]

 theorem torsionPairSecond_pow (n : ℕ) :
    (schemeHomOverToOverHom (G.torsionPairSecond n))^n = 1 := by
  apply (G.section_pow_eq_one_iff _ _ n).mpr
  change (pullback.snd (G.torsion n).hom (G.torsion n).hom ≫ G.torsionIncl n) ≫
    G.mulByN n = G.torsionPairBase n ≫ G.one
  rw [Category.assoc, G.torsionIncl_comp_mulByN, ← Category.assoc]
  change (pullback.snd (G.torsion n).hom (G.torsion n).hom ≫ (G.torsion n).hom) ≫
    G.one = _
  rw [← pullback.condition]
  rfl

 def torsionPairLabel (n : ℕ) (i : Fin (n*n)) :
    G.torsionPair n ⟶ pullback (G.torsion n).hom (G.torsionPairBase n) :=
  pullback.lift
    (G.torsionLabelOver (G.torsionPairBase n) n (G.torsionPairFirst n)
      (G.torsionPairSecond n) (G.torsionPairFirst_pow n) (G.torsionPairSecond_pow n) i)
    (𝟙 _) (by rw [G.torsionLabelOver_over, Category.id_comp])

 @[reassoc] theorem torsionPairLabel_snd (n : ℕ) (i : Fin (n*n)) :
    G.torsionPairLabel n i ≫ pullback.snd (G.torsion n).hom (G.torsionPairBase n) =
      𝟙 (G.torsionPair n) := pullback.lift_snd _ _ _

 @[reassoc] theorem torsionPairLabel_incl (n : ℕ) (i : Fin (n*n)) :
    G.torsionPairLabel n i ≫ pullback.fst (G.torsion n).hom (G.torsionPairBase n) ≫
      G.torsionIncl n =
    G.toAnthropicRelativeGroupLaw.basisTupleOver n (G.torsionPairBase n)
      (G.torsionPairFirst n) (G.torsionPairSecond n) i := by
  rw [torsionPairLabel, pullback.lift_fst_assoc, torsionLabelOver_incl]

 @[reassoc] theorem torsionPairLabel_restrict {T : Scheme.{u}}
    (n : ℕ) (v : T ⟶ G.torsionPair n) (i : Fin (n*n)) :
    v ≫ G.torsionPairLabel n i ≫
        pullback.fst (G.torsion n).hom (G.torsionPairBase n) ≫ G.torsionIncl n =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (v ≫ G.torsionPairBase n)
        (schemeHomOverComp v rfl (G.torsionPairFirst n))
        (schemeHomOverComp v rfl (G.torsionPairSecond n)) i := by
  rw [torsionPairLabel_incl, basisTupleOver_precompose]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairFirst_pow
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairSecond_pow
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairLabel_incl
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairLabel_restrict
