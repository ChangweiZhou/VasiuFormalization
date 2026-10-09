import RequestProject.Crystalline.IntrinsicDrinfeldBasisScheme
import RequestProject.Crystalline.IntrinsicDrinfeldLevelLowering

/-! # Universal combination sections over the intrinsic torsion-pair scheme

The two universal points are n-torsion by the actual pullback equation.
Consequently every indexed combination gives a section of the literal
base-changed intrinsic kernel, before imposing the basis condition.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
variable (n : ℕ)

theorem torsionPairLeft_pow : (schemeHomOverToOverHom (G.torsionPairLeft n)) ^ n = 1 := by
  apply (G.section_pow_eq_one_iff _ _ n).mpr
  change (pullback.fst (G.torsion n).hom (G.torsion n).hom ≫ G.torsionIncl n) ≫
    G.mulByN n = G.torsionPairStruct n ≫ G.one
  rw [Category.assoc, G.torsionIncl_comp_mulByN]
  exact (Category.assoc _ _ _).symm

theorem torsionPairRight_pow : (schemeHomOverToOverHom (G.torsionPairRight n)) ^ n = 1 := by
  apply (G.section_pow_eq_one_iff _ _ n).mpr
  change (pullback.snd (G.torsion n).hom (G.torsion n).hom ≫ G.torsionIncl n) ≫
    G.mulByN n = G.torsionPairStruct n ≫ G.one
  rw [Category.assoc, G.torsionIncl_comp_mulByN, ← Category.assoc]
  exact congrArg (fun q => q ≫ G.one) pullback.condition.symm

def torsionPairCombination (i : Fin (n * n)) :
    SchemeHomOver (G.torsionPairStruct n) G.hom :=
  G.toAnthropicRelativeGroupLaw.linCombOver (G.torsionPairStruct n)
    (G.torsionPairLeft n) (G.torsionPairRight n) (i.val / n) (i.val % n)

theorem torsionPairCombination_pow (i : Fin (n * n)) :
    (schemeHomOverToOverHom (G.torsionPairCombination n i)) ^ n = 1 := by
  change (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.linCombOver _
    (G.torsionPairLeft n) (G.torsionPairRight n) (i.val / n) (i.val % n))) ^ n = 1
  rw [G.toAnthropicRelativeGroupLaw_linComb, mul_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm (i.val / n) n, Nat.mul_comm (i.val % n) n, pow_mul, pow_mul,
    G.torsionPairLeft_pow, G.torsionPairRight_pow, one_pow, one_pow, one_mul]

def torsionPairKernelSection (i : Fin (n * n)) :
    G.torsionPairCarrier n ⟶ (G.torsionIdealOver n (G.torsionPairStruct n)).subscheme :=
  G.torsionSectionToIdeal (G.torsionPairStruct n) n (G.torsionPairCombination n i)
    ((G.section_pow_eq_one_iff _ _ n).mp (G.torsionPairCombination_pow n i))

def torsionPairKernelStruct :
    (G.torsionIdealOver n (G.torsionPairStruct n)).subscheme ⟶ G.torsionPairCarrier n :=
  (G.torsionIdealOver n (G.torsionPairStruct n)).subschemeι ≫
    pullback.snd G.hom (G.torsionPairStruct n)

@[reassoc (attr := simp)] theorem torsionPairKernelSection_over (i : Fin (n * n)) :
    G.torsionPairKernelSection n i ≫ G.torsionPairKernelStruct n =
      𝟙 (G.torsionPairCarrier n) :=
  G.torsionSectionToIdeal_over _ _ _ _

@[reassoc (attr := simp)] theorem torsionPairKernelSection_graph (i : Fin (n * n)) :
    G.torsionPairKernelSection n i ≫
      (G.torsionIdealOver n (G.torsionPairStruct n)).subschemeι =
      graphOver G.hom (G.torsionPairCombination n i).1 (G.torsionPairCombination n i).2 :=
  G.torsionSectionToIdeal_subschemeι _ _ _ _

instance torsionPairKernelStruct_finite [IsFinite (G.torsion n).hom] :
    IsFinite (G.torsionPairKernelStruct n) :=
  G.torsionIdealStruct_property (@IsFinite) n _ inferInstance

instance torsionPairKernelStruct_etale [Etale (G.torsion n).hom] :
    Etale (G.torsionPairKernelStruct n) :=
  G.torsionIdealStruct_property (@Etale) n _ inferInstance

end VasiuICM.CommGroupSchemeOver
