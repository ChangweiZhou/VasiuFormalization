import RequestProject.Crystalline.DrinfeldSectionArithmetic
import Mathlib.AlgebraicGeometry.Limits

/-! Actual target N-torsion labels from a source 3N-basis and a genuine native
group homomorphism killing N times its first generator. This only constructs
the labeled morphism; covering, disjointness and kernel equality remain open. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 def cyclicImageFirst (φ : G.overObj ⟶ H.overObj)
    (A : SchemeHomOver (𝟙 S) G.hom) : SchemeHomOver (𝟙 S) H.hom :=
  overHomToSchemeHomOver (schemeHomOverToOverHom A ≫ φ)

 def cyclicImageSecond (φ : G.overObj ⟶ H.overObj)
    (B : SchemeHomOver (𝟙 S) G.hom) : SchemeHomOver (𝟙 S) H.hom :=
  overHomToSchemeHomOver (((schemeHomOverToOverHom B)^3) ≫ φ)

 theorem cyclicImage_generators_torsion [IsSeparated G.hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] (N : ℕ) (hN : 2 ≤ 3 * N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver (3 * N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1) :
    (schemeHomOverToOverHom (G.cyclicImageFirst H φ A))^N = 1 ∧
      (schemeHomOverToOverHom (G.cyclicImageSecond H φ B))^N = 1 := by
  have hB := (h.generators_pow_eq_one G (𝟙 S) hN).2
  simp only [cyclicImageFirst, cyclicImageSecond, schemeHomOverToOverHom_overHomToSchemeHomOver]
  constructor
  · rw [← MonObj.pow_comp]
    exact hker
  · rw [← MonObj.pow_comp, ← pow_mul, hB, MonObj.one_comp]

 def torsionLabelLift (N : ℕ) (A B : SchemeHomOver (𝟙 S) H.hom)
    (hA : (schemeHomOverToOverHom A)^N = 1)
    (hB : (schemeHomOverToOverHom B)^N = 1) (i : Fin (N*N)) :
    S ⟶ (H.torsion N).carrier :=
  pullback.lift
    (H.toAnthropicRelativeGroupLaw.basisTupleOver N (𝟙 S) A B i)
    (𝟙 S) (by
      let C := H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) A B (i.val / N) (i.val % N)
      have hc : (schemeHomOverToOverHom C)^N = 1 := by
        rw [H.toAnthropicRelativeGroupLaw_linComb, mul_pow]
        rw [← pow_mul, Nat.mul_comm (i.val / N) N, pow_mul, hA, one_pow,
          ← pow_mul, Nat.mul_comm (i.val % N) N, pow_mul, hB, one_pow, one_mul]
      exact (H.section_pow_eq_one_iff (𝟙 S) C N).mp hc)

 @[reassoc] theorem torsionLabelLift_incl (N : ℕ)
    (A B : SchemeHomOver (𝟙 S) H.hom)
    (hA : (schemeHomOverToOverHom A)^N = 1)
    (hB : (schemeHomOverToOverHom B)^N = 1) (i : Fin (N*N)) :
    H.torsionLabelLift N A B hA hB i ≫ H.torsionIncl N =
      H.toAnthropicRelativeGroupLaw.basisTupleOver N (𝟙 S) A B i :=
  pullback.lift_fst _ _ _

 def cyclicTargetTorsionLabelMap [IsSeparated G.hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] (N : ℕ) (hN : 2 ≤ 3*N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver (3*N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1) :
    (∐ fun _ : Fin (N*N) => S) ⟶ (H.torsion N).carrier :=
  Sigma.desc (H.torsionLabelLift N (G.cyclicImageFirst H φ A)
    (G.cyclicImageSecond H φ B)
    (G.cyclicImage_generators_torsion H φ N hN A B h hker).1
    (G.cyclicImage_generators_torsion H φ N hN A B h hker).2)

 @[reassoc] theorem cyclicTargetTorsionLabelMap_component [IsSeparated G.hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] (N : ℕ) (hN : 2 ≤ 3*N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver (3*N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1) (i : Fin (N*N)) :
    Sigma.ι (fun _ : Fin (N*N) => S) i ≫
      G.cyclicTargetTorsionLabelMap H φ N hN A B h hker ≫ H.torsionIncl N =
      H.toAnthropicRelativeGroupLaw.basisTupleOver N (𝟙 S)
        (G.cyclicImageFirst H φ A) (G.cyclicImageSecond H φ B) i := by
  rw [cyclicTargetTorsionLabelMap, Sigma.ι_desc_assoc, torsionLabelLift_incl]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicImage_generators_torsion
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetTorsionLabelMap_component
