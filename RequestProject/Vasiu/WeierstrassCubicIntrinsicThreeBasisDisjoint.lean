import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeBasisConsequences
import RequestProject.Crystalline.IntrinsicDrinfeldKernelComponents
import RequestProject.Crystalline.IntrinsicDrinfeldBasisSwap

/-! # Disjoint original sections in an intrinsic three-basis

The exact graph-product condition and étaleness of the original kernel make
its indexed sections disjoint. At level three this separates each generator
from its inverse, the other generator, and the inverse of the other generator.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver
variable {A : Type u} [CommRing A]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of A)))
  [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
local notation "S" => Spec (CommRingCat.of A)

/-- On the original base, disjoint basis graphs give disjoint section ranges. -/
theorem IsDrinfeldBasisOver.section_ranges_disjoint {n : ℕ}
    [Etale (G.torsion n).hom] {P Q : SchemeHomOver (𝟙 S) G.hom}
    (h : G.IsDrinfeldBasisOver n (𝟙 S) P Q) :
    Pairwise fun i j : Fin (n * n) =>
      Disjoint (Set.range (G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q i))
        (Set.range (G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) P Q j)) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  apply Set.disjoint_iff_forall_ne.mp (h.graph_ranges_disjoint G (𝟙 S) hij)
    ⟨x, rfl⟩ ⟨y, rfl⟩
  apply (pullback.fst G.hom (𝟙 S)).isOpenEmbedding.injective
  simpa only [← Scheme.Hom.comp_apply, graphOver_fst] using! hxy

end VasiuICM.CommGroupSchemeOver

namespace VasiuICM.WeierstrassCubic
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
local notation "G" => projectiveCommGroupScheme W
local notation "S" => Spec (CommRingCat.of A)

private theorem basisTuple_three_first (P Q : SchemeHomOver (𝟙 S) (G).hom) :
    (G).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S) P Q (3 : Fin 9) = P.1 := by
  change ((G).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q 1 0).1 = P.1
  simp only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.mul_one]

private theorem basisTuple_three_second (P Q : SchemeHomOver (𝟙 S) (G).hom) :
    (G).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S) P Q (1 : Fin 9) = Q.1 := by
  change ((G).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q 0 1).1 = Q.1
  simp only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.one_mul]

private theorem nsmul_two_left_of_cube (P : SchemeHomOver (𝟙 S) (G).hom)
    (hP : (schemeHomOverToOverHom P) ^ 3 = 1) :
    ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 S) 2 P).1 =
      P.1 ≫ projectiveNegation W := by
  have hp : (schemeHomOverToOverHom P) ^ 2 = (schemeHomOverToOverHom P)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    simpa only [pow_succ] using! hP
  have h := congrArg (fun q : Over.mk (𝟙 S) ⟶ (G).overObj => q.left)
    ((G).toAnthropicRelativeGroupLaw_nsmul (𝟙 S) 2 P)
  change ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 S) 2 P).1 =
    ((schemeHomOverToOverHom P) ^ 2).left at h
  rw [hp] at h
  exact h

/-- The first generator is disjoint from its actual projective inverse. -/
theorem intrinsicThreeBasis_first_disjoint_inverse
    [IsSeparated (G).hom] [SmoothOfRelativeDimension 1 (G).hom]
    [Etale ((G).torsion 3).hom]
    (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    Disjoint (Set.range P.1) (Set.range (P.1 ≫ projectiveNegation W)) := by
  have hh := h.section_ranges_disjoint (G) (show (3 : Fin 9) ≠ 6 by decide)
  have hd : (G).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S) P Q (6 : Fin 9) =
      P.1 ≫ projectiveNegation W := by
    change ((G).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q 2 0).1 = _
    simp only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_zero,
      RelativeGroupLaw.mul_one]
    exact nsmul_two_left_of_cube W P
      (h.generators_pow_eq_one (G) (𝟙 S) (by decide : 2 ≤ 3)).1
  simpa only [basisTuple_three_first, hd] using! hh

/-- Both generators are disjoint from their actual inverses. -/
theorem intrinsicThreeBasis_disjoint_inverses
    [IsSeparated (G).hom] [SmoothOfRelativeDimension 1 (G).hom]
    [Etale ((G).torsion 3).hom]
    (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    Disjoint (Set.range P.1) (Set.range (P.1 ≫ projectiveNegation W)) ∧
      Disjoint (Set.range Q.1) (Set.range (Q.1 ≫ projectiveNegation W)) :=
  ⟨intrinsicThreeBasis_first_disjoint_inverse W P Q h,
    intrinsicThreeBasis_first_disjoint_inverse W Q P (h.swap (G))⟩

/-- Independence retains the original sections, including the inverse alternative. -/
theorem intrinsicThreeBasis_cross_disjoint
    [IsSeparated (G).hom] [SmoothOfRelativeDimension 1 (G).hom]
    [Etale ((G).torsion 3).hom]
    (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    Disjoint (Set.range P.1) (Set.range Q.1) ∧
      Disjoint (Set.range P.1) (Set.range (Q.1 ≫ projectiveNegation W)) := by
  constructor
  · have hh := h.section_ranges_disjoint (G) (show (3 : Fin 9) ≠ 1 by decide)
    simpa only [basisTuple_three_first, basisTuple_three_second] using! hh
  · have hh := h.section_ranges_disjoint (G) (show (3 : Fin 9) ≠ 2 by decide)
    have hd : (G).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S) P Q (2 : Fin 9) =
        Q.1 ≫ projectiveNegation W := by
      change ((G).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q 0 2).1 = _
      simp only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_zero,
        RelativeGroupLaw.one_mul]
      exact nsmul_two_left_of_cube W Q
        (h.generators_pow_eq_one (G) (𝟙 S) (by decide : 2 ≤ 3)).2
    simpa only [basisTuple_three_first, hd] using! hh

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.intrinsicThreeBasis_disjoint_inverses
#check VasiuICM.WeierstrassCubic.intrinsicThreeBasis_cross_disjoint
