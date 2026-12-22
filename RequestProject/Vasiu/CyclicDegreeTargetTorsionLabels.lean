import RequestProject.Vasiu.CyclicThreeTargetTorsionLabels

/-! Actual target N-torsion labels from a source dN-basis and a genuine native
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

 def cyclicDegreeImageSecond (d : ℕ) (φ : G.overObj ⟶ H.overObj)
    (B : SchemeHomOver (𝟙 S) G.hom) : SchemeHomOver (𝟙 S) H.hom :=
  overHomToSchemeHomOver (((schemeHomOverToOverHom B)^d) ≫ φ)

 theorem cyclicDegreeImage_generators_torsion [IsSeparated G.hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] (d N : ℕ) (hN : 2 ≤ d * N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver (d * N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1) :
    (schemeHomOverToOverHom (G.cyclicImageFirst H φ A))^N = 1 ∧
      (schemeHomOverToOverHom (G.cyclicDegreeImageSecond H d φ B))^N = 1 := by
  have hB := (h.generators_pow_eq_one G (𝟙 S) hN).2
  simp only [cyclicImageFirst, cyclicDegreeImageSecond, schemeHomOverToOverHom_overHomToSchemeHomOver]
  constructor
  · rw [← MonObj.pow_comp]
    exact hker
  · rw [← MonObj.pow_comp, ← pow_mul, hB, MonObj.one_comp]

 def cyclicDegreeTargetTorsionLabelMap [IsSeparated G.hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] (d N : ℕ) (hN : 2 ≤ d*N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver (d*N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1) :
    (∐ fun _ : Fin (N*N) => S) ⟶ (H.torsion N).carrier :=
  Sigma.desc (H.torsionLabelLift N (G.cyclicImageFirst H φ A)
    (G.cyclicDegreeImageSecond H d φ B)
    (G.cyclicDegreeImage_generators_torsion H φ d N hN A B h hker).1
    (G.cyclicDegreeImage_generators_torsion H φ d N hN A B h hker).2)

 @[reassoc] theorem cyclicDegreeTargetTorsionLabelMap_component [IsSeparated G.hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] (d N : ℕ) (hN : 2 ≤ d*N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver (d*N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1) (i : Fin (N*N)) :
    Sigma.ι (fun _ : Fin (N*N) => S) i ≫
      G.cyclicDegreeTargetTorsionLabelMap H φ d N hN A B h hker ≫ H.torsionIncl N =
      H.toAnthropicRelativeGroupLaw.basisTupleOver N (𝟙 S)
        (G.cyclicImageFirst H φ A) (G.cyclicDegreeImageSecond H d φ B) i := by
  rw [cyclicDegreeTargetTorsionLabelMap, Sigma.ι_desc_assoc, torsionLabelLift_incl]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeImage_generators_torsion
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetTorsionLabelMap_component
