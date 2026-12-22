import RequestProject.Vasiu.WeierstrassCubicGeometricBasisSections
import RequestProject.Vasiu.WeierstrassCubicCoefficientSections
import RequestProject.Crystalline.FiniteEtaleGeometricSectionCover
import RequestProject.Crystalline.IntrinsicDrinfeldBasisOfKernelBaseChange

/-! # Geometric bases of the original intrinsic divisor-basis functor

The two-generator torsion group theorem supplies an actual basis. Its literal
kernel sections cover the finite geometric fibre, and the étale graph-cover
criterion proves the exact divisor equality on the original relative curve.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.WeierstrassCubic

variable {A K : Type u} [CommRing A] [Field K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* K)
local notation "G" => projectiveCommGroupScheme W
local notation "Gf" => projectiveCommGroupScheme (W.map f)
local notation "t" => Spec.map (CommRingCat.ofHom f)

/-- A basis of the geometric torsion group realizes the literal divisor basis
on the original group scheme, with its original coefficient morphism. -/
theorem geometricTorsionBasis_isDrinfeldBasis
    (n : ℕ) [NeZero n] [IsSeparated (G).hom]
    [IsFinite ((G).torsion n).hom] [Etale ((G).torsion n).hom]
    (e : ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ (W.map f).toAffine.Point (n : ℤ)) :
    (G).IsDrinfeldBasisOver n t
      (coefficientSection W f (geometricBasisSection (W.map f) e (1, 0)))
      (coefficientSection W f (geometricBasisSection (W.map f) e (0, 1))) := by
  let H := projectiveTorsionCoefficient_isPullback W f n
  haveI : IsFinite ((Gf).torsion n).hom :=
    MorphismProperty.of_isPullback H (inferInstance : IsFinite ((G).torsion n).hom)
  let q := geometricKernelSectionEquiv (W.map f) e
  let d := DrinfeldIndex.pairEquiv (n := n)
  let k : Fin (n * n) → (Spec (CommRingCat.of K) ⟶ ((Gf).torsion n).carrier) :=
    fun i => (q (d.symm i)).1
  apply (G).isDrinfeldBasisOver_of_kernel_baseChange n t
    (projectiveTorsionCoefficientMap W f n) ((Gf).torsion n).hom H
    (coefficientSection W f (geometricBasisSection (W.map f) e (1, 0)))
    (coefficientSection W f (geometricBasisSection (W.map f) e (0, 1))) k
  · intro i
    exact (q (d.symm i)).2
  · intro i
    dsimp only [k, q]
    rw [projectiveTorsionCoefficientMap_incl, ← Category.assoc,
      geometricKernelSectionEquiv_incl]
    rw [← geometricBasisSection_basisTuple (W.map f) e (d.symm i)]
    simpa only [d, Equiv.apply_symm_apply] using!
      basisTuple_coefficient W f n
        (geometricBasisSection (W.map f) e (1, 0))
        (geometricBasisSection (W.map f) e (0, 1)) i
  · intro i j hij
    exact schemeSections_disjoint_of_injective ((Gf).torsion n).hom
      (fun i => q (d.symm i)) (q.injective.comp d.symm.injective) hij
  · exact finiteScheme_sections_cover_of_surjective ((Gf).torsion n).hom
      (fun i => q (d.symm i)) (q.surjective.comp d.symm.surjective)

/-- Every invertible geometric level has a genuine basis in the original
relative functor. Finiteness and étaleness refer to the actual intrinsic kernel. -/
theorem exists_geometricDrinfeldBasis
    (n : ℕ) (hn : (n : K) ≠ 0) [IsSeparated (G).hom]
    [IsFinite ((G).torsion n).hom] [Etale ((G).torsion n).hom] :
    ∃ P Q : SchemeHomOver t (G).hom, (G).IsDrinfeldBasisOver n t P Q := by
  have hn0 : n ≠ 0 := by intro h; apply hn; simp [h]
  letI : NeZero n := ⟨hn0⟩
  obtain ⟨e⟩ := nonempty_geometricTorsionBasis (W.map f) hn
  exact ⟨_, _, geometricTorsionBasis_isDrinfeldBasis W f n e⟩

end VasiuICM.WeierstrassCubic
