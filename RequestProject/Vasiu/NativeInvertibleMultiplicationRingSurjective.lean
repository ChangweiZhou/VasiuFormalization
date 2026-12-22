import RequestProject.Vasiu.NativeInvertibleMultiplicationRingFiniteEtale
import RequestProject.Vasiu.NativeGeometricMultiplicationSectionLift
import RequestProject.Vasiu.WeierstrassCubicCoefficientSectionEquiv
import RequestProject.Vasiu.WeierstrassCubicMultiplicationCoefficient
import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations

/-! Surjectivity on the actual arbitrary-base native multiplication map.
Every geometric point is lifted on the literal coefficient-changed cubic;
the actual Cartesian map and multiplication comparison return its lift.
No field-only replacement, torsion cardinality, or Noetherianity is assumed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

theorem nativeMultiplication_ring_surjective (n : ℕ) (hn : IsUnit (n : R)) :
    Surjective ((projectiveCommGroupScheme W).mulByN n) := by
  apply surjective_of_algClosed_relativeSpecializations
    ((projectiveCommGroupScheme W).mulByN n) (structureMorphism W)
  intro K hK hclosed hscalar u hu
  let f := algebraMap R K
  let P : SchemeHomOver ((𝟙 (Spec (CommRingCat.of K))) ≫ Spec.map (CommRingCat.ofHom f))
      (structureMorphism W) := ⟨u,by simpa only [Category.id_comp] using! hu⟩
  let P' := coefficientSectionLift W f (𝟙 _) P
  have hnK : IsUnit (n : K) := by
    have h := hn.map f
    have he : f (n : R) = (n : K) := map_natCast f n
    exact he ▸ h
  obtain ⟨Q,hQ⟩ := nativeMultiplication_exists_section_lift (W.map f) n hnK P'
  refine ⟨Q.val ≫ projectiveCoefficientMap W f,?_⟩
  rw [Category.assoc,← projectiveMulByN_coefficient,← Category.assoc,hQ]
  exact coefficientSectionLift_coefficientMap W f (𝟙 _) P

theorem nativeMultiplication_ring_finiteEtale_surjective (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite ((projectiveCommGroupScheme W).mulByN n) ∧
    Etale ((projectiveCommGroupScheme W).mulByN n) ∧
    Surjective ((projectiveCommGroupScheme W).mulByN n) :=
  ⟨nativeMultiplication_ring_isFinite W n hn,nativeMultiplication_ring_etale W n hn,
    nativeMultiplication_ring_surjective W n hn⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_ring_surjective
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_ring_finiteEtale_surjective
