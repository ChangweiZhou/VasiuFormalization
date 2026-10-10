import RequestProject.Vasiu.WeierstrassCubicCoefficientSectionArithmetic
import RequestProject.Vasiu.WeierstrassCubicCoefficientGraphTransport
import RequestProject.Vasiu.WeierstrassCubicCoefficientTorsionIdeal

/-! # Actual intrinsic Drinfeld bases under arbitrary coefficient change

Both ideals in the original basis predicate transport along the constructed
test-carrier isomorphism. This gives the literal intrinsic basis equivalence
on arbitrary test schemes, including nonreduced test schemes.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

universe u

private theorem coefficient_prodKerGraph_congr {Y S X : Scheme.{u}}
    (p : Y ⟶ S) (t : X ⟶ S) {n : ℕ}
    (a b : Fin n → (X ⟶ Y)) (ha : ∀ i, a i ≫ p = t)
    (hb : ∀ i, b i ≫ p = t) (h : a = b) :
    prodKerGraph p a ha = prodKerGraph p b hb := by
  subst b
  rfl

variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B)
variable {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of B))

theorem basisDivisorOver_comap_projectiveCoefficient (n : ℕ)
    (P Q : SchemeHomOver t (projectiveCommGroupScheme (W.map f)).hom) :
    ((projectiveCommGroupScheme W).basisDivisorOver n
      (t ≫ Spec.map (CommRingCat.ofHom f))
      (coefficientSectionOver W f t P) (coefficientSectionOver W f t Q)).comap
        (projectiveCoefficientTestIso W f t).hom =
    (projectiveCommGroupScheme (W.map f)).basisDivisorOver n t P Q := by
  have htuple : (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.basisTupleOver
      n (t ≫ Spec.map (CommRingCat.ofHom f))
      (coefficientSectionOver W f t P) (coefficientSectionOver W f t Q) =
      fun i => (projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.basisTupleOver
        n t P Q i ≫ projectiveCoefficientMap W f := by
    funext i
    exact (basisTupleOver_coefficient W f t n P Q i).symm
  have hpost : ∀ i : Fin (n * n),
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.basisTupleOver
        n t P Q i ≫ projectiveCoefficientMap W f) ≫
        (projectiveCommGroupScheme W).hom = t ≫ Spec.map (CommRingCat.ofHom f) := by
    intro i
    change (_ ≫ projectiveCoefficientMap W f) ≫ structureMorphism W = _
    rw [Category.assoc, projectiveCoefficientMap_over, ← Category.assoc]
    exact congrArg (fun k => k ≫ Spec.map (CommRingCat.ofHom f))
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.basisTupleOver_over
        n t P Q i)
  change (prodKerGraph (projectiveCommGroupScheme W).hom _ _).comap _ =
    prodKerGraph (projectiveCommGroupScheme (W.map f)).hom _ _
  rw [coefficient_prodKerGraph_congr (projectiveCommGroupScheme W).hom
    (t ≫ Spec.map (CommRingCat.ofHom f)) _ _ _ hpost htuple]
  exact prodKerGraph_comap_projectiveCoefficientTestIso W f t
    ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
    ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.basisTupleOver_over
      n t P Q)

/-- The original intrinsic basis condition is preserved and reflected over every test scheme. -/
theorem isDrinfeldBasisOver_projectiveCoefficient_iff (n : ℕ)
    (P Q : SchemeHomOver t (projectiveCommGroupScheme (W.map f)).hom) :
    (projectiveCommGroupScheme (W.map f)).IsDrinfeldBasisOver n t P Q ↔
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver n
      (t ≫ Spec.map (CommRingCat.ofHom f))
      (coefficientSectionOver W f t P) (coefficientSectionOver W f t Q) := by
  rw [(projectiveCommGroupScheme (W.map f)).isDrinfeldBasisOver_iff,
    (projectiveCommGroupScheme W).isDrinfeldBasisOver_iff]
  constructor
  · intro h
    apply DrinfeldCarrierTransport.comap_injective_of_isIso
      (projectiveCoefficientTestIso W f t).hom
    change ((projectiveCommGroupScheme W).basisDivisorOver n
      (t ≫ Spec.map (CommRingCat.ofHom f))
      (coefficientSectionOver W f t P) (coefficientSectionOver W f t Q)).comap
        (projectiveCoefficientTestIso W f t).hom =
      ((projectiveCommGroupScheme W).torsionIdealOver n
        (t ≫ Spec.map (CommRingCat.ofHom f))).comap
          (projectiveCoefficientTestIso W f t).hom
    rw [basisDivisorOver_comap_projectiveCoefficient,
      torsionIdealOver_comap_projectiveCoefficient, h]
  · intro h
    have hc := congrArg
      (fun I : (pullback (projectiveCommGroupScheme W).hom
        (t ≫ Spec.map (CommRingCat.ofHom f))).IdealSheafData =>
        I.comap (projectiveCoefficientTestIso W f t).hom) h
    simpa only [basisDivisorOver_comap_projectiveCoefficient,
      torsionIdealOver_comap_projectiveCoefficient] using hc

end VasiuICM.WeierstrassCubic
