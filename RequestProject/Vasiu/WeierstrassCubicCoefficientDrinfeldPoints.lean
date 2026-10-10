import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldBasis
import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum

/-! # Actual Drinfeld points under arbitrary coefficient change

A test algebra over the new coefficient ring is regarded over the original
ring through the given coefficient map. The cartesian family square and the
exact intrinsic basis theorem give an equivalence on these actual points.
Both sections are transported by literal postcomposition, naturally in the
test algebra.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

universe u

private def coefficient_rebaseSectionEquiv {S X Y : Scheme.{u}}
    (p : Y ⟶ S) {s t : X ⟶ S} (h : s = t) :
    SchemeHomOver s p ≃ SchemeHomOver t p where
  toFun P := ⟨P.1, P.2.trans h⟩
  invFun Q := ⟨Q.1, Q.2.trans h.symm⟩
  left_inv P := Subtype.ext rfl
  right_inv Q := Subtype.ext rfl

private theorem coefficient_basis_rebase {R : Type u} [CommRing R] {X : Scheme.{u}}
    (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) (n : ℕ)
    {s t : X ⟶ Spec (CommRingCat.of R)} (h : s = t)
    (P Q : SchemeHomOver s G.hom) :
    G.IsDrinfeldBasisOver n s P Q ↔
      G.IsDrinfeldBasisOver n t
        (coefficient_rebaseSectionEquiv G.hom h P)
        (coefficient_rebaseSectionEquiv G.hom h Q) := by
  subst t
  rfl

variable {A B : Type u} [CommRing A] [CommRing B]

private theorem coefficient_testSpecMap_comp (f : A →+* B)
    (C : Type u) [CommRing C] [Algebra B C] :
    Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
        Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom ((algebraMap B C).comp f)) := by
  rw [← Spec.map_comp]
  rfl

/-- Restrict a test-algebra homomorphism through the original coefficient map. -/
def coefficientDrinfeldTestAlgHom (f : A →+* B)
    {C D : Type u} [CommRing C] [Algebra B C] [CommRing D] [Algebra B D]
    (φ : C →ₐ[B] D) :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    letI : Algebra A D := ((algebraMap B D).comp f).toAlgebra
    C →ₐ[A] D := by
  letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  letI : Algebra A D := ((algebraMap B D).comp f).toAlgebra
  exact { φ.toRingHom with
    commutes' := fun a => φ.commutes (f a) }

@[simp] theorem coefficientDrinfeldTestAlgHom_toRingHom (f : A →+* B)
    {C D : Type u} [CommRing C] [Algebra B C] [CommRing D] [Algebra B D]
    (φ : C →ₐ[B] D) :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    letI : Algebra A D := ((algebraMap B D).comp f).toAlgebra
    (coefficientDrinfeldTestAlgHom f φ).toRingHom = φ.toRingHom := rfl

variable (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B)

local instance coefficientPoints_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

private def coefficientTestSectionEquiv (C : Type u)
    [CommRing C] [Algebra B C] :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (projectiveCommGroupScheme (W.map f)).hom ≃
      SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap A C)))
        (projectiveCommGroupScheme W).hom := by
  letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  exact (coefficientSectionEquiv W f
    (Spec.map (CommRingCat.ofHom (algebraMap B C)))).trans
      (coefficient_rebaseSectionEquiv (projectiveCommGroupScheme W).hom
        (coefficient_testSpecMap_comp f C))

private theorem coefficientTestSectionEquiv_basis (n : ℕ) (C : Type u)
    [CommRing C] [Algebra B C]
    (P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (projectiveCommGroupScheme (W.map f)).hom) :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    (projectiveCommGroupScheme (W.map f)).IsDrinfeldBasisOver n
        (Spec.map (CommRingCat.ofHom (algebraMap B C))) P Q ↔
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver n
        (Spec.map (CommRingCat.ofHom (algebraMap A C)))
        (coefficientTestSectionEquiv W f C P) (coefficientTestSectionEquiv W f C Q) := by
  letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  exact (isDrinfeldBasisOver_projectiveCoefficient_iff W f
    (Spec.map (CommRingCat.ofHom (algebraMap B C))) n P Q).trans
      (coefficient_basis_rebase (projectiveCommGroupScheme W) n
        (coefficient_testSpecMap_comp f C) _ _)

/-- Actual coefficient-changed points correspond on every test algebra. -/
def coefficientDrinfeldPointsEquiv (n : ℕ) (C : Type u)
    [CommRing C] [Algebra B C] :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    (projectiveCommGroupScheme (W.map f)).DrinfeldPoints (R := B) n C ≃
      (projectiveCommGroupScheme W).DrinfeldPoints (R := A) n C := by
  letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  exact Equiv.subtypeEquiv
    ((coefficientTestSectionEquiv W f C).prodCongr (coefficientTestSectionEquiv W f C))
    (fun PQ => coefficientTestSectionEquiv_basis W f n C PQ.1 PQ.2)

@[simp] theorem coefficientDrinfeldPointsEquiv_fst (n : ℕ)
    {C : Type u} [CommRing C] [Algebra B C]
    (x : (projectiveCommGroupScheme (W.map f)).DrinfeldPoints (R := B) n C) :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    (coefficientDrinfeldPointsEquiv W f n C x).1.1.1 =
      x.1.1.1 ≫ projectiveCoefficientMap W f := rfl

@[simp] theorem coefficientDrinfeldPointsEquiv_snd (n : ℕ)
    {C : Type u} [CommRing C] [Algebra B C]
    (x : (projectiveCommGroupScheme (W.map f)).DrinfeldPoints (R := B) n C) :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    (coefficientDrinfeldPointsEquiv W f n C x).1.2.1 =
      x.1.2.1 ≫ projectiveCoefficientMap W f := rfl

/-- Scalar extension commutes with the constructed coefficient-point equivalence. -/
theorem coefficientDrinfeldPointsEquiv_map (n : ℕ)
    {C D : Type u} [CommRing C] [Algebra B C] [CommRing D] [Algebra B D]
    (φ : C →ₐ[B] D)
    (x : (projectiveCommGroupScheme (W.map f)).DrinfeldPoints (R := B) n C) :
    letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
    letI : Algebra A D := ((algebraMap B D).comp f).toAlgebra
    coefficientDrinfeldPointsEquiv W f n D
        ((projectiveCommGroupScheme (W.map f)).drinfeldPointMap (R := B) n φ x) =
      (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
        (coefficientDrinfeldTestAlgHom f φ) (coefficientDrinfeldPointsEquiv W f n C x) := by
  letI : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  letI : Algebra A D := ((algebraMap B D).comp f).toAlgebra
  apply (projectiveCommGroupScheme W).drinfeldPoint_ext (R := A) n
  · simp only [coefficientDrinfeldPointsEquiv_fst,
      CommGroupSchemeOver.drinfeldPointMap_fst, Category.assoc]
    rfl
  · simp only [coefficientDrinfeldPointsEquiv_snd,
      CommGroupSchemeOver.drinfeldPointMap_snd, Category.assoc]
    rfl

end VasiuICM.WeierstrassCubic
