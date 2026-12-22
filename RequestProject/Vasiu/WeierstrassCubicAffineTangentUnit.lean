import RequestProject.Vasiu.WeierstrassCubicAffinePointSections
import RequestProject.Crystalline.GeometricUnitCriterion

/-! # Disjointness from the inverse makes the tangent denominator a unit

This is an all-ring consequence of actual scheme disjointness. Residue fields
are used only to detect a unit, never to infer an equation over a nonreduced ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Vanishing of the tangent denominator after a coefficient map identifies
the actual affine section with its actual inverse after that map. -/
theorem affineSection_comp_eq_inverse_of_tangent_zero
    (f : AffineCoordinateRing W →ₐ[A] A)
    {B : Type u} [CommRing B] (k : A →+* B)
    (hd : k (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) = 0) :
    Spec.map (CommRingCat.ofHom k) ≫ affineAlgSection W f =
      Spec.map (CommRingCat.ofHom k) ≫ affineAlgSection W f ≫ projectiveNegation W := by
  have hr : k.comp f.toRingHom =
      (k.comp f.toRingHom).comp (affineNegationRingHom W) := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change k (f (algebraMap A (AffineCoordinateRing W) a)) =
          k (f (affineNegationRingHom W (algebraMap A (AffineCoordinateRing W) a)))
        rw [affineNegationRingHom_base]
      · change k (f (affineX W)) = k (f (affineNegationRingHom W (affineX W)))
        rw [affineNegationRingHom_X]
    · change k (f (affineY W)) = k (f (affineNegationRingHom W (affineY W)))
      rw [affineNegationRingHom_Y]
      simp only [map_sub, map_neg, map_mul, f.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
      have hd' : 2 * k (f (affineY W)) + k W.a₁ * k (f (affineX W)) + k W.a₃ = 0 := by
        simpa only [map_add, map_mul, map_ofNat] using! hd
      linear_combination hd'
  simp only [affineAlgSection, Category.assoc, projectiveNegation_affine]
  simp only [affineNegation, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext hr

/-- Disjoint ranges of the actual section and its inverse force a unit
Y-partial derivative over an arbitrary coefficient ring. -/
theorem isUnit_tangent_denominator_of_disjoint_inverse
    (f : AffineCoordinateRing W →ₐ[A] A)
    (hdis : Disjoint (Set.range (affineAlgSection W f))
      (Set.range (affineAlgSection W f ≫ projectiveNegation W))) :
    IsUnit (2 * f (affineY W) + W.a₁ * f (affineX W) + W.a₃) := by
  apply VasiuICM.isUnit_of_field_maps_ne_zero
  intro K _ k hk
  have he := affineSection_comp_eq_inverse_of_tangent_zero W f k hk
  let z : Spec (CommRingCat.of K) := default
  have hz := congrArg (fun m : Spec (CommRingCat.of K) ⟶ projectiveScheme W => m z) he
  apply Set.disjoint_iff_forall_ne.mp hdis
    ⟨(Spec.map (CommRingCat.ofHom k)) z, rfl⟩
    ⟨(Spec.map (CommRingCat.ofHom k)) z, rfl⟩
  simpa only [Scheme.Hom.comp_apply] using! hz

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.isUnit_tangent_denominator_of_disjoint_inverse
