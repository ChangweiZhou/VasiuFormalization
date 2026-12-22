import RequestProject.Vasiu.WeierstrassCubicAffineTangentUnit

/-! # Independence of actual affine sections detects a coordinate unit

Disjointness from both Q and its actual inverse forces x(Q)-x(P) to be a
unit over every commutative coefficient ring. The field test uses only the
two original cubic equations and equality of the actual affine section maps.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Evaluation at the inverse affine coordinates uses the existing inverse ring map. -/
def affineInverseAlgHom (f : AffineCoordinateRing W →ₐ[A] A) :
    AffineCoordinateRing W →ₐ[A] A where
  __ := f.toRingHom.comp (affineNegationRingHom W)
  commutes' a := by
    change f (affineNegationRingHom W (algebraMap A (AffineCoordinateRing W) a)) = _
    rw [affineNegationRingHom_base]
    exact f.commutes a

@[simp] theorem affineInverseAlgHom_X (f : AffineCoordinateRing W →ₐ[A] A) :
    affineInverseAlgHom W f (affineX W) = f (affineX W) := by
  change f (affineNegationRingHom W (affineX W)) = _
  rw [affineNegationRingHom_X]

@[simp] theorem affineInverseAlgHom_Y (f : AffineCoordinateRing W →ₐ[A] A) :
    affineInverseAlgHom W f (affineY W) =
      -f (affineY W) - W.a₁ * f (affineX W) - W.a₃ := by
  change f (affineNegationRingHom W (affineY W)) = _
  rw [affineNegationRingHom_Y]
  simp only [map_sub, map_neg, map_mul, f.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- These inverse coordinates retain the original projective inverse morphism. -/
theorem affineInverseAlgHom_section (f : AffineCoordinateRing W →ₐ[A] A) :
    affineAlgSection W (affineInverseAlgHom W f) =
      affineAlgSection W f ≫ projectiveNegation W := by
  simp only [affineAlgSection, Category.assoc, projectiveNegation_affine]
  simp only [affineNegation, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- Equal mapped coordinates give equality of the actual mapped affine sections. -/
theorem affineSection_comp_eq_of_coordinates
    (f g : AffineCoordinateRing W →ₐ[A] A)
    {B : Type u} [CommRing B] (k : A →+* B)
    (hx : k (f (affineX W)) = k (g (affineX W)))
    (hy : k (f (affineY W)) = k (g (affineY W))) :
    Spec.map (CommRingCat.ofHom k) ≫ affineAlgSection W f =
      Spec.map (CommRingCat.ofHom k) ≫ affineAlgSection W g := by
  have hr : k.comp f.toRingHom = k.comp g.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change k (f (algebraMap A (AffineCoordinateRing W) a)) =
          k (g (algebraMap A (AffineCoordinateRing W) a))
        rw [f.commutes, g.commutes]
      · exact hx
    · exact hy
  simp only [affineAlgSection, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext hr

/-- Both geometric independence alternatives are needed and follow from an
intrinsic three-basis. Their coordinate consequence needs no reducedness. -/
theorem isUnit_X_sub_of_disjoint_and_disjoint_inverse
    (f g : AffineCoordinateRing W →ₐ[A] A)
    (hPQ : Disjoint (Set.range (affineAlgSection W f)) (Set.range (affineAlgSection W g)))
    (hPnQ : Disjoint (Set.range (affineAlgSection W f))
      (Set.range (affineAlgSection W g ≫ projectiveNegation W))) :
    IsUnit (g (affineX W) - f (affineX W)) := by
  apply VasiuICM.isUnit_of_field_maps_ne_zero
  intro K _ k hk
  have hx : k (g (affineX W)) = k (f (affineX W)) :=
    sub_eq_zero.mp (by simpa only [map_sub] using! hk)
  have hp := affineCoordinateAlgHom_equation W f
  have hq := affineCoordinateAlgHom_equation W g
  rw [WeierstrassCurve.Affine.equation_iff] at hp hq
  have hp' := congrArg k hp
  have hq' := congrArg k hq
  simp only [map_add, map_mul, map_pow] at hp' hq'
  rw [hx] at hq'
  have hprod : (k (f (affineY W)) - k (g (affineY W))) *
      (k (f (affineY W)) + k (g (affineY W)) +
        k W.a₁ * k (f (affineX W)) + k W.a₃) = 0 := by
    linear_combination hp' - hq'
  let z : Spec (CommRingCat.of K) := default
  rcases mul_eq_zero.mp hprod with hy | hy
  · have he := affineSection_comp_eq_of_coordinates W f g k hx.symm (sub_eq_zero.mp hy)
    apply Set.disjoint_iff_forall_ne.mp hPQ
      ⟨(Spec.map (CommRingCat.ofHom k)) z, rfl⟩
      ⟨(Spec.map (CommRingCat.ofHom k)) z, rfl⟩
    simpa only [Scheme.Hom.comp_apply] using!
      congrArg (fun m : Spec (CommRingCat.of K) ⟶ projectiveScheme W => m z) he
  · have hy' : k (f (affineY W)) = k (affineInverseAlgHom W g (affineY W)) := by
      simp only [affineInverseAlgHom_Y, map_sub, map_neg, map_mul, hx]
      linear_combination hy
    have hx' : k (f (affineX W)) = k (affineInverseAlgHom W g (affineX W)) := by
      rw [affineInverseAlgHom_X, hx]
    have he := affineSection_comp_eq_of_coordinates W f (affineInverseAlgHom W g) k hx' hy'
    rw [affineInverseAlgHom_section] at he
    apply Set.disjoint_iff_forall_ne.mp hPnQ
      ⟨(Spec.map (CommRingCat.ofHom k)) z, rfl⟩
      ⟨(Spec.map (CommRingCat.ofHom k)) z, rfl⟩
    simpa only [Scheme.Hom.comp_apply] using!
      congrArg (fun m : Spec (CommRingCat.of K) ⟶ projectiveScheme W => m z) he

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.isUnit_X_sub_of_disjoint_and_disjoint_inverse
