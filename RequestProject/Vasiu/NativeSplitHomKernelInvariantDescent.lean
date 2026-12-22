import RequestProject.Vasiu.NativeTranslationDifferenceCongruence
import RequestProject.Vasiu.NativeSourceDifferenceKernelLift
import Mathlib.AlgebraicGeometry.Gluing
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-! A literal splitting of the whole actual homomorphism kernel gives arbitrary-
test congruence for maps invariant under its component translations. The
positive period application produces this splitting; it is not a geometric-
point or cardinality criterion. This helper is explicitly Scheme.{0}. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
variable {I : Type}
variable (P : I → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (e : (∐ fun _ : I => (Spec (CommRingCat.of R))) ≅ pullback φ.left H.one)
variable (he : ∀ i, Sigma.ι (fun _ : I => (Spec (CommRingCat.of R))) i ≫ e.hom ≫ pullback.fst φ.left H.one = (P i).val)
variable {Z : Scheme} (f : G.carrier ⟶ Z)

include he in
theorem splitHomKernel_invariant_congruence
    (hf : ∀ i, (G.sectionTranslationIso (P i)).hom ≫ f = f)
    {U : Over (Spec (CommRingCat.of R))} (x y : U ⟶ G.overObj)
    (hxy : x ≫ φ = y ≫ φ) :
    x.left ≫ f = y.left ≫ f := by
  let k : U.left ⟶ pullback φ.left H.one :=
    G.sourceDifferenceKernelLift H φ x y hxy
  have hk : k ≫ pullback.fst φ.left H.one = (x*y⁻¹).left :=
    G.sourceDifferenceKernelLift_fst H φ x y hxy
  let C : (pullback φ.left H.one).OpenCover :=
    (sigmaOpenCover (fun _ : I => (Spec (CommRingCat.of R)))).pushforwardIso e.hom
  let D : U.left.OpenCover := C.pullback₁ k
  apply D.hom_ext
  intro i
  let u := D.f i
  let v := C.pullbackHom k i
  have hi : C.f i ≫ pullback.fst φ.left H.one = (P i).val := he i
  have hmap : v ≫ C.f i = u ≫ k := C.pullbackHom_map k i
  have hd : v ≫ (P i).val = u ≫ (x*y⁻¹).left := by
    have h := congrArg (fun a => a ≫ pullback.fst φ.left H.one) hmap
    simpa only [Category.assoc, hi, hk] using! h
  have hbase : v = u ≫ U.hom := by
    have hP : (P i).val ≫ G.hom = 𝟙 (Spec (CommRingCat.of R)) :=
      (P i).property
    have hdiff : (x*y⁻¹).left ≫ G.hom = U.hom := (x*y⁻¹).w
    calc
      v = (v ≫ (P i).val) ≫ G.hom := by
        rw [Category.assoc, hP]
        exact (Category.comp_id v).symm
      _ = (u ≫ (x*y⁻¹).left) ≫ G.hom :=
        congrArg (fun a => a ≫ G.hom) hd
      _ = u ≫ U.hom := by rw [Category.assoc, hdiff]
  let j : Over.mk (u ≫ U.hom) ⟶ U := Over.homMk u rfl
  have hdloc : ((j ≫ x)*(j ≫ y)⁻¹).left = (u ≫ U.hom) ≫ (P i).val := by
    have hh : (j ≫ x)*(j ≫ y)⁻¹ = j ≫ (x*y⁻¹) := by
      rw [MonObj.comp_mul, GrpObj.comp_inv]
    have hl := congrArg (fun a : Over.mk (u ≫ U.hom) ⟶ G.overObj => a.left) hh
    exact hl.trans (hd.symm.trans (congrArg (fun a => a ≫ (P i).val) hbase))
  have hlocal := G.native_difference_label_congruence f (P i) (hf i)
    (j ≫ x) (j ≫ y) hdloc
  change (u ≫ x.left) ≫ f = (u ≫ y.left) ≫ f at hlocal
  change u ≫ (x.left ≫ f) = u ≫ (y.left ≫ f)
  simpa only [Category.assoc] using! hlocal


include he in
theorem splitHomKernel_invariant_cocycle
    (hf : ∀ i, (G.sectionTranslationIso (P i)).hom ≫ f = f) :
    pullback.fst φ.left φ.left ≫ f = pullback.snd φ.left φ.left ≫ f := by
  let a := pullback.fst φ.left φ.left
  let b := pullback.snd φ.left φ.left
  have hab : a ≫ G.hom = b ≫ G.hom := by
    have h := congrArg (fun k => k ≫ H.hom)
      (pullback.condition (f := φ.left) (g := φ.left))
    change (a ≫ φ.left) ≫ H.hom = (b ≫ φ.left) ≫ H.hom at h
    have hφ : φ.left ≫ H.hom = G.hom := φ.w
    simpa only [Category.assoc, hφ] using! h
  let U := Over.mk (a ≫ G.hom)
  let x : U ⟶ G.overObj := Over.homMk a rfl
  let y : U ⟶ G.overObj := Over.homMk b hab.symm
  have hxy : x ≫ φ = y ≫ φ := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  exact G.splitHomKernel_invariant_congruence H φ P e he f hf x y hxy

include he in
/-- Finite flat surjectivity and the PRODUCED original scheme-kernel splitting
suffice for quotient descent; no premature etaleness conclusion is needed. -/
theorem splitHomKernel_invariant_descent [IsAffineHom φ.left] [Flat φ.left] [Surjective φ.left]
    (hf : ∀ i, (G.sectionTranslationIso (P i)).hom ≫ f = f) :
    ∃! h : H.carrier ⟶ Z, φ.left ≫ h = f :=
  FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target φ.left f
    (G.splitHomKernel_invariant_cocycle H φ P e he f hf)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.splitHomKernel_invariant_congruence

#print axioms VasiuICM.CommGroupSchemeOver.splitHomKernel_invariant_descent
