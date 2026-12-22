import RequestProject.Vasiu.NativeTranslationDifferenceCongruence
import RequestProject.Vasiu.NativeSourceDifferenceKernelLift
import Mathlib.AlgebraicGeometry.Gluing

/-! A literal splitting of the whole multiplication kernel gives arbitrary-
test congruence for maps invariant under its component translations. The
final full-basis application produces this splitting; it is not a geometric-
point or cardinality criterion. This helper is explicitly Scheme.{0}. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) (n : ℕ)
variable {I : Type}
variable (P : I → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (e : (∐ fun _ : I => (Spec (CommRingCat.of R))) ≅ G.torsionCarrier n)
variable (he : ∀ i, Sigma.ι (fun _ : I => (Spec (CommRingCat.of R))) i ≫ e.hom ≫ G.torsionIncl n = (P i).val)
variable {Z : Scheme} (f : G.carrier ⟶ Z)

include he in
theorem splitKernel_invariant_congruence
    (hf : ∀ i, (G.sectionTranslationIso (P i)).hom ≫ f = f)
    {U : Over (Spec (CommRingCat.of R))} (x y : U ⟶ G.overObj)
    (hxy : x ≫ G.mulByNOver n = y ≫ G.mulByNOver n) :
    x.left ≫ f = y.left ≫ f := by
  let k : U.left ⟶ G.torsionCarrier n :=
    G.sourceDifferenceKernelLift G (G.mulByNOver n) x y hxy
  have hk : k ≫ G.torsionIncl n = (x*y⁻¹).left :=
    G.sourceDifferenceKernelLift_fst G (G.mulByNOver n) x y hxy
  let C : (G.torsionCarrier n).OpenCover :=
    (sigmaOpenCover (fun _ : I => (Spec (CommRingCat.of R)))).pushforwardIso e.hom
  let D : U.left.OpenCover := C.pullback₁ k
  apply D.hom_ext
  intro i
  let u := D.f i
  let v := C.pullbackHom k i
  have hi : C.f i ≫ G.torsionIncl n = (P i).val := he i
  have hmap : v ≫ C.f i = u ≫ k := C.pullbackHom_map k i
  have hd : v ≫ (P i).val = u ≫ (x*y⁻¹).left := by
    have h := congrArg (fun a => a ≫ G.torsionIncl n) hmap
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

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.splitKernel_invariant_congruence
