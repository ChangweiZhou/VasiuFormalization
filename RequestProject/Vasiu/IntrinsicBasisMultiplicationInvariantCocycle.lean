import RequestProject.Vasiu.NativeTwoGeneratorTranslationInvariant
import RequestProject.Vasiu.NativeSplitKernelInvariantCongruence
import RequestProject.Vasiu.IntrinsicBasisActualTorsionSplit

/-! A genuine full intrinsic basis produces the WHOLE multiplication-kernel
cocycle from invariance under its two generators. No torsion splitting or
kernel-pair condition is supplied to these conclusions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable (n : ℕ) [Etale (G.torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q)
variable {Z : Scheme} (f : G.carrier ⟶ Z)
variable (hP : (G.sectionTranslationIso P).hom ≫ f = f)
variable (hQ : (G.sectionTranslationIso Q).hom ≫ f = f)

include hb hP hQ in
theorem fullBasis_multiplication_invariant_congruence
    {U : Over (Spec (CommRingCat.of R))} (x y : U ⟶ G.overObj)
    (hxy : x ≫ G.mulByNOver n = y ≫ G.mulByNOver n) :
    x.left ≫ f = y.left ≫ f := by
  obtain ⟨e,he⟩ := hb.exists_actualTorsionSplit G n P Q
  let L : Fin (n*n) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom :=
    fun i => G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q (i.val/n) (i.val%n)
  have hL : ∀ i, Sigma.ι (fun _ : Fin (n*n) => Spec (CommRingCat.of R)) i ≫
      e.hom ≫ G.torsionIncl n = (L i).val := he
  apply G.splitKernel_invariant_congruence n L e hL f _ x y hxy
  intro i
  exact G.native_translation_linComb_invariant f P Q hP hQ (i.val/n) (i.val%n)

include hb hP hQ in
theorem fullBasis_multiplication_invariant_cocycle :
    pullback.fst (G.mulByN n) (G.mulByN n) ≫ f =
      pullback.snd (G.mulByN n) (G.mulByN n) ≫ f := by
  let a := pullback.fst (G.mulByN n) (G.mulByN n)
  let b := pullback.snd (G.mulByN n) (G.mulByN n)
  have hab : a ≫ G.hom = b ≫ G.hom := by
    have h := congrArg (fun k => k ≫ G.hom)
      (pullback.condition (f := G.mulByN n) (g := G.mulByN n))
    simpa only [Category.assoc, G.mulByN_comp_hom] using! h
  let U := Over.mk (a ≫ G.hom)
  let x : U ⟶ G.overObj := Over.homMk a rfl
  let y : U ⟶ G.overObj := Over.homMk b hab.symm
  have hxy : x ≫ G.mulByNOver n = y ≫ G.mulByNOver n := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  exact G.fullBasis_multiplication_invariant_congruence n P Q hb f hP hQ x y hxy

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.fullBasis_multiplication_invariant_congruence
#print axioms VasiuICM.CommGroupSchemeOver.fullBasis_multiplication_invariant_cocycle
