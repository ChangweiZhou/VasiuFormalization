import RequestProject.Vasiu.CyclicDegreeTorsionPreimageIndexFilter
import RequestProject.Vasiu.IntrinsicTorsionPreimageLabelCover
import RequestProject.Vasiu.CyclicDegreeTargetIndexImage
import RequestProject.Vasiu.CyclicDegreeTargetTorsionLabelDisjoint

/-! Coverage of the literal target labels. The source full basis is pulled
back to the actual target-torsion preimage. Its indices are then filtered by
the genuine cyclic kernel, before their images are identified with target
labels. No map from all upper source torsion to target torsion is asserted. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

theorem cyclicDegreeTargetTorsionLabelMap_surjective
    [IsSeparated G.hom] [IsSeparated H.hom] [SmoothOfRelativeDimension 1 G.hom]
    (d N : ℕ) [NeZero d] [NeZero N] [Etale (G.torsion (d*N)).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] [Surjective φ.left]
    (hN : G.mulByN N ≫ φ.left = φ.left ≫ H.mulByN N)
    (hkill : pullback.fst φ.left H.one ≫ G.mulByN d =
      pullback.snd φ.left H.one ≫ G.one)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (d*N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1)
    (I : Type u) (κ : I → ZMod (d*N))
    (e : (∐ fun _ : I => S) ≅ pullback φ.left H.one)
    (he : ∀ i : I, Sigma.ι (fun _ : I => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (d*N)) * (κ i), 0)))
    (hn : 2 ≤ d*N) :
    Surjective (G.cyclicDegreeTargetTorsionLabelMap H φ d N hn A B hb hker) := by
  let j := G.torsionPreimageToUpper H φ.left N d hN hkill
  obtain ⟨C,idx,r,hr⟩ :=
    IsDrinfeldBasisOver.exists_torsionPreimage_label_cover G (d*N) A B hb j
  obtain ⟨hA,hB⟩ := hb.generators_pow_eq_one G (𝟙 S) hn
  constructor
  intro y
  obtain ⟨x,hxy⟩ := (pullback.snd φ.left (H.torsionIncl N)).surjective y
  obtain ⟨i,u,hi⟩ := C.exists_eq x
  let v : ZMod (d*N) × ZMod (d*N) := DrinfeldIndex.pairEquiv.symm (idx i)
  have hx : pullback.fst φ.left (H.torsionIncl N) x =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv v) (r i u) := by
    have hmap := hr i
    change C.f i ≫ G.torsionPreimageToUpper H φ.left N d hN hkill ≫ G.torsionIncl (d*N) = _ at hmap
    rw [G.torsionPreimageToUpper_incl] at hmap
    have hh := congrArg (fun q => q u) hmap
    simpa only [Scheme.Hom.comp_apply, hi, v, Equiv.apply_symm_apply] using! hh
  have hv := G.cyclicDegreePreimage_upperIndex_second_killed H d N φ hN A B hb hn I κ e he x v (r i u) hx
  obtain ⟨z,c,hc⟩ := DrinfeldIndex.exists_cyclicDegreeUpperIndex d N v hv
  have him := G.cyclicDegreeTargetIndex_image_eq H d N φ A B hA hB hker v z c hc
  rw [G.cyclicDegreeTargetSourceSection_image_basisTuple H d N φ A B z] at him
  refine ⟨Sigma.ι (fun _ : Fin (N*N) => S) (DrinfeldIndex.pairEquiv z) (r i u), ?_⟩
  apply (H.torsionIncl N).isClosedEmbedding.injective
  have hp := congrArg (fun q => q x) (pullback.condition (f := φ.left) (g := H.torsionIncl N))
  simp only [Scheme.Hom.comp_apply, hxy] at hp
  calc
    H.torsionIncl N
        (G.cyclicDegreeTargetTorsionLabelMap H φ d N hn A B hb hker
          (Sigma.ι (fun _ : Fin (N*N) => S) (DrinfeldIndex.pairEquiv z) (r i u))) =
        H.toAnthropicRelativeGroupLaw.basisTupleOver N (𝟙 S)
          (G.cyclicImageFirst H φ A) (G.cyclicDegreeImageSecond H d φ B)
          (DrinfeldIndex.pairEquiv z) (r i u) := by
      exact congrArg (fun q => q (r i u))
        (G.cyclicDegreeTargetTorsionLabelMap_component H φ d N hn A B hb hker
          (DrinfeldIndex.pairEquiv z))
    _ = φ.left (G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
          (DrinfeldIndex.pairEquiv v) (r i u)) := (congrArg (fun q => q (r i u)) him).symm
    _ = φ.left (pullback.fst φ.left (H.torsionIncl N) x) := congrArg φ.left hx.symm
    _ = H.torsionIncl N y := hp

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetTorsionLabelMap_surjective
