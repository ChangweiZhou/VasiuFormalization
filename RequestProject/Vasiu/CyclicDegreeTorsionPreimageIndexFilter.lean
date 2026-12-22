import RequestProject.Vasiu.CyclicKernelTorsionPreimage
import RequestProject.Vasiu.CyclicDegreeTargetDifferenceIndex

/-! The actual target-torsion preimage can meet only upper source indices
whose second coordinate is killed by N. Detection uses the actual kernel
coproduct and disjoint source section ranges, not rational-point density. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

theorem cyclicDegreePreimage_upperIndex_second_killed
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (d N : ℕ) [NeZero d] [NeZero N] [Etale (G.torsion (d*N)).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (hN : G.mulByN N ≫ φ.left = φ.left ≫ H.mulByN N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (d*N) (𝟙 S) A B)
    (hbound : 2 ≤ d*N) (I : Type u) (κ : I → ZMod (d*N))
    (e : (∐ fun _ : I => S) ≅ pullback φ.left H.one)
    (he : ∀ i : I, Sigma.ι (fun _ : I => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (d*N)) * (κ i), 0)))
    (x : (pullback (φ.left : G.carrier ⟶ H.carrier) (H.torsionIncl N) : Scheme.{u}))
    (v : ZMod (d*N) × ZMod (d*N)) (s : S)
    (hx : pullback.fst φ.left (H.torsionIncl N) x =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv v) s) :
    (N : ZMod (d*N)) * v.2 = 0 := by
  obtain ⟨hA,hB⟩ := hb.generators_pow_eq_one G (𝟙 S) hbound
  let k := G.torsionPreimageToKernel H φ.left N hN
  let D := sigmaOpenCover (fun _ : I => S)
  let i : I := D.idx (e.inv (k x))
  obtain ⟨t,ht⟩ := D.covers (e.inv (k x))
  change Sigma.ι (fun _ : I => S) i t = e.inv (k x) at ht
  have hkt : (Sigma.ι (fun _ : I => S) i ≫ e.hom) t = k x := by
    change e.hom (Sigma.ι (fun _ : I => S) i t) = k x
    rw [ht]
    change (e.inv ≫ e.hom) (k x) = k x
    rw [e.inv_hom_id]
    rfl
  have hk := congrArg (fun q => q x) (G.torsionPreimageToKernel_fst H φ.left N hN)
  change pullback.fst φ.left H.one (k x) =
    G.mulByN N (pullback.fst φ.left (H.torsionIncl N) x) at hk
  rw [hx, ← hkt] at hk
  change (Sigma.ι (fun _ : I => S) i ≫ e.hom ≫ pullback.fst φ.left H.one) t =
    (G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
      (DrinfeldIndex.pairEquiv v) ≫ G.mulByN N) s at hk
  rw [he, G.basisTuple_mulByN_index (𝟙 S) A B hA hB v N] at hk
  have hi := G.basis_indices_eq_of_section_intersection A B hb _ _ s t hk.symm
  have hs := congrArg Prod.snd hi
  change N • v.2 = 0 at hs
  simpa only [nsmul_eq_mul] using! hs

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreePreimage_upperIndex_second_killed
