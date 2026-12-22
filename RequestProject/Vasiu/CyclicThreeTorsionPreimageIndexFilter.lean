import RequestProject.Vasiu.CyclicKernelTorsionPreimage
import RequestProject.Vasiu.CyclicThreeTargetDifferenceIndex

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

theorem torsionPreimage_upperIndex_second_killed
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (N : ℕ) [NeZero N] [Etale (G.torsion (3*N)).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (hN : G.mulByN N ≫ φ.left = φ.left ≫ H.mulByN N)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (3*N) (𝟙 S) A B)
    (e : (∐ fun _ : Fin 3 => S) ≅ pullback φ.left H.one)
    (he : ∀ i : Fin 3, Sigma.ι (fun _ : Fin 3 => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (3*N)) * (i.val : ZMod (3*N)), 0)))
    (x : (pullback (φ.left : G.carrier ⟶ H.carrier) (H.torsionIncl N) : Scheme.{u}))
    (v : ZMod (3*N) × ZMod (3*N)) (s : S)
    (hx : pullback.fst φ.left (H.torsionIncl N) x =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv v) s) :
    (N : ZMod (3*N)) * v.2 = 0 := by
  obtain ⟨hA,hB⟩ := hb.generators_pow_eq_one G (𝟙 S) (by have := NeZero.pos N; omega)
  let k := G.torsionPreimageToKernel H φ.left N hN
  let D := sigmaOpenCover (fun _ : Fin 3 => S)
  let i : Fin 3 := D.idx (e.inv (k x))
  obtain ⟨t,ht⟩ := D.covers (e.inv (k x))
  change Sigma.ι (fun _ : Fin 3 => S) i t = e.inv (k x) at ht
  have hkt : (Sigma.ι (fun _ : Fin 3 => S) i ≫ e.hom) t = k x := by
    change e.hom (Sigma.ι (fun _ : Fin 3 => S) i t) = k x
    rw [ht]
    change (e.inv ≫ e.hom) (k x) = k x
    rw [e.inv_hom_id]
    rfl
  have hk := congrArg (fun q => q x) (G.torsionPreimageToKernel_fst H φ.left N hN)
  change pullback.fst φ.left H.one (k x) =
    G.mulByN N (pullback.fst φ.left (H.torsionIncl N) x) at hk
  rw [hx, ← hkt] at hk
  change (Sigma.ι (fun _ : Fin 3 => S) i ≫ e.hom ≫ pullback.fst φ.left H.one) t =
    (G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
      (DrinfeldIndex.pairEquiv v) ≫ G.mulByN N) s at hk
  rw [he, G.basisTuple_mulByN_index (𝟙 S) A B hA hB v N] at hk
  have hi := G.basis_indices_eq_of_section_intersection A B hb _ _ s t hk.symm
  have hs := congrArg Prod.snd hi
  change N • v.2 = 0 at hs
  simpa only [nsmul_eq_mul] using! hs

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionPreimage_upperIndex_second_killed
