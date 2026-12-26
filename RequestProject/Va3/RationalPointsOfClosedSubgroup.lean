import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# Rational points of a closed subgroup (step towards [De1, 1.15], Va3 3.2.14)

For a closed immersion `φ : G → H` of affine groups over `k` and an injective `k`-algebra map
`ι : A → B`, an `A`-point of `H` whose image in `H(B)` comes from `G(B)` already comes from
`G(A)`. With `A = ℚ` and `B = 𝔸_f` this is `G(ℚ) = H(ℚ) ∩ G(𝔸_f)`, the group-theoretic input of
the infinite-level injectivity in Deligne's proof; with `A = ℤ_(p)`-points it gives the
`ℤ_(p)`-version used by Vasiu.
-/

namespace VasiuICM.AffineGroupHopf

variable {k : Type*} [CommRing k] {G H : AffineGroupHopf k}

theorem Hom.IsClosedImmersion.exists_pointsMap_eq_of_mapAlg {φ : AffineGroupHopf.Hom G H}
    (hφ : φ.IsClosedImmersion) {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (ι : A →ₐ[k] B) (hι : Function.Injective ι) (x : H.Points A) (y : G.Points B)
    (hxy : Points.mapAlg H ι x = Hom.pointsMap φ y) :
    ∃ x' : G.Points A, Hom.pointsMap φ x' = x := by
  have hker : ∀ a ∈ RingHom.ker ((φ : H.Coord →ₐ[k] G.Coord) : H.Coord →+* G.Coord),
      a ∈ RingHom.ker (Points.toAlgHom x : H.Coord →+* A) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    apply hι
    have h1 := congrArg (fun z : H.Points B => Points.toAlgHom z a) hxy
    change ι (Points.toAlgHom x a) = Points.toAlgHom y ((φ : H.Coord →ₐ[k] G.Coord) a) at h1
    change ι (Points.toAlgHom x a) = ι 0
    rw [h1, map_zero]
    change Points.toAlgHom y (((φ : H.Coord →ₐ[k] G.Coord) : H.Coord →+* G.Coord) a) = 0
    rw [ha, map_zero]
  let x' : G.Coord →ₐ[k] A := AlgHom.liftOfSurjective (φ : H.Coord →ₐ[k] G.Coord) hφ
    (Points.toAlgHom x) hker
  refine ⟨Points.ofAlgHom x', ?_⟩
  apply Points.toAlgHom_injective
  apply AlgHom.ext
  intro a
  exact AlgHom.liftOfSurjective_apply (φ : H.Coord →ₐ[k] G.Coord) hφ (Points.toAlgHom x) hker a

end VasiuICM.AffineGroupHopf
