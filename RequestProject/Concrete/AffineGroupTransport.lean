import RequestProject.Concrete.AffineGroupProperties

/-!
# Transport of closed subgroups across coordinate bialgebra equivalences

An equivalence of coordinate Hopf algebras identifies the corresponding
ambient affine groups contravariantly.  This file packages transport of actual
closed subgroups and proves that transport is injective.  The latter is the
descent step needed to turn represented SGA 3 overlap equality in a direct
`GL_n` model back into equality in the original base-changed ambient.
-/

namespace VasiuICM

universe u v w

namespace AffineGroupHopf.ClosedSubgroup

variable {R : Type u} [CommRing R]
variable {G : AffineGroupHopf.{u, v} R} {G' : AffineGroupHopf.{u, w} R}

/-- Transport a closed subgroup along an equivalence of ambient coordinate
Hopf algebras. -/
noncomputable def transport
    (e : G.Coord ≃ₐc[R] G'.Coord) (H : G.ClosedSubgroup) :
    G'.ClosedSubgroup :=
  ⟨HopfIdeal.map e.toBialgHom H.ideal⟩

@[simp]
theorem transport_ideal (e : G.Coord ≃ₐc[R] G'.Coord)
    (H : G.ClosedSubgroup) :
    (transport e H).ideal.toIdeal =
      Ideal.map e.toAlgEquiv.toAlgHom H.ideal.toIdeal :=
  rfl

/-- Transport identifies the two quotient coordinate algebras, not merely
their ambient ideals. -/
noncomputable def transportQuotientEquiv
    (e : G.Coord ≃ₐc[R] G'.Coord) (H : G.ClosedSubgroup) :
    H.toAffineGroup.Coord ≃ₐ[R] (transport e H).toAffineGroup.Coord := by
  apply Ideal.quotientEquivAlg H.ideal.toIdeal
    (transport e H).ideal.toIdeal e.toAlgEquiv
  rfl

/-- Naturality of the quotient coordinate map under transport of a closed
subgroup: transport sends the class of an ambient function to the class of
the transported ambient function. -/
@[simp]
theorem transportQuotientEquiv_mkAlgHom
    (e : G.Coord ≃ₐc[R] G'.Coord) (H : G.ClosedSubgroup) (a : G.Coord) :
    transportQuotientEquiv e H (H.ideal.mkAlgHom a) =
      (transport e H).ideal.mkAlgHom (e a) :=
  rfl

/-- The canonical quotient map is independent of how an equal closed subgroup
is presented.  This is the proof-transport lemma needed when an overlap
comparison is represented by an equality of dependent subgroup terms. -/
@[simp]
theorem castQuotientCoord_mkAlgHom
    {H K : G.ClosedSubgroup} (h : H = K) (a : G.Coord) :
    AlgEquiv.cast (R := R)
      (A := fun L : G.ClosedSubgroup => L.toAffineGroup.Coord)
        h (H.ideal.mkAlgHom a) = K.ideal.mkAlgHom a := by
  subst h
  rfl

/-- Flatness of the represented subgroup is preserved by transport of its
ambient coordinate Hopf algebra. -/
theorem transport_isFlat (e : G.Coord ≃ₐc[R] G'.Coord)
    (H : G.ClosedSubgroup) (h : H.toAffineGroup.IsFlat) :
    (transport e H).toAffineGroup.IsFlat := by
  letI : Module.Flat R H.toAffineGroup.Coord := h
  exact Module.Flat.of_linearEquiv
    (transportQuotientEquiv e H).symm.toLinearEquiv

/-- Smoothness of the represented subgroup is preserved by transport of its
ambient coordinate Hopf algebra. -/
theorem transport_isSmooth (e : G.Coord ≃ₐc[R] G'.Coord)
    (H : G.ClosedSubgroup) (h : H.toAffineGroup.IsSmooth) :
    (transport e H).toAffineGroup.IsSmooth := by
  letI : Algebra.Smooth R H.toAffineGroup.Coord := h
  exact Algebra.Smooth.of_equiv (transportQuotientEquiv e H)

/-- Transport along a bialgebra equivalence is injective on represented closed
subgroups. -/
theorem transport_injective (e : G.Coord ≃ₐc[R] G'.Coord) :
    Function.Injective (transport e) := by
  intro H₁ H₂ h
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  have hi := congrArg (fun H : G'.ClosedSubgroup => H.ideal.toIdeal) h
  let er := e.toAlgEquiv.toRingEquiv
  change Ideal.map er.toRingHom H₁.ideal.toIdeal =
    Ideal.map er.toRingHom H₂.ideal.toIdeal at hi
  have hisymm := congrArg
    (Ideal.map er.symm.toRingHom) hi
  calc
    H₁.ideal.toIdeal =
        Ideal.map er.symm.toRingHom
          (Ideal.map er.toRingHom H₁.ideal.toIdeal) := by
      symm
      exact Ideal.map_of_equiv er
    _ = Ideal.map er.symm.toRingHom
          (Ideal.map er.toRingHom H₂.ideal.toIdeal) := hisymm
    _ = H₂.ideal.toIdeal := Ideal.map_of_equiv er

end AffineGroupHopf.ClosedSubgroup

end VasiuICM
