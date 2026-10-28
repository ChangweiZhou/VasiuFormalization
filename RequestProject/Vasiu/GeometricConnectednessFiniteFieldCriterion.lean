import RequestProject.Vasiu.FiniteFieldDisconnectedBaseChange

/-! Finite field tests suffice for the actual geometric-connectedness
predicate over a field. An arbitrary test point is normalized using its
literal Spec.preimage ring map, not a preselected algebra structure. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem geometricallyConnectedFibres_of_finite_field_tests
    {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [QuasiCompact p] [IsSeparated p]
    (hne : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of k)),
      Nonempty ↥(pullback p t : Scheme.{u}))
    (hfinite : ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L],
      ConnectedSpace ↥(pullback p
        (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    HasGeometricallyConnectedFibres p := by
  intro K _ _ t
  letI : Algebra k K := (Spec.preimage t).hom.toAlgebra
  have ht : Spec.map (CommRingCat.ofHom (algebraMap k K)) = t := by
    change Spec.map (Spec.preimage t) = t
    exact Spec.map_preimage t
  have hn : Nonempty ↥(pullback p
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) := by
    rw [ht]
    exact hne K t
  letI := hn
  have hc : ConnectedSpace ↥(pullback p
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) := by
    by_contra hbad
    obtain ⟨L,hL,hkL,hfin,hdisc⟩ :=
      scheme_disconnected_baseChange_detected_finite_field p hbad
    letI := hL
    letI := hkL
    letI := hfin
    exact hdisc (hfinite L)
  exact Eq.mp (congrArg (fun t : Spec (.of K) ⟶ Spec (.of k) =>
    ConnectedSpace ↥(pullback p t : Scheme.{u})) ht) hc

theorem groupScheme_geometricallyConnectedFibres_of_finite_field_tests
    {k : Type u} [Field k] (G : CommGroupSchemeOver (Spec (.of k)))
    [QuasiCompact G.hom] [IsSeparated G.hom]
    (hfinite : ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L],
      ConnectedSpace ↥(pullback G.hom
        (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    HasGeometricallyConnectedFibres G.hom :=
  geometricallyConnectedFibres_of_finite_field_tests G.hom
    (fun K _ t => groupScheme_field_fibre_nonempty G K t) hfinite

end VasiuICM
#print axioms VasiuICM.geometricallyConnectedFibres_of_finite_field_tests
#print axioms VasiuICM.groupScheme_geometricallyConnectedFibres_of_finite_field_tests
