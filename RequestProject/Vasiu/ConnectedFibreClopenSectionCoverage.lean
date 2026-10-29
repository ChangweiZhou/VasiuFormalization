import RequestProject.Vasiu.AbelianSchemeBaseChange
import RequestProject.Vasiu.AbelianSchemeFieldConnected
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.Connected.Clopen

/-! A clopen parameter locus containing the entire identity section covers
all parameters when the actual fibres are preconnected. This is purely
coverage; scheme-theoretic equality still comes from local rigidity. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem clopen_eq_univ_of_preconnected_fibres_of_section
    {X S : Scheme.{u}} (p : X ⟶ S) (e : S ⟶ X) (he : e ≫ p = 𝟙 S)
    (hf : ∀ s : S, PreconnectedSpace (p.fiber s))
    (C : Set X) (hC : IsClopen C) (heC : Set.range e ⊆ C) : C = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let s := p x
  letI : PreconnectedSpace (p.fiber s) := hf s
  have heq : p (e s) = s := by
    have h := congrArg (fun f : S ⟶ S => f s) he
    exact h
  have herange : e s ∈ Set.range (p.fiberι s) := by
    rw [p.range_fiberι]
    exact heq
  obtain ⟨z,hz⟩ := herange
  have hpre : IsClopen ((p.fiberι s) ⁻¹' C) := hC.preimage (p.fiberι s).continuous
  have hne : ((p.fiberι s) ⁻¹' C).Nonempty := by
    refine ⟨z,?_⟩
    change p.fiberι s z ∈ C
    rw [hz]
    exact heC ⟨s,rfl⟩
  have hall := hpre.eq_univ hne
  have hxrange : x ∈ Set.range (p.fiberι s) := by
    rw [p.range_fiberι]
    rfl
  obtain ⟨w,hw⟩ := hxrange
  have hwC : w ∈ (p.fiberι s) ⁻¹' C := by rw [hall]; trivial
  change p.fiberι s w ∈ C at hwC
  rwa [hw] at hwC

namespace AbelianSchemeCore

theorem clopen_eq_univ_of_contains_identity
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    (C : Set A.carrier) (hC : IsClopen C) (heC : Set.range A.one ⊆ C) :
    C = Set.univ := by
  apply clopen_eq_univ_of_preconnected_fibres_of_section A.hom A.one A.one_hom
    (C := C) (hC := hC) (heC := heC)
  intro s
  let B := A.baseChange (S.fromSpecResidueField s)
  haveI : ConnectedSpace B.carrier := B.carrier_connectedSpace_of_field
  change PreconnectedSpace B.carrier
  infer_instance

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.clopen_eq_univ_of_preconnected_fibres_of_section
#print axioms VasiuICM.AbelianSchemeCore.clopen_eq_univ_of_contains_identity
