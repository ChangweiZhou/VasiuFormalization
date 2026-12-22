import RequestProject.Vasiu.OriginalIdentityComplementFractions
import RequestProject.Vasiu.OriginalOrderThreeFrameCoordinates
import RequestProject.Vasiu.FrameTransitionUnit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- The two identity-chart coordinates generate the actual parameter ideal
when their normalized numerators and common denominator are units. -/
theorem span_identity_coordinates_of_unit_numerators
    {R : Type u} [CommRing R] (t a b c2 c3 : R)
    (h2 : IsUnit c2) (h3 : IsUnit c3)
    (ha : c3*a = t*c2) (hb : c3*b = t^3) :
    Ideal.span ({a,b} : Set R) = Ideal.span {t} := by
  obtain ⟨u2,rfl⟩ := h2
  obtain ⟨u3,rfl⟩ := h3
  have ha' : a = t * ((u2 : R) * (↑u3⁻¹ : R)) := by
    have hh := congrArg (fun z : R => (↑u3⁻¹ : R)*z) ha
    simpa [mul_assoc,mul_left_comm,mul_comm] using! hh
  have hb' : b = t * (t^2 * (↑u3⁻¹ : R)) := by
    have hh := congrArg (fun z : R => (↑u3⁻¹ : R)*z) hb
    simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using! hh
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨_,ha'⟩
    · exact Ideal.mem_span_singleton.mpr ⟨_,hb'⟩
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    apply Ideal.mem_span_pair.mpr
    refine ⟨(↑u2⁻¹ : R)*(u3 : R),0,?_⟩
    rw [ha']
    calc
      _ = z * ((u2 : R) * (↑u2⁻¹ : R)) * ((u3 : R) * (↑u3⁻¹ : R)) := by ring
      _ = z := by simp

namespace AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

/-- Leading-one coefficients give an ACTUAL common basic-open neighborhood
of the WHOLE identity. Both coefficient units and the restricted identity
ideal are produced there, not assumed. -/
theorem identityChart_common_leadingOne_basicOpen
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t c2 c3 : Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (h2 : IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre c2 = 1)
    (h3 : IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre c3 = 1) :
    let W : A.carrier.affineOpens := A.carrier.affineBasicOpen (U := U) (c2*c3)
    let hWU : W.1 ≤ U.1 := A.carrier.basicOpen_le (c2*c3)
    A.one ⁻¹ᵁ W.1 = ⊤ ∧
      IsUnit (A.carrier.presheaf.map (homOfLE hWU).op c2) ∧
      IsUnit (A.carrier.presheaf.map (homOfLE hWU).op c3) ∧
      A.one.ker.ideal W = Ideal.span {A.carrier.presheaf.map (homOfLE hWU).op t} := by
  dsimp only
  have hc : A.one.app U.1 (c2*c3) = (1 : Γ(S,A.one ⁻¹ᵁ U.1)) := by
    apply (ConcreteCategory.bijective_of_isIso
      (S.presheaf.map (eqToHom hpre.symm).op)).1
    change IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre (c2*c3) =
      S.presheaf.map (eqToHom hpre.symm).op (1 : Γ(S,A.one ⁻¹ᵁ U.1))
    rw [map_mul,h2,h3,mul_one,map_one]
  have hW : A.one ⁻¹ᵁ A.carrier.basicOpen (c2*c3) = ⊤ := by
    rw [Scheme.Hom.preimage_basicOpen,hc,Scheme.basicOpen_one,hpre]
  have hu := RingedSpace.isUnit_res_basicOpen A.carrier.toRingedSpace (c2*c3)
  rw [map_mul] at hu
  refine ⟨hW,isUnit_of_mul_isUnit_left hu,isUnit_of_mul_isUnit_right hu,?_⟩
  rw [← A.one.ker.map_ideal_basicOpen U (c2*c3),hI,Ideal.map_span]
  simp only [Set.image_singleton]
  rfl

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.span_identity_coordinates_of_unit_numerators
#print axioms VasiuICM.AbelianSchemeCore.identityChart_common_leadingOne_basicOpen
