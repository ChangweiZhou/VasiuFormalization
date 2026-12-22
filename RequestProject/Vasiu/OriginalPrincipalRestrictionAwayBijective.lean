import RequestProject.Vasiu.OriginalPrincipalOverlapTransition
import RequestProject.Vasiu.OriginalPrincipalOverlapUnitIdeal
import RequestProject.Vasiu.CanonicalAwayBijectiveLocalization

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original affine restriction has bijective canonical Away maps on
its actual common-principal cover, through the SAME original piece ring. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

 theorem affineRestriction_awayMap_bijective
    (U V : A.carrier.affineOpens) (hVU : V.1 ≤ U.1)
    (b : Γ(A.carrier,U.1)) (hb : A.carrier.basicOpen b ≤ V.1) :
    Function.Bijective (Localization.awayMap
      (A.carrier.presheaf.map (homOfLE hVU).op).hom b) := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra V.1
  let W := A.carrier.basicOpen b
  letI := A.hom.sectionsAlgebra W
  let φ := (A.carrier.presheaf.map (homOfLE hVU).op).hom
  have hw : W = A.carrier.basicOpen (φ b) := by
    change A.carrier.basicOpen b = A.carrier.basicOpen
      ((A.carrier.presheaf.map (homOfLE hVU).op) b)
    rw [Scheme.basicOpen_res,inf_eq_right.mpr hb]
  let eU := A.affineAtlasLocalizationEquiv U W (A.carrier.basicOpen_le b) b rfl
  let eV := A.affineAtlasLocalizationEquiv V W hb (φ b) hw
  have he : eV.toRingHom.comp (Localization.awayMap φ b) = eU.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    ext z
    change eV (Localization.awayMap φ b
      (algebraMap Γ(A.carrier,U.1) (Localization.Away b) z)) =
      eU (algebraMap Γ(A.carrier,U.1) (Localization.Away b) z)
    have hz : Localization.awayMap φ b
        (algebraMap Γ(A.carrier,U.1) (Localization.Away b) z) =
        algebraMap Γ(A.carrier,V.1) (Localization.Away (φ b)) (φ z) := by
      simp [Localization.awayMap,IsLocalization.Away.map]
    rw [hz]
    rw [A.affineAtlasLocalizationEquiv_algebraMap V W hb (φ b) hw,
      A.affineAtlasLocalizationEquiv_algebraMap U W (A.carrier.basicOpen_le b) b rfl]
    have hc := A.carrier.presheaf.map_comp (homOfLE hVU).op (homOfLE hb).op
    exact (congrArg (fun f => f.hom z) hc).symm
  have hcomp : Function.Bijective
      ((eV : _ → _) ∘ Localization.awayMap φ b) := by
    change Function.Bijective (eV.toRingHom.comp (Localization.awayMap φ b))
    rw [he]
    exact eU.bijective
  exact (Function.Bijective.of_comp_iff' eV.bijective _).mp hcomp

 theorem principalOverlap_restriction_awayMap_bijective
    (U V : A.carrier.affineOpens) (hUV : IsAffineOpen (U.1 ⊓ V.1))
    (D : AffinePrincipalOverlapData U V) (i : D.points) :
    Function.Bijective (Localization.awayMap
      (A.carrier.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left)).op).hom
      (D.left i)) := by
  apply A.affineRestriction_awayMap_bijective U ⟨U.1 ⊓ V.1,hUV⟩ inf_le_left
  exact le_inf (A.carrier.basicOpen_le (D.left i))
    ((D.sameOpen i).le.trans (A.carrier.basicOpen_le (D.right i)))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineRestriction_awayMap_bijective
#print axioms VasiuICM.AbelianSchemeCore.principalOverlap_restriction_awayMap_bijective
