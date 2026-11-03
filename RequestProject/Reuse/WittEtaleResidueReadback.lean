import RequestProject.Reuse.WittRootSameResidue
import RequestProject.Reuse.MonicIntegerEtaleResidue

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
variable (w : WittVector p (ResidueField R))
variable (hw : (F.map (Int.castRingHom (WittVector p (ResidueField R)))).IsRoot w)
variable (hwu : IsUnit ((F.map (Int.castRingHom (WittVector p (ResidueField R)))).derivative.eval w))
variable (hc : WittVector.constantCoeff w = residue R a)

include hc in
theorem wittEtale_constantCoeff_map :
    (WittVector.constantCoeff : WittVector p (ResidueField R) →+* ResidueField R).comp
      (monicIntegerEtaleRootMap _ F hF w hw hwu).toRingHom =
        monicIntegerEtaleResidueMap R F hF a ha hu := by
  have ht : ((WittVector.constantCoeff : WittVector p (ResidueField R) →+* ResidueField R).comp
      (monicIntegerEtaleRootMap _ F hF w hw hwu).toRingHom).toIntAlgHom =
      (monicIntegerEtaleResidueMap R F hF a ha hu).toIntAlgHom := by
    apply (monicIntegerEtalePair F hF).hom_ext
    change WittVector.constantCoeff (monicIntegerEtaleRootMap _ F hF w hw hwu _) =
      monicIntegerEtaleResidueMap R F hF a ha hu _
    rw [monicIntegerEtaleRootMap_root, monicIntegerEtaleResidueMap_root, hc]
  exact congrArg AlgHom.toRingHom ht

include hc in
theorem wittEtale_residue_kernel :
    RingHom.ker ((WittVector.constantCoeff : WittVector p (ResidueField R) →+* ResidueField R).comp
      (monicIntegerEtaleRootMap _ F hF w hw hwu).toRingHom) =
        monicIntegerEtaleResiduePrime R F hF a ha hu := by
  rw [wittEtale_constantCoeff_map R p F hF a ha hu w hw hwu hc]
  rfl
end VasiuICM
#print axioms VasiuICM.wittEtale_constantCoeff_map
#print axioms VasiuICM.wittEtale_residue_kernel
