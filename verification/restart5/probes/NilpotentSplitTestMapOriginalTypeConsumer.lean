import RequestProject.Reuse.NilpotentSplitTestMap

noncomputable section
open VasiuNilpotentSplitTest
namespace NilpotentSplitTestMapOriginalConsumer
universe uA uN uN' uN'' uk
variable (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (N' : Type uN') [NonUnitalCommRing N'] [Module A N']
  [IsScalarTower A N' N'] [SMulCommClass A N' N']
  (φ : N →ₙₐ[A] N')

variable (k : Type uk) [CommRing k] (ρ : A →+* k)

variable (N'' : Type uN'') [NonUnitalCommRing N''] [Module A N'']
  [IsScalarTower A N'' N''] [SMulCommClass A N'' N'']
  (ψ : N' →ₙₐ[A] N'')

def map_originalType : Unitization A N →+* Unitization A N' := by
  exact VasiuNilpotentSplitTest.map A N N' φ

theorem map_fst_originalType (x : Unitization A N) : (map A N N' φ x).fst = x.fst := by
  exact VasiuNilpotentSplitTest.map_fst A N N' φ x

theorem map_snd_originalType (x : Unitization A N) : (map A N N' φ x).snd = φ x.snd := by
  exact VasiuNilpotentSplitTest.map_snd A N N' φ x

theorem map_inr_originalType (x : N) : map A N N' φ (x : Unitization A N) = (φ x : Unitization A N') := by
  exact VasiuNilpotentSplitTest.map_inr A N N' φ x

theorem augmentation_map_originalType : (augmentation A N').comp (map A N N' φ) = augmentation A N := by
  exact VasiuNilpotentSplitTest.augmentation_map A N N' φ

theorem map_section_originalType : (map A N N' φ).comp (sectionMap A N) = sectionMap A N' := by
  exact VasiuNilpotentSplitTest.map_section A N N' φ

theorem map_residue_originalType : (residue A N' ρ).comp (map A N N' φ) =
    (RingHom.id k).comp (residue A N ρ) := by
  exact VasiuNilpotentSplitTest.map_residue A N N' φ k ρ

theorem map_id_originalType : map A N N (NonUnitalAlgHom.id A N) = RingHom.id (Unitization A N) := by
  exact VasiuNilpotentSplitTest.map_id A N

theorem map_comp_originalType : (map A N' N'' ψ).comp (map A N N' φ) = map A N N'' (ψ.comp φ) := by
  exact VasiuNilpotentSplitTest.map_comp A N N' φ N'' ψ

theorem map_surjective_originalType (hφ : Function.Surjective φ) : Function.Surjective (map A N N' φ) := by
  exact VasiuNilpotentSplitTest.map_surjective A N N' φ hφ

end NilpotentSplitTestMapOriginalConsumer
