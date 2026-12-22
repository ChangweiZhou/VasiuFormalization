import RequestProject.Reuse.NilpotentSplitTestAlgebra

noncomputable section
namespace VasiuNilpotentSplitTest
universe uA uN uN' uN'' uk
variable (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (N' : Type uN') [NonUnitalCommRing N'] [Module A N']
  [IsScalarTower A N' N'] [SMulCommClass A N' N']
  (φ : N →ₙₐ[A] N')

/-- The genuine unitization map, retaining nonunital multiplication. -/
def map : Unitization A N →+* Unitization A N' :=
  ((Unitization.inrNonUnitalAlgHom A N').comp φ).toAlgHom.toRingHom

theorem map_fst (x : Unitization A N) : (map A N N' φ x).fst = x.fst := by
  simp [map, NonUnitalAlgHom.toAlgHom, Unitization.algebraMap_eq_inl]

theorem map_snd (x : Unitization A N) : (map A N N' φ x).snd = φ x.snd := by
  simp [map, NonUnitalAlgHom.toAlgHom, Unitization.algebraMap_eq_inl]

theorem map_inr (x : N) : map A N N' φ (x : Unitization A N) = (φ x : Unitization A N') := by
  apply Unitization.ext
  · simp [map_fst]
  · simp [map_snd]

theorem augmentation_map : (augmentation A N').comp (map A N N' φ) = augmentation A N := by
  apply RingHom.ext
  intro x
  exact map_fst A N N' φ x

theorem map_section : (map A N N' φ).comp (sectionMap A N) = sectionMap A N' := by
  apply RingHom.ext
  intro x
  apply Unitization.ext
  · simp [map_fst, sectionMap]
  · simp [map_snd, sectionMap]

variable (k : Type uk) [CommRing k] (ρ : A →+* k)

theorem map_residue : (residue A N' ρ).comp (map A N N' φ) =
    (RingHom.id k).comp (residue A N ρ) := by
  apply RingHom.ext
  intro x
  change ρ ((map A N N' φ x).fst) = ρ x.fst
  rw [map_fst]

theorem map_id : map A N N (NonUnitalAlgHom.id A N) = RingHom.id (Unitization A N) := by
  apply RingHom.ext
  intro x
  apply Unitization.ext
  · exact map_fst A N N (NonUnitalAlgHom.id A N) x
  · exact map_snd A N N (NonUnitalAlgHom.id A N) x

variable (N'' : Type uN'') [NonUnitalCommRing N''] [Module A N'']
  [IsScalarTower A N'' N''] [SMulCommClass A N'' N'']
  (ψ : N' →ₙₐ[A] N'')

theorem map_comp : (map A N' N'' ψ).comp (map A N N' φ) = map A N N'' (ψ.comp φ) := by
  apply RingHom.ext
  intro x
  apply Unitization.ext
  · simp only [RingHom.comp_apply, map_fst]
  · simp only [RingHom.comp_apply, map_snd, NonUnitalAlgHom.comp_apply]

theorem map_surjective (hφ : Function.Surjective φ) : Function.Surjective (map A N N' φ) := by
  intro y
  obtain ⟨x, hx⟩ := hφ y.snd
  refine ⟨⟨y.fst, x⟩, ?_⟩
  apply Unitization.ext
  · exact map_fst A N N' φ _
  · simpa only [map_snd] using! hx

end VasiuNilpotentSplitTest
