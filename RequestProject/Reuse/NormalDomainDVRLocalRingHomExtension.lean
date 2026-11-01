import RequestProject.Reuse.NormalFractionDVRSeparator

/-! Coordinatewise descent of actual fraction-field ring maps to a normal
Noetherian domain. The DVR separator is constructed by the imported theorem;
local lifts are genuine ring maps into the actual prime localizations. -/
noncomputable section
namespace VasiuICM.NormalFractionSeparator

section CoordinateDescent
variable (A : Type*) [CommRing A] [IsDomain A]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
variable {B : Type*} [CommRing B]

theorem existsUnique_ringHom_of_coordinates
    (f : B →+* K) (hval : ∀ b : B, f b ∈ Set.range (algebraMap A K)) :
    ∃! g : B →+* A, (algebraMap A K).comp g = f := by
  classical
  choose φ hφ using hval
  let g : B →+* A :=
    { toFun := φ
      map_one' := IsFractionRing.injective A K (by simp only [hφ, map_one])
      map_mul' := fun a b => IsFractionRing.injective A K (by simp only [hφ, map_mul])
      map_zero' := IsFractionRing.injective A K (by simp only [hφ, map_zero])
      map_add' := fun a b => IsFractionRing.injective A K (by simp only [hφ, map_add]) }
  refine ⟨g, ?_, ?_⟩
  · ext b
    exact hφ b
  · intro h hh
    ext b
    apply IsFractionRing.injective A K
    exact (congrArg (fun k : B →+* K => k b) hh).trans (hφ b).symm

/-- The descended map automatically preserves any given compatible ground map. -/
theorem descended_ringHom_respects_ground
    (O : Type*) [CommRing O] [Algebra O A] [Algebra O K] [IsScalarTower O A K]
    [Algebra O B] (f : B →+* K) (g : B →+* A)
    (hg : (algebraMap A K).comp g = f)
    (hf : f.comp (algebraMap O B) = algebraMap O K) :
    g.comp (algebraMap O B) = algebraMap O A := by
  ext r
  apply IsFractionRing.injective A K
  calc
    algebraMap A K (g (algebraMap O B r)) = f (algebraMap O B r) :=
      congrArg (fun k : B →+* K => k (algebraMap O B r)) hg
    _ = algebraMap O K r := congrArg (fun k : O →+* K => k r) hf
    _ = algebraMap A K (algebraMap O A r) := IsScalarTower.algebraMap_apply O A K r

end CoordinateDescent

section NormalDomain
variable (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
variable {B : Type*} [CommRing B]

/-- All DVR-local lifts force every coordinate of f into the original domain. -/
theorem coordinates_in_domain_of_dvr_local_lifts
    (f : B →+* K)
    (hloc : ∀ q : Ideal A, ∀ hq : q.IsPrime,
      ∀ _ : @IsDiscreteValuationRing (Localization.AtPrime q) _
        (IsLocalization.isDomain_of_local_atPrime hq),
      ∃ g : B →+* Localization.AtPrime q,
        (Localization.mapToFractionRing K q.primeCompl (Localization.AtPrime q)
          (@Ideal.primeCompl_le_nonZeroDivisors A _ _ q hq)).toRingHom.comp g = f) :
    ∀ b : B, f b ∈ Set.range (algebraMap A K) := by
  intro b
  by_contra hb
  obtain ⟨q, hq, hdvr, hbad⟩ := exists_dvr_fraction_separator A K (f b) hb
  obtain ⟨g, hg⟩ := hloc q hq hdvr
  have hmem : f b ∈ (Localization.mapToFractionRing K q.primeCompl
      (Localization.AtPrime q) (@Ideal.primeCompl_le_nonZeroDivisors A _ _ q hq)).range :=
    ⟨g b, congrArg (fun k : B →+* K => k b) hg⟩
  apply hbad
  exact (Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField
    (K := K) (S := q.primeCompl)
    (hS := @Ideal.primeCompl_le_nonZeroDivisors A _ _ q hq)
    (B := Localization.AtPrime q) (x := f b)).mp hmem

/-- Unique actual ring-map extension, with no assumed intersection/separator
or supplied extension property for the normal domain. -/
theorem existsUnique_ringHom_of_dvr_local_lifts
    (f : B →+* K)
    (hloc : ∀ q : Ideal A, ∀ hq : q.IsPrime,
      ∀ _ : @IsDiscreteValuationRing (Localization.AtPrime q) _
        (IsLocalization.isDomain_of_local_atPrime hq),
      ∃ g : B →+* Localization.AtPrime q,
        (Localization.mapToFractionRing K q.primeCompl (Localization.AtPrime q)
          (@Ideal.primeCompl_le_nonZeroDivisors A _ _ q hq)).toRingHom.comp g = f) :
    ∃! g : B →+* A, (algebraMap A K).comp g = f :=
  existsUnique_ringHom_of_coordinates A K f
    (coordinates_in_domain_of_dvr_local_lifts A K f hloc)

end NormalDomain
end VasiuICM.NormalFractionSeparator
#print axioms VasiuICM.NormalFractionSeparator.existsUnique_ringHom_of_coordinates
#print axioms VasiuICM.NormalFractionSeparator.coordinates_in_domain_of_dvr_local_lifts
#print axioms VasiuICM.NormalFractionSeparator.existsUnique_ringHom_of_dvr_local_lifts
#print axioms VasiuICM.NormalFractionSeparator.descended_ringHom_respects_ground
