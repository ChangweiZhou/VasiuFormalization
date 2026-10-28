import RequestProject.Vasiu.AffineCoefficientTensorNormalization

/-! Flat H0 base change over literal coefficient rings, with canonical ring
and pure-tensor readback on the actual geometric pullback. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
open ActualCech
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
variable {X : Scheme.{u}}

theorem structureSheaf_literal_flat_H0_ringEquiv
    (p : X ⟶ Spec (.of R)) [QuasiCompact p] [IsSeparated p]
    [Module.Flat R D] :
    let g := Spec.map (CommRingCat.ofHom (algebraMap R D))
    letI := p.sectionsAlgebra ⊤
    ∃ E : D ⊗[R] Γ(X,⊤) ≃+* Γ(pullback p g,⊤),
      ∀ d b, E (d ⊗ₜ[R] b) =
        (pullback.snd p g).appTop ((Scheme.ΓSpecIso (.of D)).inv d) *
          (pullback.fst p g).appTop b := by
  dsimp only
  let g := Spec.map (CommRingCat.ofHom (algebraMap R D))
  letI := p.sectionsAlgebra ⊤
  letI : Algebra Γ(Spec (.of R),⊤) Γ(Spec (.of D),⊤) :=
    structureGlobalSectionsAlgebra g
  letI : Algebra Γ(Spec (.of R),⊤) Γ(X,⊤) :=
    structureGlobalSectionsAlgebra p
  letI : Flat g := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    ((RingHom.flat_algebraMap_iff).2 inferInstance)
  have hf : Module.Flat Γ(Spec (.of R),⊤) Γ(Spec (.of D),⊤) :=
    g.flat_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  letI : Algebra Γ(Spec (.of D),⊤) Γ(pullback p g,⊤) :=
    structureGlobalSectionsAlgebra (pullback.snd p g)
  obtain ⟨A,hA⟩ := structureSheaf_flat_H0_algebraEquiv p g hf
  obtain ⟨E,hE⟩ := affineTensorGlobalSections_normalization (D := D) p
  refine ⟨E.trans A.toRingEquiv,?_⟩
  intro d b
  change A (E (d ⊗ₜ[R] b)) = _
  rw [hE,hA]

end VasiuICM
#print axioms VasiuICM.structureSheaf_literal_flat_H0_ringEquiv
