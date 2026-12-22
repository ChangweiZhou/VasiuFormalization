import RequestProject.Vasiu.AbelianCurveGlobalDifferentialSections
import RequestProject.Vasiu.IdentityChartKaehlerPresentation
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

/-! # The original global differential frames the original identity stalk

Fix any of the original affine identity charts used in the augmentation or
Taylor construction. The coefficient ring remains the sections of that very
base chart. Its action on the original geometric stalk is literally the
original structural map followed by the original germ map.

The global differential is produced by the established group-law/identity
comparison. Restricting that literal section, applying the established affine
Kaehler comparison, and localizing its singleton basis gives a rank-one frame
of the original stalk's relative differentials. The displayed value at one
retains the literal original section throughout these operations.

No frame of the stalk, characteristic-zero hypothesis, or completeness
hypothesis is assumed.
-/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- On any supplied original identity chart, an actual produced global
    differential localizes to a basis of the original identity stalk.

    In particular, the supplied chart can be exactly the one already used by
    `exists_identity_stalk_split_augmentation` or
    `exists_identity_stalk_taylor_embedding`; no new coefficient ring is chosen.
-/
theorem exists_identity_stalk_differential_frame_on_chart
    (s : Spec (CommRingCat.of K))
    (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hx : A.one s ∈ U.1) :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of K))) V.1
    letI := A.hom.sectionsAlgebra U.1
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s, hx⟩
    letI : Algebra Γ(Spec (CommRingCat.of K), V.1)
        (A.carrier.presheaf.stalk (A.one s)) :=
      ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
        (IdentityChart.structureMap A.hom U V hUV)).toAlgebra
    letI : IsScalarTower Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
        (A.carrier.presheaf.stalk (A.one s)) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ ω : Γ(A.hom.kaehler, ⊤),
      Scheme.Modules.IsFrameOn ω ⊤ ∧
      ∃ Φ : (A.carrier.presheaf.stalk (A.one s)) ≃ₗ[
          A.carrier.presheaf.stalk (A.one s)]
          Ω[(A.carrier.presheaf.stalk (A.one s))⁄Γ(Spec (CommRingCat.of K), V.1)],
        Φ 1 =
          KaehlerDifferential.map Γ(Spec (CommRingCat.of K), V.1)
            Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
            (A.carrier.presheaf.stalk (A.one s))
            ((IdentityChart.differentialSectionsEquiv A.hom U V hUV).symm
              (A.hom.kaehler.presheaf.map
                (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω)) := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of K))) V.1
  letI := A.hom.sectionsAlgebra U.1
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s, hx⟩
  letI : Algebra Γ(Spec (CommRingCat.of K), V.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
      (IdentityChart.structureMap A.hom U V hUV)).toAlgebra
  letI : IsScalarTower Γ(Spec (CommRingCat.of K), V.1) Γ(A.carrier, U.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B : Type u := Γ(Spec (CommRingCat.of K), V.1)
  let C : Type u := Γ(A.carrier, U.1)
  let R : Type u := A.carrier.presheaf.stalk (A.one s)
  obtain ⟨ω, hω⟩ := A.exists_global_differential_frame
  let ωU : Γ(A.hom.kaehler, U.1) :=
    A.hom.kaehler.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω
  let f : C →ₗ[C] Γ(A.hom.kaehler, U.1) :=
    { toFun := fun c => c • ωU
      map_add' := fun a b => add_smul a b ωU
      map_smul' := fun a b => by
        change (a * b) • ωU = a • (b • ωU)
        exact mul_smul a b ωU }
  have hf : Function.Bijective f :=
    hω.bijective (show U.1 ≤ ⊤ from le_top) (show U.1 ≤ ⊤ from le_top)
  let Q : Ω[C⁄B] ≃ₗ[C] Γ(A.hom.kaehler, U.1) :=
    IdentityChart.differentialSectionsEquiv A.hom U V hUV
  let e : C ≃ₗ[C] Ω[C⁄B] := (LinearEquiv.ofBijective f hf).trans Q.symm
  have he : e 1 = Q.symm ωU := by
    change Q.symm ((1 : C) • ωU) = Q.symm ωU
    rw [one_smul]
  let b : Module.Basis (Fin 1) C Ω[C⁄B] :=
    (Module.Basis.singleton (Fin 1) C).map e
  let p : Ideal C := (U.2.primeIdealOf ⟨A.one s, hx⟩).asIdeal
  letI : p.IsPrime := (U.2.primeIdealOf ⟨A.one s, hx⟩).isPrime
  letI : IsLocalization.AtPrime R p := U.2.isLocalization_stalk ⟨A.one s, hx⟩
  let L : Ω[C⁄B] →ₗ[C] Ω[R⁄B] := KaehlerDifferential.map B B C R
  letI : IsLocalizedModule p.primeCompl L :=
    KaehlerDifferential.isLocalizedModule_map B C R p.primeCompl
  let bR : Module.Basis (Fin 1) R Ω[R⁄B] :=
    b.ofIsLocalizedModule R p.primeCompl L
  let Φ : R ≃ₗ[R] Ω[R⁄B] :=
    (Module.Basis.singleton (Fin 1) R).equiv bR (Equiv.refl (Fin 1))
  refine ⟨ω, hω, Φ, ?_⟩
  change Φ 1 = L (Q.symm ωU)
  calc
    Φ 1 = bR 0 := by
      simpa only [Module.Basis.singleton_apply, Equiv.refl_apply] using!
        (Module.Basis.equiv_apply (Module.Basis.singleton (Fin 1) R)
          (0 : Fin 1) bR (Equiv.refl (Fin 1)))
    _ = L (b 0) := b.ofIsLocalizedModule_apply R p.primeCompl L 0
    _ = L (Q.symm ωU) := by
      change L (((Module.Basis.singleton (Fin 1) C).map e) 0) = _
      rw [Module.Basis.map_apply, Module.Basis.singleton_apply, he]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_stalk_differential_frame_on_chart
