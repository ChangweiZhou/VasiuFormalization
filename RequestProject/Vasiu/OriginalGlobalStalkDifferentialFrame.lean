import RequestProject.Vasiu.OriginalAffineStalkDifferential
import RequestProject.Vasiu.ModuleLocalHomFrame
import Mathlib.RingTheory.Etale.Kaehler

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A supplied original global frame stays a frame under the actual affine germ
localization. The vector is the literal originalGlobalStalkDifferential. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM

private theorem localizedDifferentialFrame
    (K B S : Type*) [CommRing K] [CommRing B] [CommRing S]
    [Algebra K B] [Algebra K S] [Algebra B S] [IsScalarTower K B S]
    [Algebra.FormallyEtale B S] (e : B ≃ₗ[B] Ω[B⁄K]) :
    ∃ E : S ≃ₗ[S] Ω[S⁄K], E 1 = KaehlerDifferential.map K K B S (e 1) := by
  let E := ((AlgebraTensorModule.rid B S S).symm.trans
    (AlgebraTensorModule.congr (LinearEquiv.refl S S) e)).trans
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B S)
  refine ⟨E, ?_⟩
  simp only [E, LinearEquiv.trans_apply, AlgebraTensorModule.rid_symm_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]

 theorem originalGlobalStalkDifferential_frame
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    ∃ E : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] Ω[(X.presheaf.stalk x)⁄K],
      E 1 = originalGlobalStalkDifferential f ω U hU x hx := by
  letI := f.sectionsAlgebra U
  letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  letI := originalSection_stalk_tower f U hU x hx
  letI := hU.isLocalization_stalk ⟨x,hx⟩
  letI : Algebra.FormallyEtale Γ(X,U) (X.presheaf.stalk x) :=
    Algebra.FormallyEtale.of_isLocalization
      (Rₘ := X.presheaf.stalk x) (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  let e₀ : Γ(X,U) ≃ₗ[Γ(X,U)] Γ(f.kaehler,U) :=
    Scheme.Modules.frameSectionsEquiv ω hω
      (Over.mk (homOfLE (show U ≤ ⊤ from le_top)))
  let e₁ : Γ(f.kaehler,U) ≃ₗ[Γ(X,U)] Ω[Γ(X,U)⁄K] :=
    (affineKaehlerSectionsEquiv f U hU).symm
  let e : Γ(X,U) ≃ₗ[Γ(X,U)] Ω[Γ(X,U)⁄K] := e₀.trans e₁
  obtain ⟨E,hE⟩ := localizedDifferentialFrame K Γ(X,U) (X.presheaf.stalk x) e
  refine ⟨E,hE.trans ?_⟩
  have he₀ : e₀ 1 =
      f.kaehler.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω := by
    exact (Scheme.Modules.frameSectionsEquiv_apply ω hω
      (Over.mk (homOfLE (show U ≤ ⊤ from le_top))) (1 : Γ(X,U))).trans
        (one_smul Γ(X,U)
          (f.kaehler.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω))
  have he : e 1 = (affineKaehlerSectionsEquiv f U hU).symm
      (f.kaehler.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω) := by
    exact congrArg e₁ he₀
  rw [he]
  rfl

end VasiuICM
#print axioms VasiuICM.originalGlobalStalkDifferential_frame
