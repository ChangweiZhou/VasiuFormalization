import RequestProject.Vasiu.ActualLocalizedDiagonalCartier
import RequestProject.Vasiu.LocalizedDiagonalConormalLinear
import RequestProject.Vasiu.LocalizedKaehlerCoordinate
import RequestProject.Vasiu.PrincipalConormalCoefficient
import RequestProject.Vasiu.RegularDiagonalQuotientAnnihilator
import RequestProject.Vasiu.LocalizedNoetherImage

/-! Actual smooth-curve diagonal, actual localized conormal, and the retained
differential coordinate produce the local Noether ideal. Neither a Cartier
equation nor a conormal comparison nor the ideal conclusion is an input. -/
noncomputable section
universe u
open scoped TensorProduct
open AlgebraicGeometry
namespace VasiuICM
variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B]

theorem exists_actual_local_noether_coefficient
    [SmoothOfRelativeDimension 1 (ActualTensorDiagonal.baseMorphism K B)]
    (q : PrimeSpectrum B) (e : Ω[B⁄K] ≃ₗ[B] B) (b : B) :
    let C := B ⊗[K] B
    let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
    let p := q.asIdeal.comap μ
    let L := Localization.AtPrime p
    let T := Localization.AtPrime q.asIdeal
    let μL := Localization.localRingHom p q.asIdeal μ rfl
    let rL := algebraMap C L (1 ⊗ₜ[K] b - b ⊗ₜ[K] 1)
    ∃ t ∈ nonZeroDivisors L,
      (RingHom.ker μ).map (algebraMap C L) = Ideal.span {t} ∧
      ∃ a : L, rL = t*a ∧
      ∃ ht : μL t = 0,
        noetherDiagonalImage (regularDiagonalQuotientMap μL t a ht) =
          Ideal.span {algebraMap B T (e (KaehlerDifferential.D K B b))} := by
  let C := B ⊗[K] B
  let μ := (Algebra.TensorProduct.lmul' K : C →ₐ[K] B).toRingHom
  let p := q.asIdeal.comap μ
  let L := Localization.AtPrime p
  letI : SMul C L := (inferInstance : Algebra C L).toSMul
  letI : Module C L := @Algebra.toModule C L _ _ inferInstance
  let T := Localization.AtPrime q.asIdeal
  let μL := Localization.localRingHom p q.asIdeal μ rfl
  let rL := algebraMap C L (1 ⊗ₜ[K] b - b ⊗ₜ[K] 1)
  let I := (RingHom.ker μ).map (algebraMap C L)
  letI : Module C Ω[T⁄K] := Module.compHom _ μ
  letI : Module L Ω[T⁄K] := Module.compHom _ μL
  have hex : ∃ t ∈ nonZeroDivisors L, I = Ideal.span {t} :=
    ActualTensorDiagonal.exists_regular_localized_diagonal_equation K B q
  obtain ⟨t,htreg,hI⟩ := hex
  have htI : t ∈ I := by
    rw [show I = Ideal.span {t} from hI]
    exact Ideal.mem_span_singleton_self t
  have hrI : rL ∈ I :=
    Ideal.mem_map_of_mem (algebraMap C L)
      (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal K b)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp
    (show rL ∈ Ideal.span {t} from hI ▸ hrI)
  have hra : rL = t*a := ha.symm.trans (mul_comm a t)
  let F : I →ₗ[L] Ω[T⁄K] := localizedDiagonalConormalLinear K B q.asIdeal
  have hF : Function.Surjective F :=
    localizedDiagonalConormalLinear_surjective K B q.asIdeal
  let eT := localizedKaehlerCoordinate K B q.asIdeal e
  have hDr : F ⟨rL,hrI⟩ =
      KaehlerDifferential.D K T (algebraMap B T b) := by
    exact localizedDiagonalConormal_difference K B q.asIdeal b
  have hcoeff : eT (F ⟨rL,hrI⟩) =
      algebraMap B T (e (KaehlerDifferential.D K B b)) :=
    (congrArg eT hDr).trans (localizedKaehlerCoordinate_D K B q.asIdeal e b)
  have hspan := principalConormal_coefficient_ideal μL (fun _ _ => rfl)
    I t htI hI F hF eT a rL hrI hra
  rw [hcoeff] at hspan
  have hμsurj : Function.Surjective μ := by
    intro x
    exact ⟨x ⊗ₜ[K] 1, by simp [μ]⟩
  have hker : RingHom.ker μL = I :=
    localRingHom_ker_of_surjective μ hμsurj q.asIdeal
  have ht : μL t = 0 := by
    change t ∈ RingHom.ker μL
    rw [hker]
    exact htI
  have hquotker :
      RingHom.ker (regularDiagonalQuotientMap μL t a ht) =
        Ideal.span {Ideal.Quotient.mk (Ideal.span {t*a}) t} := by
    change RingHom.ker (Ideal.Quotient.lift (Ideal.span {t*a}) μL _) = _
    rw [Ideal.ker_quotient_lift,hker,hI,Ideal.map_span,Set.image_singleton]
  dsimp only
  refine ⟨t,htreg,hI,a,hra,ht,?_⟩
  change (RingHom.ker (regularDiagonalQuotientMap μL t a ht)).annihilator.map
    (regularDiagonalQuotientMap μL t a ht) = _
  rw [hquotker,regularDiagonal_quotient_annihilator_image μL t a htreg ht]
  exact hspan

end VasiuICM
#print axioms VasiuICM.exists_actual_local_noether_coefficient

