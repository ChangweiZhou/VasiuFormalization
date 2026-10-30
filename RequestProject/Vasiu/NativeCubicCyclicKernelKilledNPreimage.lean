import RequestProject.Vasiu.NativeCubicCyclicDualGroupHom
import RequestProject.Vasiu.NativeCubicCyclicSchemeKernel
import RequestProject.Vasiu.CyclicKernelTorsionPreimage

/-! The WHOLE actual cyclic scheme kernel is killed by n. Consequently the
actual preimage of target N-torsion maps to original source nN-torsion, with
literal inclusion/image readbacks and surjective projection onto target
torsion. No map from ALL nN-torsion to N-torsion is asserted. No target
smoothness/étaleness/full basis is assumed or inferred. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open MonoidalCategory CartesianMonoidalCategory
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

@[reassoc] theorem nativeCyclicDual_one :
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one ≫
      nativeCyclicDual W n hu P Q hn hb = (projectiveCommGroupScheme W).one :=
  congrArg
    (fun f : (𝟙_ (Over (Spec (.of R)))) ⟶ (projectiveCommGroupScheme W).overObj => f.left)
    (IsMonHom.one_hom (nativeCyclicDualOverHom W n hu P Q hn hb))

@[reassoc] theorem nativeCyclicSchemeKernel_killedN :
    pullback.fst (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
        (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one ≫
      (projectiveCommGroupScheme W).mulByN n =
    pullback.snd (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
        (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one ≫
      (projectiveCommGroupScheme W).one := by
  rw [← nativeCyclicQuotientProjection_dual W n hu P Q hn hb,
    pullback.condition_assoc,nativeCyclicDual_one]

variable (N : ℕ)

def nativeCyclicTargetTorsionPreimageToUpper :
    pullback (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
        ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsionIncl N) ⟶
      (projectiveCommGroupScheme W).torsionCarrier (n*N) :=
  (projectiveCommGroupScheme W).torsionPreimageToUpper
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) N n
    (nativeCyclicQuotientProjection_mulByN W n hu P Q hn hb N)
    (nativeCyclicSchemeKernel_killedN W n hu P Q hn hb)

@[reassoc] theorem nativeCyclicTargetTorsionPreimageToUpper_incl :
    nativeCyclicTargetTorsionPreimageToUpper W n hu P Q hn hb N ≫
      (projectiveCommGroupScheme W).torsionIncl (n*N) =
    pullback.fst (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsionIncl N) :=
  (projectiveCommGroupScheme W).torsionPreimageToUpper_incl
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) N n
    (nativeCyclicQuotientProjection_mulByN W n hu P Q hn hb N)
    (nativeCyclicSchemeKernel_killedN W n hu P Q hn hb)

@[reassoc] theorem nativeCyclicTargetTorsionPreimageToUpper_image :
    nativeCyclicTargetTorsionPreimageToUpper W n hu P Q hn hb N ≫
      (projectiveCommGroupScheme W).torsionIncl (n*N) ≫
        nativeCyclicGluedQuotientProjection W n hu P Q hn hb =
    pullback.snd (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
        ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsionIncl N) ≫
      (nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsionIncl N := by
  rw [nativeCyclicTargetTorsionPreimageToUpper_incl_assoc]
  exact pullback.condition

theorem nativeCyclicTargetTorsionPreimage_surjective :
    Surjective (pullback.snd (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).torsionIncl N)) := by
  letI := (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.2
  infer_instance

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSchemeKernel_killedN
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicTargetTorsionPreimageToUpper
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicTargetTorsionPreimage_surjective
