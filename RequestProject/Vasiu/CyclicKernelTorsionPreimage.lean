import RequestProject.Crystalline.TorsionScheme
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Actual preimage of target N-torsion factors into source dN-torsion when
the actual kernel is killed by d. This does not define a map from all source
dN-torsion to target N-torsion. The covering map remains the basechanged f. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
  (f : G.carrier ⟶ H.carrier) (N d : ℕ)
  (hN : G.mulByN N ≫ f = f ≫ H.mulByN N)
  (hkill : pullback.fst f H.one ≫ G.mulByN d = pullback.snd f H.one ≫ G.one)

def torsionPreimageToKernel :
    pullback f (H.torsionIncl N) ⟶ pullback f H.one :=
  pullback.lift (pullback.fst f (H.torsionIncl N) ≫ G.mulByN N)
    (pullback.snd f (H.torsionIncl N) ≫ H.torsionStruct N) (by
      rw [Category.assoc, hN, ← Category.assoc, pullback.condition, Category.assoc,
        H.torsionIncl_comp_mulByN, Category.assoc])

@[reassoc] theorem torsionPreimageToKernel_fst :
    G.torsionPreimageToKernel H f N hN ≫ pullback.fst f H.one =
      pullback.fst f (H.torsionIncl N) ≫ G.mulByN N :=
  pullback.lift_fst _ _ _

@[reassoc] theorem torsionPreimageToKernel_snd :
    G.torsionPreimageToKernel H f N hN ≫ pullback.snd f H.one =
      pullback.snd f (H.torsionIncl N) ≫ H.torsionStruct N :=
  pullback.lift_snd _ _ _

include hN hkill in
theorem torsionPreimage_mulByND_eq_one :
    pullback.fst f (H.torsionIncl N) ≫ G.mulByN (d * N) =
      (pullback.snd f (H.torsionIncl N) ≫ H.torsionStruct N) ≫ G.one := by
  rw [Nat.mul_comm d N, G.mulByN_mul]
  have he := congrArg (fun q => G.torsionPreimageToKernel H f N hN ≫ q) hkill
  simpa only [← Category.assoc, torsionPreimageToKernel_fst,
    torsionPreimageToKernel_snd] using he

def torsionPreimageToUpper :
    pullback f (H.torsionIncl N) ⟶ G.torsionCarrier (d * N) :=
  pullback.lift (pullback.fst f (H.torsionIncl N))
    (pullback.snd f (H.torsionIncl N) ≫ H.torsionStruct N)
    (G.torsionPreimage_mulByND_eq_one H f N d hN hkill)

@[reassoc] theorem torsionPreimageToUpper_incl :
    G.torsionPreimageToUpper H f N d hN hkill ≫ G.torsionIncl (d * N) =
      pullback.fst f (H.torsionIncl N) :=
  pullback.lift_fst _ _ _

@[reassoc] theorem torsionPreimageToUpper_over :
    G.torsionPreimageToUpper H f N d hN hkill ≫ G.torsionStruct (d * N) =
      pullback.snd f (H.torsionIncl N) ≫ H.torsionStruct N :=
  pullback.lift_snd _ _ _

@[reassoc] theorem torsionPreimageToUpper_image :
    G.torsionPreimageToUpper H f N d hN hkill ≫ G.torsionIncl (d * N) ≫ f =
      pullback.snd f (H.torsionIncl N) ≫ H.torsionIncl N := by
  rw [torsionPreimageToUpper_incl_assoc]
  exact pullback.condition

theorem torsionPreimage_to_target_surjective [Surjective f] :
    Surjective (pullback.snd f (H.torsionIncl N)) := inferInstance

#print axioms torsionPreimageToUpper
#print axioms torsionPreimageToUpper_image
#print axioms torsionPreimage_to_target_surjective
end VasiuICM.CommGroupSchemeOver
