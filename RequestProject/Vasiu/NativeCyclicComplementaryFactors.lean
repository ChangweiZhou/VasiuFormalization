import RequestProject.Vasiu.NativeCyclicComplementaryForwardFactor
import RequestProject.Vasiu.NativeCyclicComplementaryReverseFactor

/-! Actual chosen factors and both literal multiplication/composite squares. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

def cyclicComplementaryForwardFactor : projectiveScheme W ⟶
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.carrier :=
  (cyclicComplementary_existsUnique_forwardFactor R0 W d N hd hu A B hb).choose

def cyclicComplementaryReverseFactor :
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.carrier ⟶ projectiveScheme W :=
  (cyclicComplementary_existsUnique_reverseFactor R0 W d N hd hu A B hb).choose

@[reassoc] theorem cyclicComplementaryForwardFactor_spec :
    (projectiveCommGroupScheme W).mulByN d ≫
      cyclicComplementaryForwardFactor R0 W d N hd hu A B hb =
      (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left :=
  (cyclicComplementary_existsUnique_forwardFactor R0 W d N hd hu A B hb).choose_spec.1

@[reassoc] theorem cyclicComplementaryReverseFactor_spec :
    (cyclicComplementarySecondHom R0 W d N hd hu A B hb).left ≫
      cyclicComplementaryReverseFactor R0 W d N hd hu A B hb =
      (cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb).left :=
  (cyclicComplementary_existsUnique_reverseFactor R0 W d N hd hu A B hb).choose_spec.1

@[reassoc] theorem cyclicComplementaryComposite_reverse :
    (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left ≫
      cyclicComplementaryReverseFactor R0 W d N hd hu A B hb =
      (projectiveCommGroupScheme W).mulByN d := by
  let f1 := nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb
  let e := (Grp.forget _).mapIso
    (classifierNativeGroupIso R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb))
  let E := (Over.forget _).mapIso e
  let f2 := cyclicComplementarySecondHom R0 W d N hd hu A B hb
  let psi := nativeCyclicHigherMarkedDualHom W d (d*N) hd hu A B hb
  let r := cyclicComplementaryReverseFactor R0 W d N hd hu A B hb
  have hr : f2.left ≫ r = E.inv ≫ psi.left :=
    cyclicComplementaryReverseFactor_spec R0 W d N hd hu A B hb
  change (f1.left ≫ E.hom ≫ f2.left) ≫ r = _
  calc
    _ = f1.left ≫ psi.left := by
      simp only [Category.assoc,hr,Iso.hom_inv_id_assoc]
    _ = (projectiveCommGroupScheme W).mulByN d :=
      congrArg (fun f => f.left) (nativeCyclicHigherMarkedHom_dual W d (d*N) hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComposite_reverse
