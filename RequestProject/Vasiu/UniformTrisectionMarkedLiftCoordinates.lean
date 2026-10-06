import RequestProject.Vasiu.UniformTrisectionMarkedLiftTower

/-! # Exact coefficients and markings in the recursive lift schemes

These are the original coefficient and coordinate maps, specialized at every
stage of the existing recursion. Together with the scheme projection laws they
retain the actual next-level markings through the canonical comparisons.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic.Tripling
variable (L : TowerLevel)

theorem iterateBaseMap_a1 : ∀ n, L.iterateBaseMap n L.a1 = (L.iterate n).a1
  | 0 => rfl
  | n + 1 => by
    change algebraMap (L.iterate n).S (L.iterate n).T2 (L.iterateBaseMap n L.a1) =
      algebraMap (L.iterate n).S (L.iterate n).T2 (L.iterate n).a1
    rw [iterateBaseMap_a1]

theorem iterateBaseMap_a3 : ∀ n, L.iterateBaseMap n L.a3 = (L.iterate n).a3
  | 0 => rfl
  | n + 1 => by
    change algebraMap (L.iterate n).S (L.iterate n).T2 (L.iterateBaseMap n L.a3) =
      algebraMap (L.iterate n).S (L.iterate n).T2 (L.iterate n).a3
    rw [iterateBaseMap_a3]

theorem iterateBaseMap_lambda : ∀ n, L.iterateBaseMap n L.lam = (L.iterate n).lam
  | 0 => rfl
  | n + 1 => by
    change algebraMap (L.iterate n).S (L.iterate n).T2 (L.iterateBaseMap n L.lam) =
      algebraMap (L.iterate n).S (L.iterate n).T2 (L.iterate n).lam
    rw [iterateBaseMap_lambda]

@[reassoc] theorem markedLiftCurveToStage_over (n : ℕ) :
    L.markedLiftCurveToStage n ≫ L.markedLiftToBase n =
      (L.iterate n).projectiveCurveToBase ≫
        Spec.map (CommRingCat.ofHom (L.iterateBaseMap n)) := by
  rw [markedLiftCurveToStage, Category.assoc, iterateMarkedLiftSchemeIso_over]

@[reassoc] theorem markedLift_tau_over (n : ℕ) :
    (L.iterate n).tau ≫ L.markedLiftCurveToStage n = L.markedLiftCurveToStage n := by
  rw [markedLiftCurveToStage, ← Category.assoc, tau_over]

/-- The actual first extension and its original coefficient map give the next P.x. -/
theorem iterate_next_markedPx (n : ℕ) :
    (L.iterate (n + 1)).markedPx =
      algebraMap (L.iterate n).T (L.iterate n).T2 (L.iterate n).liftPx :=
  (L.iterate n).next_markedPx

theorem iterate_next_markedPy (n : ℕ) :
    (L.iterate (n + 1)).markedPy =
      algebraMap (L.iterate n).T (L.iterate n).T2 (L.iterate n).liftPy :=
  (L.iterate n).next_markedPy

/-- The actual Q-fibre map retains the next Q.x, not just the coefficient ring. -/
theorem iterate_next_markedQx (n : ℕ) :
    (L.iterate (n + 1)).markedQx = (L.iterate n).qFibreToT2
      (fibreRoot (L.iterate n).a1 (L.iterate n).a3 (L.iterate n).markedQx) :=
  (L.iterate n).qFibreToT2_root_next.symm

theorem iterate_next_markedQy (n : ℕ) :
    (L.iterate (n + 1)).markedQy =
      (L.iterate n).qFibreToT2 (L.iterate n).qLevel.fibreYCoordinate :=
  (L.iterate n).qFibreToT2_y_next.symm

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateBaseMap_a1
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateBaseMap_a3
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateBaseMap_lambda
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftCurveToStage_over
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLift_tau_over
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterate_next_markedPx
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterate_next_markedPy
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterate_next_markedQx
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterate_next_markedQy
