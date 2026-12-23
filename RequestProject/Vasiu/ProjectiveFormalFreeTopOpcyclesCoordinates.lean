import RequestProject.Vasiu.ProjectiveFormalFreeTopNaturalTransformation
import RequestProject.Vasiu.OrderedLaurentCompletedNativeTop

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Native opcycles coordinates and projection readback for the original
and completed positive top terms. This aligns the native sc homology API
with the checked explicit sc' range-quotient models. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {B : Type u} [CommRing B]

def cochainPositiveOpcyclesRangeIso (K : CochainComplex (ModuleCat.{u} B) ℕ) (q : ℕ) :
    K.opcycles (q+1) ≅ ModuleCat.of B (K.X (q+1) ⧸ LinearMap.range (K.d q (q+1)).hom) :=
  K.opcyclesIsoSc' q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
    (CochainComplex.next ℕ (q+1)) ≪≫ (K.sc' q (q+1) (q+2)).moduleCatOpcyclesIso

@[simp] theorem cochainPositiveOpcyclesRangeIso_projection
    (K : CochainComplex (ModuleCat.{u} B) ℕ) (q : ℕ) :
    K.pOpcycles (q+1) ≫ (cochainPositiveOpcyclesRangeIso K q).hom =
      ModuleCat.ofHom (LinearMap.range (K.d q (q+1)).hom).mkQ := by
  simp only [cochainPositiveOpcyclesRangeIso,Iso.trans_hom,
    ← Category.assoc,HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom,
    ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom]
  rfl

variable (R : Type u) [CommRing R] (I : Ideal R) (q : ℕ) (n : ℤ)

private theorem originalTop_d_eq :
    ((orderedLaurentWeightCochainComplex R (q+2) n).d q (q+1)).hom =
      orderedLaurentWeightDifferential R (q+2) (q+1) n :=
  congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R (q+2) n q)

private theorem completedTop_d_eq :
    ((coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)).d q (q+1)).hom =
      AdicCompletion.map I (orderedLaurentWeightDifferential R (q+2) (q+1) n) := by
  change ((coefficientCompletionFunctor R I).map
    ((orderedLaurentWeightCochainComplex R (q+2) n).d q (q+1))).hom = _
  rw [orderedLaurentWeightCochainComplex_d]
  rfl

def orderedLaurentOriginalTopOpcyclesIso :
    (orderedLaurentWeightCochainComplex R (q+2) n).opcycles (q+1) ≅
      ModuleCat.of R (OrderedLaurentTopQuotient R (q+1) n) :=
  cochainPositiveOpcyclesRangeIso (orderedLaurentWeightCochainComplex R (q+2) n) q ≪≫
    (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (originalTop_d_eq R q n))).toModuleIso

def orderedLaurentCompletedTopOpcyclesIso :
    (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)).opcycles (q+1) ≅
      ModuleCat.of (AdicCompletion I R)
        (AdicCompletion I (OrderedLaurentWeightTerm R (q+2) (q+2) n) ⧸
          LinearMap.range (AdicCompletion.map I (orderedLaurentWeightDifferential R (q+2) (q+1) n))) :=
  cochainPositiveOpcyclesRangeIso
    (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)) q ≪≫
    (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (completedTop_d_eq R I q n))).toModuleIso

theorem orderedLaurentOriginalTopOpcyclesIso_projection :
    (orderedLaurentWeightCochainComplex R (q+2) n).pOpcycles (q+1) ≫
      (orderedLaurentOriginalTopOpcyclesIso R q n).hom =
        ModuleCat.ofHom (orderedLaurentTopBoundary R (q+1) n).mkQ := by
  unfold orderedLaurentOriginalTopOpcyclesIso
  rw [Iso.trans_hom,← Category.assoc,cochainPositiveOpcyclesRangeIso_projection]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

theorem orderedLaurentCompletedTopOpcyclesIso_projection :
    (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)).pOpcycles (q+1) ≫
      (orderedLaurentCompletedTopOpcyclesIso R I q n).hom =
        ModuleCat.ofHom (LinearMap.range
          (AdicCompletion.map I (orderedLaurentWeightDifferential R (q+2) (q+1) n))).mkQ := by
  unfold orderedLaurentCompletedTopOpcyclesIso
  rw [Iso.trans_hom,← Category.assoc,cochainPositiveOpcyclesRangeIso_projection]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

theorem orderedLaurentOriginalTopEquiv_factor :
    (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).toModuleIso.hom =
      (orderedLaurentWeightCochainComplex R (q+2) n).homologyι (q+1) ≫
        (orderedLaurentOriginalTopOpcyclesIso R q n).hom := by
  let K := orderedLaurentWeightCochainComplex R (q+2) n
  let S := K.sc' q (q+1) (q+2)
  let e := K.homologyIsoSc' q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
    (CochainComplex.next ℕ (q+1))
  let t := (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (originalTop_d_eq R q n))).toModuleIso
  change (e.hom ≫ S.homologyι ≫ S.moduleCatOpcyclesIso.hom) ≫ t.hom =
    K.homologyι (q+1) ≫ ((cochainPositiveOpcyclesRangeIso K q).hom ≫ t.hom)
  simp only [Category.assoc]
  rw [← Category.assoc e.hom,HomologicalComplex.homologyIsoSc'_hom_ι]
  simp only [Category.assoc,cochainPositiveOpcyclesRangeIso,Iso.trans_hom]
  rfl

theorem orderedLaurentCompletedTopEquiv_factor :
    (orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I).toModuleIso.hom =
      (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)).homologyι (q+1) ≫
        (orderedLaurentCompletedTopOpcyclesIso R I q n).hom := by
  let K := coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)
  let S := K.sc' q (q+1) (q+2)
  let e := K.homologyIsoSc' q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
    (CochainComplex.next ℕ (q+1))
  let t := (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (completedTop_d_eq R I q n))).toModuleIso
  change (e.hom ≫ S.homologyι ≫ S.moduleCatOpcyclesIso.hom) ≫ t.hom =
    K.homologyι (q+1) ≫ ((cochainPositiveOpcyclesRangeIso K q).hom ≫ t.hom)
  simp only [Category.assoc]
  rw [← Category.assoc e.hom,HomologicalComplex.homologyIsoSc'_hom_ι]
  simp only [Category.assoc,cochainPositiveOpcyclesRangeIso,Iso.trans_hom]
  rfl

end VasiuICM
#print axioms VasiuICM.orderedLaurentOriginalTopEquiv_factor
#print axioms VasiuICM.orderedLaurentCompletedTopEquiv_factor
