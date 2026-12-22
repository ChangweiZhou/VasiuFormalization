import RequestProject.Vasiu.UniformTrisectionProductSchemeIso

/-! # Recursive schemes of simultaneous marked tripling lifts

The successor is the actual product of the whole P/Q fibres over the previous
scheme. The comparison with the existing ring recursion is constructed at each
step from the checked two-marking comparison and transport along an isomorphism
of bases. No group structure or intrinsic multiplication interpretation is used.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open AlgebraicGeometry CategoryTheory Limits

private def reindexFibre {B X E : Scheme} (t : E ⟶ E) (p : B ⟶ E) (e : B ≅ X) :
    pullback t p ≅ pullback t (e.inv ≫ p) :=
  asIso (pullback.map t p t (e.inv ≫ p) (𝟙 E) e.hom (𝟙 E)
    (by simp) (by simp))

private theorem reindexFibre_fst {B X E : Scheme} (t : E ⟶ E) (p : B ⟶ E)
    (e : B ≅ X) :
    (reindexFibre t p e).hom ≫ pullback.fst _ _ = pullback.fst t p := by
  simp [reindexFibre]

private theorem reindexFibre_snd {B X E : Scheme} (t : E ⟶ E) (p : B ⟶ E)
    (e : B ≅ X) :
    (reindexFibre t p e).hom ≫ pullback.snd _ _ = pullback.snd t p ≫ e.hom := by
  simp [reindexFibre]

private def reindexProduct {B X E : Scheme} (t : E ⟶ E) (p q : B ⟶ E)
    (e : B ≅ X) :
    pullback (pullback.snd t p) (pullback.snd t q) ≅
      pullback (pullback.snd t (e.inv ≫ p)) (pullback.snd t (e.inv ≫ q)) :=
  asIso (pullback.map _ _ _ _ (reindexFibre t p e).hom
    (reindexFibre t q e).hom e.hom
    (reindexFibre_snd t p e).symm (reindexFibre_snd t q e).symm)

private theorem reindexProduct_fst {B X E : Scheme} (t : E ⟶ E) (p q : B ⟶ E)
    (e : B ≅ X) :
    (reindexProduct t p q e).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (reindexFibre t p e).hom := by
  simp [reindexProduct]

private theorem reindexProduct_snd {B X E : Scheme} (t : E ⟶ E) (p q : B ⟶ E)
    (e : B ≅ X) :
    (reindexProduct t p q e).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (reindexFibre t q e).hom := by
  simp [reindexProduct]

private def successorComparison (L : TowerLevel) {X : Scheme}
    (e : Spec (CommRingCat.of L.S) ≅ X) :
    Spec (CommRingCat.of L.next.S) ≅
      pullback (pullback.snd L.tau (e.inv ≫ L.markedPSection))
        (pullback.snd L.tau (e.inv ≫ L.markedQSection)) :=
  L.twoMarkingFibreSchemeIso ≪≫ reindexProduct L.tau L.markedPSection L.markedQSection e

private theorem successorComparison_transition (L : TowerLevel) {X : Scheme}
    (e : Spec (CommRingCat.of L.S) ≅ X) :
    (successorComparison L e).hom ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap L.S L.T2)) ≫ e.hom := by
  simp only [successorComparison, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (reindexProduct _ _ _ _).hom,
    reindexProduct_fst, Category.assoc, reindexFibre_snd]
  simpa only [Category.assoc] using!
    congrArg (fun f => f ≫ e.hom) L.twoMarkingFibreSchemeIso_over

/-- The recursive construction carries its proved comparison, not a supplied one. -/
private def markedLiftData (L : TowerLevel) :
    (n : ℕ) → Σ X : Scheme, Spec (CommRingCat.of (L.iterate n).S) ≅ X
  | 0 => ⟨Spec (CommRingCat.of L.S), Iso.refl _⟩
  | n + 1 => ⟨_, successorComparison (L.iterate n) (markedLiftData L n).2⟩

/-- Stage zero is the original base; every successor is the actual P/Q fibre product. -/
def markedLiftStage (L : TowerLevel) (n : ℕ) : Scheme := (markedLiftData L n).1

/-- Canonical comparison of the existing iterated ring with the recursively constructed scheme. -/
def iterateMarkedLiftSchemeIso (L : TowerLevel) (n : ℕ) :
    Spec (CommRingCat.of (L.iterate n).S) ≅ L.markedLiftStage n := (markedLiftData L n).2

/-- The actual curve, now with structure map to the isomorphic recursive base. -/
def markedLiftCurveToStage (L : TowerLevel) (n : ℕ) :
    (L.iterate n).projectiveCurve ⟶ L.markedLiftStage n :=
  (L.iterate n).projectiveCurveToBase ≫ (L.iterateMarkedLiftSchemeIso n).hom

def markedLiftPSection (L : TowerLevel) (n : ℕ) :
    L.markedLiftStage n ⟶ (L.iterate n).projectiveCurve :=
  (L.iterateMarkedLiftSchemeIso n).inv ≫ (L.iterate n).markedPSection

def markedLiftQSection (L : TowerLevel) (n : ℕ) :
    L.markedLiftStage n ⟶ (L.iterate n).projectiveCurve :=
  (L.iterateMarkedLiftSchemeIso n).inv ≫ (L.iterate n).markedQSection

/-- The successor is literally the product of the two whole scheme fibres. -/
theorem markedLiftStage_succ (L : TowerLevel) (n : ℕ) :
    L.markedLiftStage (n + 1) =
      pullback (pullback.snd (L.iterate n).tau (L.markedLiftPSection n))
        (pullback.snd (L.iterate n).tau (L.markedLiftQSection n)) := rfl

/-- Forget the two lifts by the actual product/fibre projections. -/
def markedLiftTransition (L : TowerLevel) (n : ℕ) :
    L.markedLiftStage (n + 1) ⟶ L.markedLiftStage n :=
  pullback.fst (pullback.snd (L.iterate n).tau (L.markedLiftPSection n))
    (pullback.snd (L.iterate n).tau (L.markedLiftQSection n)) ≫
      pullback.snd (L.iterate n).tau (L.markedLiftPSection n)

/-- The first universal lift is the actual first point of the fibre product. -/
def markedLiftPointP (L : TowerLevel) (n : ℕ) :
    L.markedLiftStage (n + 1) ⟶ (L.iterate n).projectiveCurve :=
  pullback.fst (pullback.snd (L.iterate n).tau (L.markedLiftPSection n))
    (pullback.snd (L.iterate n).tau (L.markedLiftQSection n)) ≫
      pullback.fst (L.iterate n).tau (L.markedLiftPSection n)

def markedLiftPointQ (L : TowerLevel) (n : ℕ) :
    L.markedLiftStage (n + 1) ⟶ (L.iterate n).projectiveCurve :=
  pullback.snd (pullback.snd (L.iterate n).tau (L.markedLiftPSection n))
    (pullback.snd (L.iterate n).tau (L.markedLiftQSection n)) ≫
      pullback.fst (L.iterate n).tau (L.markedLiftQSection n)

@[reassoc] theorem markedLiftPointP_tau (L : TowerLevel) (n : ℕ) :
    L.markedLiftPointP n ≫ (L.iterate n).tau =
      L.markedLiftTransition n ≫ L.markedLiftPSection n := by
  unfold markedLiftPointP markedLiftTransition
  rw [Category.assoc,
    pullback.condition (f := (L.iterate n).tau) (g := L.markedLiftPSection n)]
  simp only [Category.assoc]

@[reassoc] theorem markedLiftPointQ_tau (L : TowerLevel) (n : ℕ) :
    L.markedLiftPointQ n ≫ (L.iterate n).tau =
      L.markedLiftTransition n ≫ L.markedLiftQSection n := by
  simp only [markedLiftPointQ, markedLiftTransition, Category.assoc, pullback.condition]

@[reassoc] theorem iterateMarkedLiftSchemeIso_liftP (L : TowerLevel) (n : ℕ) :
    (L.iterateMarkedLiftSchemeIso (n + 1)).hom ≫ L.markedLiftPointP n =
      (L.iterate n).productPProjection ≫ pullback.fst _ _ := by
  change (successorComparison _ _).hom ≫ _ ≫ _ = _
  simp only [markedLiftPSection, markedLiftQSection, iterateMarkedLiftSchemeIso]
  simp only [successorComparison, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (reindexProduct _ _ _ _).hom,
    reindexProduct_fst, Category.assoc, reindexFibre_fst,
    ← Category.assoc, twoMarkingFibreSchemeIso_fst]

@[reassoc] theorem iterateMarkedLiftSchemeIso_liftQ (L : TowerLevel) (n : ℕ) :
    (L.iterateMarkedLiftSchemeIso (n + 1)).hom ≫ L.markedLiftPointQ n =
      (L.iterate n).productQProjection ≫ pullback.fst _ _ := by
  change (successorComparison _ _).hom ≫ _ ≫ _ = _
  simp only [markedLiftPSection, markedLiftQSection, iterateMarkedLiftSchemeIso]
  simp only [successorComparison, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (reindexProduct _ _ _ _).hom,
    reindexProduct_snd, Category.assoc, reindexFibre_fst,
    ← Category.assoc, twoMarkingFibreSchemeIso_snd]

/-- The ring map from the original base is the recursive composite of the existing maps. -/
def iterateBaseMap (L : TowerLevel) : (n : ℕ) → L.S →+* (L.iterate n).S
  | 0 => RingHom.id _
  | n + 1 => (algebraMap (L.iterate n).S (L.iterate n).T2).comp (iterateBaseMap L n)

def markedLiftToBase (L : TowerLevel) : (n : ℕ) → L.markedLiftStage n ⟶ Spec (CommRingCat.of L.S)
  | 0 => 𝟙 _
  | n + 1 => L.markedLiftTransition n ≫ markedLiftToBase L n

@[reassoc] theorem iterateMarkedLiftSchemeIso_transition (L : TowerLevel) (n : ℕ) :
    (L.iterateMarkedLiftSchemeIso (n + 1)).hom ≫ L.markedLiftTransition n =
      Spec.map (CommRingCat.ofHom (algebraMap (L.iterate n).S (L.iterate n).T2)) ≫
        (L.iterateMarkedLiftSchemeIso n).hom :=
  successorComparison_transition (L.iterate n) (L.iterateMarkedLiftSchemeIso n)

@[reassoc] theorem iterateMarkedLiftSchemeIso_over (L : TowerLevel) (n : ℕ) :
    (L.iterateMarkedLiftSchemeIso n).hom ≫ L.markedLiftToBase n =
      Spec.map (CommRingCat.ofHom (L.iterateBaseMap n)) := by
  induction n with
  | zero => simp [iterateMarkedLiftSchemeIso, markedLiftData, markedLiftToBase, iterateBaseMap]
  | succ n ih =>
    rw [markedLiftToBase, ← Category.assoc, iterateMarkedLiftSchemeIso_transition,
      Category.assoc, ih, ← Spec.map_comp]
    rfl

/-- The existing recursion represents the actual recursive lift scheme over the original base. -/
def iterateMarkedLiftIso (L : TowerLevel) (n : ℕ) :
    Over.mk (Spec.map (CommRingCat.ofHom (L.iterateBaseMap n))) ≅
      Over.mk (L.markedLiftToBase n) :=
  Over.isoMk (L.iterateMarkedLiftSchemeIso n) (L.iterateMarkedLiftSchemeIso_over n)

@[reassoc] theorem markedLiftPSection_over (L : TowerLevel) (n : ℕ) :
    L.markedLiftPSection n ≫ L.markedLiftCurveToStage n = 𝟙 _ := by
  simp only [markedLiftPSection, markedLiftCurveToStage, Category.assoc,
    markedPSection_over_assoc, Category.id_comp, Iso.inv_hom_id]

@[reassoc] theorem markedLiftQSection_over (L : TowerLevel) (n : ℕ) :
    L.markedLiftQSection n ≫ L.markedLiftCurveToStage n = 𝟙 _ := by
  simp only [markedLiftQSection, markedLiftCurveToStage, Category.assoc,
    markedQSection_over_assoc, Category.id_comp, Iso.inv_hom_id]

@[reassoc] theorem iterateMarkedLiftSchemeIso_P (L : TowerLevel) (n : ℕ) :
    (L.iterateMarkedLiftSchemeIso n).hom ≫ L.markedLiftPSection n =
      (L.iterate n).markedPSection := by simp [markedLiftPSection]

@[reassoc] theorem iterateMarkedLiftSchemeIso_Q (L : TowerLevel) (n : ℕ) :
    (L.iterateMarkedLiftSchemeIso n).hom ≫ L.markedLiftQSection n =
      (L.iterate n).markedQSection := by simp [markedLiftQSection]

end VasiuICM.UniformTrisection.TowerLevel

#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftStage
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftSchemeIso
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftSchemeIso_transition
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftSchemeIso_over
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftIso
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftPSection_over
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftQSection_over
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftSchemeIso_P
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftSchemeIso_Q
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftStage_succ
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftPointP_tau
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftPointQ_tau
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftSchemeIso_liftP
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateMarkedLiftSchemeIso_liftQ
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftCurveToStage
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftPSection
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftQSection
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftTransition
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftPointP
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftPointQ
#print axioms VasiuICM.UniformTrisection.TowerLevel.iterateBaseMap
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedLiftToBase
