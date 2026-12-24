import RequestProject.Concrete.TwoIdealAlgebraPatching
import RequestProject.Conditional.AE3RepresentedQuotientTensorDescent
import RequestProject.Conditional.AE3QuotientChartInstances

/-!
# Finite type of the represented two-chart coordinate pullback

For two finite-type algebras over a noetherian ring, their pullback along
surjective maps is again finite type.  The proof uses actual finite chart
generators and finite generators of one restriction kernel; no finite-type
structure on the pullback is supplied.
-/

namespace VasiuICM

universe u v w x

open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace TwoIdealAlgebraPatching

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {A : Type v} [CommRing A] [Algebra R A]
variable {B : Type w} [CommRing B] [Algebra R B]
variable {Q : Type x} [CommRing Q] [Algebra R Q]

/- A kernel element as a compatible pair with zero second coordinate. -/
private def kernelPair (f : A →ₐ[R] Q) (g : B →ₐ[R] Q)
    (a : RingHom.ker f.toRingHom) : Pullback f g :=
  ⟨(a.1, 0), a.2.trans (map_zero g).symm⟩

/- A pullback of finite-type algebras along two surjections is finite type
over a noetherian base. -/
theorem pullback_finiteType_of_surjective
    (f : A →ₐ[R] Q) (g : B →ₐ[R] Q)
    [Algebra.FiniteType R A] [Algebra.FiniteType R B]
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Algebra.FiniteType R (Pullback f g) := by
  classical
  let E := Pullback f g
  let pA := leftProjection f g
  let pB := rightProjection f g
  have hpA : Function.Surjective pA := leftProjection_surjective f g hg
  have hpB : Function.Surjective pB := rightProjection_surjective f g hf
  let liftA : A → E := fun a => Classical.choose (hpA a)
  let liftB : B → E := fun b => Classical.choose (hpB b)
  have liftA_spec (a : A) : pA (liftA a) = a := Classical.choose_spec (hpA a)
  have liftB_spec (b : B) : pB (liftB b) = b := Classical.choose_spec (hpB b)
  obtain ⟨sA, hsA⟩ := (inferInstance : Algebra.FiniteType R A).out
  obtain ⟨sB, hsB⟩ := (inferInstance : Algebra.FiniteType R B).out
  have hAnoeth : IsNoetherianRing A :=
    Algebra.FiniteType.isNoetherianRing R A
  letI : IsNoetherianRing A := hAnoeth
  obtain ⟨sK, hsK⟩ := (RingHom.ker f.toRingHom).fg_of_isNoetherianRing
  have hsKmem (a : A) (ha : a ∈ sK) : a ∈ RingHom.ker f.toRingHom := by
    rw [← hsK]
    exact Ideal.subset_span ha
  let liftK : {a : A // a ∈ sK} → E := fun a =>
    kernelPair f g ⟨a.1, hsKmem a.1 a.2⟩
  let generators : Finset E :=
    (sA.image liftA ∪ sB.image liftB) ∪ sK.attach.image liftK
  let U : Subalgebra R E := Algebra.adjoin R (generators : Set E)
  have hliftA_mem {a : A} (ha : a ∈ sA) : liftA a ∈ U := by
    apply Algebra.subset_adjoin
    change liftA a ∈ generators
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hliftB_mem {b : B} (hb : b ∈ sB) : liftB b ∈ U := by
    apply Algebra.subset_adjoin
    change liftB b ∈ generators
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hliftK_mem (a : A) (ha : a ∈ sK) :
      kernelPair f g ⟨a, hsKmem a ha⟩ ∈ U := by
    apply Algebra.subset_adjoin
    change kernelPair f g ⟨a, hsKmem a ha⟩ ∈ generators
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨a, ha⟩, Finset.mem_attach sK ⟨a, ha⟩, ?_⟩
    rfl
  have hpA_U : U.map pA = ⊤ := by
    apply top_unique
    rw [← hsA]
    apply Algebra.adjoin_le
    intro a ha
    change ∃ x, x ∈ U ∧ pA x = a
    exact ⟨liftA a, hliftA_mem ha, liftA_spec a⟩
  have hpB_U : U.map pB = ⊤ := by
    apply top_unique
    rw [← hsB]
    apply Algebra.adjoin_le
    intro b hb
    change ∃ x, x ∈ U ∧ pB x = b
    exact ⟨liftB b, hliftB_mem hb, liftB_spec b⟩
  have hpA_lift (a : A) : ∃ e : E, e ∈ U ∧ pA e = a := by
    have ha : a ∈ U.map pA := by rw [hpA_U]; trivial
    rwa [Subalgebra.mem_map] at ha
  have hpB_lift (b : B) : ∃ e : E, e ∈ U ∧ pB e = b := by
    have hb : b ∈ U.map pB := by rw [hpB_U]; trivial
    rwa [Subalgebra.mem_map] at hb
  have hkernel (a : A) (ha : a ∈ RingHom.ker f.toRingHom) :
      kernelPair f g ⟨a, ha⟩ ∈ U := by
    rw [← hsK] at ha
    have hind : kernelPair f g
        ⟨a, by rw [← hsK]; exact ha⟩ ∈ U := by
      refine Submodule.span_induction
        (p := fun a haSpan => kernelPair f g
          ⟨a, by rw [← hsK]; exact haSpan⟩ ∈ U) ?_ ?_ ?_ ?_ ha
      · intro k hk
        simpa using! hliftK_mem k hk
      · convert U.zero_mem using 1
        all_goals try with_unfolding_all rfl
      · intro a b ha hb hma hmb
        convert U.add_mem hma hmb using 1
        apply Subtype.ext
        change (a + b, 0) = (a, 0) + (b, 0)
        ext <;> simp
      · intro r a ha hma
        obtain ⟨e, heU, he⟩ := hpA_lift r
        have hmul := U.mul_mem heU hma
        convert hmul using 1
        apply Subtype.ext
        ext
        · exact congrArg (fun z => z * a) he.symm
        · simp [kernelPair]
    simpa using! hind
  refine ⟨⟨generators, ?_⟩⟩
  apply top_unique
  intro e _
  obtain ⟨bLift, hbLiftU, hbLift⟩ := hpB_lift (pB e)
  have hdiffB : pB (e - bLift) = 0 := by rw [map_sub, hbLift, sub_self]
  have hdiffKer : pA (e - bLift) ∈ RingHom.ker f.toRingHom := by
    apply RingHom.mem_ker.mpr
    change f (e.1.1 - bLift.1.1) = 0
    change e.1.2 - bLift.1.2 = 0 at hdiffB
    rw [map_sub, e.2, bLift.2, ← map_sub, hdiffB, map_zero]
  have hpair : e - bLift = kernelPair f g ⟨pA (e - bLift), hdiffKer⟩ := by
    apply Subtype.ext
    ext
    · rfl
    · exact hdiffB
  have hdiffU : e - bLift ∈ U := by
    rw [hpair]
    exact hkernel _ hdiffKer
  have : e = (e - bLift) + bLift := by abel
  rw [this]
  exact U.add_mem hdiffU hbLiftU

end TwoIdealAlgebraPatching

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram
  O π hπ R₀ R M₀ G Chart I h)

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra
  overlapCoordRAlgebra leftCoordScalarTower rightCoordScalarTower
  overlapCoordScalarTower

/- The actual constructed left restriction, regarded over the global base. -/
noncomputable def restrictLeftOverR :
    D.leftGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictLeft O π hπ R₀ R M₀ G Chart I h
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentToOverlapLeft I.ideal D.left D.right).toRingHom
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right)
      (componentQuotient I.ideal D.left r)

/- The actual constructed right restriction over `R`. -/
noncomputable def restrictRightOverR :
    D.rightGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictRight O π hπ R₀ R M₀ G Chart I h
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentToOverlapRight I.ideal D.left D.right).toRingHom
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.fullOverlap)
      (componentQuotient I.ideal D.right r)

/- The represented coordinate equalizer is the pullback of the two actual
restriction maps, as an `R`-algebra. -/
noncomputable def coordinateEqualizerEquivFiniteTypePullback :
    D.coordinateEqualizer ≃ₐ[R]
      TwoIdealAlgebraPatching.Pullback
        (D.restrictLeftOverR O π hπ R₀ R M₀ G Chart I h)
        (D.restrictRightOverR O π hπ R₀ R M₀ G Chart I h) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Finite type of the two actual quotient-chart coordinate algebras over
their native bases implies finite type of the represented global equalizer.
Both restriction surjections are constructed by the represented overlap
comparison. -/
theorem coordinateEqualizer_finiteType
    : Algebra.FiniteType R D.coordinateEqualizer := by
  letI : Algebra.FiniteType R D.leftGroup.Coord :=
    Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType R (componentBase I.ideal D.left))
      (inferInstance : Algebra.FiniteType
        (componentBase I.ideal D.left) D.leftGroup.Coord)
  letI : Algebra.FiniteType R D.rightGroup.Coord :=
    Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType R (componentBase I.ideal D.right))
      (inferInstance : Algebra.FiniteType
        (componentBase I.ideal D.right) D.rightGroup.Coord)
  have hpull : Algebra.FiniteType R
      (TwoIdealAlgebraPatching.Pullback
        (D.restrictLeftOverR O π hπ R₀ R M₀ G Chart I h)
        (D.restrictRightOverR O π hπ R₀ R M₀ G Chart I h)) :=
    TwoIdealAlgebraPatching.pullback_finiteType_of_surjective
      (D.restrictLeftOverR O π hπ R₀ R M₀ G Chart I h)
      (D.restrictRightOverR O π hπ R₀ R M₀ G Chart I h)
      (quotientRestrictLeft_surjective O π hπ R₀ R M₀ G Chart I h
        D.left D.right)
      (quotientRestrictRight_surjective O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.fullOverlap)
  exact hpull.equiv
    (D.coordinateEqualizerEquivFiniteTypePullback
      O π hπ R₀ R M₀ G Chart I h).symm

/- The represented coordinate equalizer is consequently noetherian. -/
theorem coordinateEqualizer_isNoetherianRing :
    IsNoetherianRing D.coordinateEqualizer := by
  letI : Algebra.FiniteType R D.coordinateEqualizer :=
    D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h
  exact Algebra.FiniteType.isNoetherianRing R D.coordinateEqualizer

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram
  O π hπ R₀ R M₀ G Chart I h)

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra
  overlapCoordRAlgebra leftCoordScalarTower rightCoordScalarTower
  overlapCoordScalarTower

/- The constructed left restriction on the reduced-overlap route, regarded over
the global base. -/
noncomputable def restrictLeftOverR :
    D.leftGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictLeft O π hπ R₀ R M₀ G Chart I h
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentToOverlapLeft I.ideal D.left D.right).toRingHom
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right)
      (componentQuotient I.ideal D.left r)

/- The constructed right restriction on the reduced-overlap route, regarded
over the global base. -/
noncomputable def restrictRightOverR :
    D.rightGroup.Coord →ₐ[R] D.overlapGroup.Coord where
  toRingHom := D.restrictRight O π hπ R₀ R M₀ G Chart I h
  commutes' r :=
    ScalarExtensionAlgHom.commutes
      (componentToOverlapRight I.ideal D.left D.right).toRingHom
      (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.reducedOverlap D.thickening)
      (componentQuotient I.ideal D.right r)

/- The reduced-path represented coordinate equalizer is the pullback of its
two actual restriction maps, as an `R`-algebra. -/
noncomputable def coordinateEqualizerEquivFiniteTypePullback :
    D.coordinateEqualizer ≃ₐ[R]
      TwoIdealAlgebraPatching.Pullback
        (D.restrictLeftOverR O π hπ R₀ R M₀ G Chart I h)
        (D.restrictRightOverR O π hπ R₀ R M₀ G Chart I h) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Finite type of the reduced-path represented global equalizer follows from
the two quotient-chart finite-type algebras and the actual reduced-path
restriction surjections. -/
theorem coordinateEqualizer_finiteType :
    Algebra.FiniteType R D.coordinateEqualizer := by
  letI : Algebra.FiniteType R D.leftGroup.Coord :=
    Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType R (componentBase I.ideal D.left))
      (inferInstance : Algebra.FiniteType
        (componentBase I.ideal D.left) D.leftGroup.Coord)
  letI : Algebra.FiniteType R D.rightGroup.Coord :=
    Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType R (componentBase I.ideal D.right))
      (inferInstance : Algebra.FiniteType
        (componentBase I.ideal D.right) D.rightGroup.Coord)
  have hpull : Algebra.FiniteType R
      (TwoIdealAlgebraPatching.Pullback
        (D.restrictLeftOverR O π hπ R₀ R M₀ G Chart I h)
        (D.restrictRightOverR O π hπ R₀ R M₀ G Chart I h)) :=
    TwoIdealAlgebraPatching.pullback_finiteType_of_surjective
      (D.restrictLeftOverR O π hπ R₀ R M₀ G Chart I h)
      (D.restrictRightOverR O π hπ R₀ R M₀ G Chart I h)
      (quotientRestrictLeft_surjective O π hπ R₀ R M₀ G Chart I h
        D.left D.right)
      (quotientRestrictRightOfReduced_surjective O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.reducedOverlap D.thickening)
  exact hpull.equiv
    (D.coordinateEqualizerEquivFiniteTypePullback
      O π hπ R₀ R M₀ G Chart I h).symm

/- The reduced-path represented coordinate equalizer is consequently
noetherian. -/
theorem coordinateEqualizer_isNoetherianRing :
    IsNoetherianRing D.coordinateEqualizer := by
  letI : Algebra.FiniteType R D.coordinateEqualizer :=
    D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h
  exact Algebra.FiniteType.isNoetherianRing R D.coordinateEqualizer

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
