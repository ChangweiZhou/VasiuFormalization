import RequestProject.Concrete.SplitTorusBaseChange

/-!
# Base change of the data entering split reductivity

This module continues the analysis of the open item
`VasiuICM.OpenSplitReductive.isReductive_baseChange`
(`RequestProject/Open/FppfLocallySplitReductive.lean`), which asserts that the
*split* reductivity predicate of
`RequestProject/Concrete/ReductiveGroupScheme.lean` ascends along a base change
`k → S`.

`RequestProject/Concrete/SplitTorusBaseChange.lean` provides the coordinate
comparisons `(𝔾ₘ^r)_S ≅ 𝔾ₘ^r` and `(𝔾ₐ)_S ≅ 𝔾ₐ` over `S`.  Using them, the
data of a `SplitReductiveDatum` are transported here:

* `VasiuICM.AffineGroupHopf.Hom.baseChange_surjective` — a closed immersion
  stays a closed immersion after base change (right exactness of `S ⊗[k] -`);
* `VasiuICM.SplitReductiveDatum.baseChangeTorusEmb` — the base-changed split
  maximal torus `𝔾ₘ^r → G_S` over `S`, with its surjectivity;
* `VasiuICM.SplitReductiveDatum.baseChangeRootEmb` — the base-changed root
  subgroups `𝔾ₐ → G_S` over `S`, with their surjectivity;
* `VasiuICM.SplitReductiveDatum.baseChange` — the base-changed datum, assuming
  the two clauses that are *not* formal consequences of the constructions
  above: the weight condition and the generation condition over `S`;
* `VasiuICM.isReductive_baseChange_of_weight_of_generated` — consequently the
  ascent of split reductivity, with exactly those two clauses as hypotheses.

This isolates the genuine content of the open item: the roots, the torus and
the root subgroups base change formally, and what is missing is the ascent of
the weight equality and of the generation clause.
-/

namespace VasiuICM

universe u v w

open TensorProduct

section BaseChangeSurjective

variable {k : Type u} [CommRing k] (S : Type u) [CommRing S] [Algebra k S]
  {G : AffineGroupHopf.{u, v} k} {H : AffineGroupHopf.{u, w} k}

/-- **A closed immersion stays a closed immersion after base change.**  If the
coordinate map of `φ : G → H` is surjective then so is the coordinate map of
`φ_S : G_S → H_S`; this is right exactness of `S ⊗[k] -`. -/
theorem AffineGroupHopf.Hom.baseChange_surjective (φ : AffineGroupHopf.Hom G H)
    (hφ : Function.Surjective (φ : H.Coord → G.Coord)) :
    Function.Surjective
      ((φ.baseChange S : AffineGroupHopf.Hom (G.baseChange S) (H.baseChange S)) :
        (H.baseChange S).Coord → (G.baseChange S).Coord) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul s a =>
      obtain ⟨b, rfl⟩ := hφ a
      exact ⟨s ⊗ₜ[k] b, AffineGroupHopf.Hom.baseChange_tmul S φ s b⟩
  | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x + y, map_add _ _ _⟩

end BaseChangeSurjective

section Datum

variable {k : Type u} [CommRing k] (S : Type u) [CommRing S] [Algebra k S]
  {G : AffineGroupHopf.{u, v} k}

namespace AffineGroupHopf.SplitReductiveDatum

/-- **The base-changed split maximal torus.**  It is the base change of the
torus embedding of `D`, read through the comparison
`(𝔾ₘ^r)_S ≅ 𝔾ₘ^r` over `S`. -/
noncomputable def baseChangeTorusEmb (D : AffineGroupHopf.SplitReductiveDatum G) :
    AffineGroupHopf.Hom (splitTorus S D.rank) (G.baseChange S) :=
  AffineGroupHopf.Hom.comp (D.torusEmb.baseChange S)
    ((splitTorusBaseChangeEquiv k S D.rank).toBialgHom)

theorem baseChangeTorusEmb_surjective (D : AffineGroupHopf.SplitReductiveDatum G) :
    Function.Surjective
      ((D.baseChangeTorusEmb S : AffineGroupHopf.Hom (splitTorus S D.rank) (G.baseChange S)) :
        (G.baseChange S).Coord → (splitTorus S D.rank).Coord) := by
  have hbc := AffineGroupHopf.Hom.baseChange_surjective S D.torusEmb D.torusEmb_surjective
  intro t
  obtain ⟨a, ha⟩ := hbc ((splitTorusBaseChangeEquiv k S D.rank).symm t)
  refine ⟨a, ?_⟩
  show (splitTorusBaseChangeEquiv k S D.rank) ((D.torusEmb.baseChange S) a) = t
  rw [ha]
  exact (splitTorusBaseChangeEquiv k S D.rank).apply_symm_apply t

/-- **The base-changed root subgroups.**  They are the base changes of the root
subgroups of `D`, read through the comparison `(𝔾ₐ)_S ≅ 𝔾ₐ` over `S`. -/
noncomputable def baseChangeRootEmb (D : AffineGroupHopf.SplitReductiveDatum G)
    (α : Fin D.rank → ℤ) (hα : α ∈ D.roots) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup S) (G.baseChange S) :=
  AffineGroupHopf.Hom.comp ((D.rootEmb α hα).baseChange S)
    ((additiveGroupBaseChangeEquiv k S).toBialgHom)

theorem baseChangeRootEmb_surjective (D : AffineGroupHopf.SplitReductiveDatum G)
    (α : Fin D.rank → ℤ) (hα : α ∈ D.roots) :
    Function.Surjective
      ((D.baseChangeRootEmb S α hα :
          AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup S) (G.baseChange S)) :
        (G.baseChange S).Coord → Polynomial S) := by
  have hbc := AffineGroupHopf.Hom.baseChange_surjective S (D.rootEmb α hα)
    (D.rootEmb_surjective α hα)
  intro t
  obtain ⟨a, ha⟩ := hbc ((additiveGroupBaseChangeEquiv k S).symm t)
  refine ⟨a, ?_⟩
  show (additiveGroupBaseChangeEquiv k S) (((D.rootEmb α hα).baseChange S) a) = t
  rw [ha]
  exact (additiveGroupBaseChangeEquiv k S).apply_symm_apply t

/-- **The base change of a split reductive datum**, relative to the two clauses
that do not follow formally from the constructions: the weight condition and
the generation condition over `S`. -/
noncomputable def baseChange (D : AffineGroupHopf.SplitReductiveDatum G)
    (hweight : ∀ (α : Fin D.rank → ℤ) (hα : α ∈ D.roots),
      AffineGroupHopf.torusConjugationMap (D.baseChangeTorusEmb S)
          (D.baseChangeRootEmb S α hα)
        = AffineGroupHopf.rootWeightMap α (D.baseChangeRootEmb S α hα))
    (hgen : ∀ H : (G.baseChange S).ClosedSubgroup,
      (∀ a ∈ H.ideal.toIdeal, D.baseChangeTorusEmb S a = 0) →
      (∀ (α : Fin D.rank → ℤ) (hα : α ∈ D.roots), ∀ a ∈ H.ideal.toIdeal,
        D.baseChangeRootEmb S α hα a = 0) →
      H.ideal.toIdeal = ⊥) :
    AffineGroupHopf.SplitReductiveDatum (G.baseChange S) where
  flat := AffineGroupHopf.IsFlat.baseChange D.flat S
  rank := D.rank
  torusEmb := D.baseChangeTorusEmb S
  torusEmb_surjective := D.baseChangeTorusEmb_surjective S
  roots := D.roots
  roots_ne_zero := D.roots_ne_zero
  roots_neg := D.roots_neg
  rootEmb := D.baseChangeRootEmb S
  rootEmb_surjective := D.baseChangeRootEmb_surjective S
  root_weight := hweight
  generated := hgen

end AffineGroupHopf.SplitReductiveDatum

/-- **Ascent of weak (root-generation) reductivity along a base change,
relative to the two clauses that do not ascend formally.**  (`IsReductive` is
only the weighted root-generation predicate, not SGA 3 reductivity.)

Given a split reductive datum `D` for `G` over `k`, the torus, the roots and
the root subgroups base change (`SplitReductiveDatum.baseChange`); if in
addition the weight equality and the generation clause hold for the
base-changed data, then `G_S` is weakly (root-generation) reductive.  This is the precise content
of the open item `VasiuICM.OpenSplitReductive.isReductive_baseChange`, with the
missing input isolated in the two hypotheses. -/
theorem isReductive_baseChange_of_weight_of_generated
    (D : AffineGroupHopf.SplitReductiveDatum G)
    (hweight : ∀ (α : Fin D.rank → ℤ) (hα : α ∈ D.roots),
      AffineGroupHopf.torusConjugationMap (D.baseChangeTorusEmb S)
          (D.baseChangeRootEmb S α hα)
        = AffineGroupHopf.rootWeightMap α (D.baseChangeRootEmb S α hα))
    (hgen : ∀ H : (G.baseChange S).ClosedSubgroup,
      (∀ a ∈ H.ideal.toIdeal, D.baseChangeTorusEmb S a = 0) →
      (∀ (α : Fin D.rank → ℤ) (hα : α ∈ D.roots), ∀ a ∈ H.ideal.toIdeal,
        D.baseChangeRootEmb S α hα a = 0) →
      H.ideal.toIdeal = ⊥) :
    AffineGroupHopf.IsReductive (G.baseChange S) :=
  ⟨D.baseChange S hweight hgen⟩

end Datum

section WeightNaturality

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]

/-- Inversion commutes with scalar extension as an equality of the complete
coordinate maps.  The proof uses scalar-extension extensionality, the
canonical-generator antipode formula, and antipode compatibility of a
bialgebra map. -/
theorem AffineGroupHopf.Hom.baseChange_comp_antipode
    {G : AffineGroupHopf.{u, v} k} {H : AffineGroupHopf.{u, w} k}
    (φ : AffineGroupHopf.Hom G H) :
    ((φ.baseChange S : (H.baseChange S).Coord →ₐ[S] (G.baseChange S).Coord).comp
      (AffineGroupPoints.antipodeAlgHom S (H.baseChange S).Coord))
      = Algebra.TensorProduct.map (AlgHom.id S S)
        ((φ : H.Coord →ₐ[k] G.Coord).comp
          (AffineGroupPoints.antipodeAlgHom k H.Coord)) := by
  refine baseChange_algHom_ext (fun b => ?_)
  change (φ.baseChange S) (HopfAlgebra.antipode S (H.toBaseChange S b)) =
    G.toBaseChange S (φ (HopfAlgebra.antipode k b))
  calc
    (φ.baseChange S) (HopfAlgebra.antipode S (H.toBaseChange S b)) =
        G.toBaseChange S (HopfAlgebra.antipode k (φ b)) :=
      AffineGroupHopf.Hom.baseChange_antipode_toBaseChange S φ b
    _ = G.toBaseChange S (φ (HopfAlgebra.antipode k b)) := by
      congr 1
      exact (LinearMap.congr_fun (bialgHom_comp_antipode φ) b).symm

/-- The comparison `S ⊗[k] (O(T) ⊗ O(𝔾ₐ)) ≅ O(T_S) ⊗ O(𝔾ₐ over S)` used to
compare the two coordinate maps of the weight condition. -/
noncomputable def torusPolyBaseChangeEquiv (r : ℕ) :
    S ⊗[k] ((splitTorus k r).Coord ⊗[k] (AdditiveGroupCoordinate.affineGroup k).Coord) ≃ₐ[S]
      (splitTorus S r).Coord ⊗[S] (AdditiveGroupCoordinate.affineGroup S).Coord :=
  (tensorBaseChangeAlgEquiv k S (splitTorus k r).Coord
      (AdditiveGroupCoordinate.affineGroup k).Coord).trans
    (Algebra.TensorProduct.congr (splitTorusBaseChangeEquiv k S r).toAlgEquiv
      (additiveGroupBaseChangeEquiv k S).toAlgEquiv)

@[simp]
theorem torusPolyBaseChangeEquiv_tmul (r : ℕ) (s : S) (x : (splitTorus k r).Coord)
    (p : Polynomial k) :
    torusPolyBaseChangeEquiv k S r (s ⊗ₜ[k] (x ⊗ₜ[k] p))
      = (splitTorusBaseChangeEquiv k S r) (s ⊗ₜ[k] x) ⊗ₜ[S]
        (additiveGroupBaseChangeEquiv k S) ((1 : S) ⊗ₜ[k] p) := rfl

/-- The comparison `S ⊗[k] (O(𝔾ₐ) ⊗ O(T)) ≅ O(𝔾ₐ over S) ⊗ O(T_S)`. -/
noncomputable def polyTorusBaseChangeEquiv (r : ℕ) :
    S ⊗[k] ((AdditiveGroupCoordinate.affineGroup k).Coord ⊗[k] (splitTorus k r).Coord) ≃ₐ[S]
      (AdditiveGroupCoordinate.affineGroup S).Coord ⊗[S] (splitTorus S r).Coord :=
  (tensorBaseChangeAlgEquiv k S (AdditiveGroupCoordinate.affineGroup k).Coord
      (splitTorus k r).Coord).trans
    (Algebra.TensorProduct.congr (additiveGroupBaseChangeEquiv k S).toAlgEquiv
      (splitTorusBaseChangeEquiv k S r).toAlgEquiv)

@[simp]
theorem polyTorusBaseChangeEquiv_tmul (r : ℕ) (s : S) (p : Polynomial k)
    (x : (splitTorus k r).Coord) :
    polyTorusBaseChangeEquiv k S r (s ⊗ₜ[k] (p ⊗ₜ[k] x))
      = (additiveGroupBaseChangeEquiv k S) (s ⊗ₜ[k] p) ⊗ₜ[S]
        (splitTorusBaseChangeEquiv k S r) ((1 : S) ⊗ₜ[k] x) := rfl

section AlgSMul
-- Mathlib Dec 2026: `≃ₐ[S]` records the scalar action; elaborate it as the algebra's own
-- action, which is what the uses below expect (definitionally the same action).
attribute [local instance 2000] Algebra.toSMul

/-- The comparison `S ⊗[k] (O(T) ⊗ (O(𝔾ₐ) ⊗ O(T)))
≅ O(T_S) ⊗ (O(𝔾ₐ over S) ⊗ O(T_S))`, the domain of the three-fold product
entering the conjugation map. -/
noncomputable def torusPolyTorusBaseChangeEquiv (r : ℕ) :
    S ⊗[k] ((splitTorus k r).Coord ⊗[k]
        ((AdditiveGroupCoordinate.affineGroup k).Coord ⊗[k] (splitTorus k r).Coord)) ≃ₐ[S]
      (splitTorus S r).Coord ⊗[S]
        ((AdditiveGroupCoordinate.affineGroup S).Coord ⊗[S] (splitTorus S r).Coord) :=
  (tensorBaseChangeAlgEquiv k S (splitTorus k r).Coord
      ((AdditiveGroupCoordinate.affineGroup k).Coord ⊗[k] (splitTorus k r).Coord)).trans
    (Algebra.TensorProduct.congr (splitTorusBaseChangeEquiv k S r).toAlgEquiv
      (polyTorusBaseChangeEquiv k S r))

end AlgSMul

@[simp]
theorem torusPolyTorusBaseChangeEquiv_tmul (r : ℕ) (s : S) (x : (splitTorus k r).Coord)
    (z : (AdditiveGroupCoordinate.affineGroup k).Coord ⊗[k] (splitTorus k r).Coord) :
    torusPolyTorusBaseChangeEquiv k S r (s ⊗ₜ[k] (x ⊗ₜ[k] z))
      = (splitTorusBaseChangeEquiv k S r) (s ⊗ₜ[k] x) ⊗ₜ[S]
        (polyTorusBaseChangeEquiv k S r) ((1 : S) ⊗ₜ[k] z) := rfl

/-- **The characters of the split torus base change.** -/
theorem splitTorusBaseChangeEquiv_torusCharacter :
    ∀ (r : ℕ) (α : Fin r → ℤ),
      splitTorusBaseChangeEquiv k S r ((1 : S) ⊗ₜ[k] torusCharacter k r α)
        = torusCharacter S r α
  | 0, _ => by
      show (Bialgebra.TensorProduct.rid k S S) ((1 : S) ⊗ₜ[k] (1 : k)) = 1
      exact map_one _
  | r + 1, α => by
      show tensorBialgEquivCongr (laurentBaseChangeBialgEquiv k S)
          (splitTorusBaseChangeEquiv k S r)
          (tensorBaseChangeBialgEquiv k S (LaurentPolynomial k) (splitTorus k r).Coord
            ((1 : S) ⊗ₜ[k] ((LaurentPolynomial.T (α 0) : LaurentPolynomial k) ⊗ₜ[k]
              torusCharacter k r (fun i => α i.succ)))) = _
      rw [tensorBaseChangeBialgEquiv_tmul, tensorBialgEquivCongr_tmul,
        laurentBaseChangeBialgEquiv_one_tmul_T,
        splitTorusBaseChangeEquiv_torusCharacter r (fun i => α i.succ)]
      rfl

/-- The element at which the weight map evaluates base changes correctly. -/
theorem torusPolyBaseChangeEquiv_generator (r : ℕ) (α : Fin r → ℤ) :
    torusPolyBaseChangeEquiv k S r
        ((1 : S) ⊗ₜ[k] (torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k)))
      = torusCharacter S r α ⊗ₜ[S] (Polynomial.X : Polynomial S) := by
  rw [torusPolyBaseChangeEquiv_tmul, splitTorusBaseChangeEquiv_torusCharacter,
    additiveGroupBaseChangeEquiv_one_tmul_X]

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
/-- Evaluation at the weight generator commutes with base change. -/
theorem aeval_torusCharacter_baseChange (r : ℕ) (α : Fin r → ℤ) (p : Polynomial k) :
    Polynomial.aeval (torusCharacter S r α ⊗ₜ[S] (Polynomial.X : Polynomial S))
        ((additiveGroupBaseChangeEquiv k S) ((1 : S) ⊗ₜ[k] p))
      = torusPolyBaseChangeEquiv k S r ((1 : S) ⊗ₜ[k]
        (Polynomial.aeval (torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k)) p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      erw [TensorProduct.tmul_add, map_add, map_add, hp, hq, map_add, TensorProduct.tmul_add,
        map_add]
      rfl
  | monomial n c =>
      have hmon : ((1 : S) ⊗ₜ[k] (Polynomial.monomial n c : Polynomial k))
          = (algebraMap k S c) • (((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k)) ^ n) := by
        rw [Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      have hk : Polynomial.aeval (torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k))
          (Polynomial.monomial n c)
          = c • ((torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k)) ^ n) := by
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      have h1 : (((1 : S) ⊗ₜ[k]
            (torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k))) ^ n)
          = (1 : S) ⊗ₜ[k] ((torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k)) ^ n) := by
        rw [Algebra.TensorProduct.tmul_pow, one_pow]
      have hstep : ((1 : S) ⊗ₜ[k]
            (c • ((torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k)) ^ n)))
          = (algebraMap k S c) •
            (((1 : S) ⊗ₜ[k]
              (torusCharacter k r α ⊗ₜ[k] (Polynomial.X : Polynomial k))) ^ n) := by
        rw [h1, TensorProduct.tmul_smul, ← algebraMap_smul (R := k) S]
      erw [hmon, map_smul, map_pow, additiveGroupBaseChangeEquiv_one_tmul_X, map_smul,
        map_pow, Polynomial.aeval_X, hk, hstep, map_smul, map_pow,
        torusPolyBaseChangeEquiv_generator]
      rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Multiplication of two scheme maps commutes with base change.**  The
comparison `tensorBaseChangeAlgEquiv` intertwines the base change of
`Δ` followed by `f ⊗ g` with the same construction over `S`. -/
theorem baseChange_map_comul (A : Type*) [CommRing A] [Bialgebra k A]
    (X : Type u) [CommRing X] [Algebra k X] (Y : Type u) [CommRing Y] [Algebra k Y]
    (X' : Type u) [CommRing X'] [Algebra S X'] (Y' : Type u) [CommRing Y'] [Algebra S Y']
    (eX : S ⊗[k] X →ₐ[S] X') (eY : S ⊗[k] Y →ₐ[S] Y')
    (f : A →ₐ[k] X) (g : A →ₐ[k] Y) (a : A) :
    (Algebra.TensorProduct.map
        (eX.comp (Algebra.TensorProduct.map (AlgHom.id S S) f))
        (eY.comp (Algebra.TensorProduct.map (AlgHom.id S S) g)))
        (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[k] a))
      = (Algebra.TensorProduct.map eX eY)
        (tensorBaseChangeAlgEquiv k S X Y
          ((1 : S) ⊗ₜ[k] ((Algebra.TensorProduct.map f g) (Coalgebra.comul (R := k) a)))) := by
  simp only [comul_tmul, CommSemiring.comul_apply]
  generalize Coalgebra.comul (R := k) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorBaseChangeAlgEquiv_tmul,
        AlgHom.comp_apply]
  | add p q hp hq =>
      simp only [TensorProduct.tmul_add, map_add, hp, hq]

/-- The binary multiplication coordinate map commutes with scalar extension on
an actual base-change generator.  This packages `baseChange_map_comul` with
identity target comparisons, which is the inner multiplication step in the
three-factor torus-conjugation map. -/
theorem baseChange_multiplyMaps_tmul (A : Type*) [CommRing A] [Bialgebra k A]
    (X : Type u) [CommRing X] [Algebra k X] (Y : Type u) [CommRing Y] [Algebra k Y]
    (f : A →ₐ[k] X) (g : A →ₐ[k] Y) (a : A) :
    (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id S S) f)
        (Algebra.TensorProduct.map (AlgHom.id S S) g))
        (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[k] a))
      = tensorBaseChangeAlgEquiv k S X Y ((1 : S) ⊗ₜ[k]
          ((Algebra.TensorProduct.map f g) (Coalgebra.comul (R := k) a))) := by
  simpa using! baseChange_map_comul k S A X Y (S ⊗[k] X) (S ⊗[k] Y)
    (AlgHom.id _ _) (AlgHom.id _ _) f g a

/-- The binary multiplication coordinate map itself, not only its values on
generators, commutes with scalar extension.  The proof upgrades the
generator calculation with `baseChange_algHom_ext`; this is the form needed
as the inner map of a three-fold product. -/
theorem baseChange_multiplyMaps (A : Type*) [CommRing A] [Bialgebra k A]
    (X : Type u) [CommRing X] [Algebra k X] (Y : Type u) [CommRing Y] [Algebra k Y]
    (f : A →ₐ[k] X) (g : A →ₐ[k] Y) :
    (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id S S) f)
        (Algebra.TensorProduct.map (AlgHom.id S S) g)).comp
        (Bialgebra.comulAlgHom S (S ⊗[k] A))
      = (tensorBaseChangeAlgEquiv k S X Y).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          ((Algebra.TensorProduct.map f g).comp (Bialgebra.comulAlgHom k A))) := by
  refine baseChange_algHom_ext (fun a => ?_)
  exact baseChange_multiplyMaps_tmul k S A X Y f g a

section AlgSMul
-- Mathlib Dec 2026: `≃ₐ[S]` records the scalar action; elaborate it as the algebra's own
-- action, which is what the uses below expect (definitionally the same action).
attribute [local instance 2000] Algebra.toSMul

/-- The target comparison for a three-fold product is obtained by first
comparing the outer factor and then the parenthesized inner pair.  This names
the actual reassociation map required by base-changed torus conjugation. -/
noncomputable def tripleTensorBaseChangeAlgEquiv
    (X : Type u) [CommRing X] [Algebra k X]
    (Y : Type u) [CommRing Y] [Algebra k Y]
    (Z : Type u) [CommRing Z] [Algebra k Z] :
    S ⊗[k] (X ⊗[k] (Y ⊗[k] Z)) ≃ₐ[S]
      (S ⊗[k] X) ⊗[S] ((S ⊗[k] Y) ⊗[S] (S ⊗[k] Z)) :=
  (tensorBaseChangeAlgEquiv k S X (Y ⊗[k] Z)).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : (S ⊗[k] X) ≃ₐ[S] (S ⊗[k] X))
      (tensorBaseChangeAlgEquiv k S Y Z))

end AlgSMul

@[simp]
theorem tripleTensorBaseChangeAlgEquiv_tmul
    (X : Type u) [CommRing X] [Algebra k X]
    (Y : Type u) [CommRing Y] [Algebra k Y]
    (Z : Type u) [CommRing Z] [Algebra k Z]
    (s : S) (x : X) (y : Y) (z : Z) :
    tripleTensorBaseChangeAlgEquiv k S X Y Z
        (s ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z))) =
      (s ⊗ₜ[k] x) ⊗ₜ[S] (((1 : S) ⊗ₜ[k] y) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] z)) := rfl

@[simp]
theorem tripleTensorBaseChangeAlgEquiv_tmul_right
    (X : Type u) [CommRing X] [Algebra k X]
    (Y : Type u) [CommRing Y] [Algebra k Y]
    (Z : Type u) [CommRing Z] [Algebra k Z]
    (s : S) (x : X) (z : Y ⊗[k] Z) :
    tripleTensorBaseChangeAlgEquiv k S X Y Z
        (s ⊗ₜ[k] (x ⊗ₜ[k] z)) =
      (s ⊗ₜ[k] x) ⊗ₜ[S] (tensorBaseChangeAlgEquiv k S Y Z ((1 : S) ⊗ₜ[k] z)) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The named three-factor comparison is the expanded triple comparison
followed by the factorwise torus/additive/torus comparisons. -/
theorem torusPolyTorusBaseChangeEquiv_eq_map_triple (r : ℕ)
    (q : S ⊗[k] ((splitTorus k r).Coord ⊗[k]
      ((AdditiveGroupCoordinate.affineGroup k).Coord ⊗[k] (splitTorus k r).Coord))) :
    (Algebra.TensorProduct.map
        (splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom
        (Algebra.TensorProduct.map
          (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
          (splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom))
      (tripleTensorBaseChangeAlgEquiv k S (splitTorus k r).Coord
        (AdditiveGroupCoordinate.affineGroup k).Coord (splitTorus k r).Coord q)
      =
    torusPolyTorusBaseChangeEquiv k S r q := by
  -- Mathlib Dec 2026: the two algebra structures do not compose as algebra maps any more,
  -- so `F` is the composite as a function.
  let F := fun q => (Algebra.TensorProduct.map
      (splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom
      (Algebra.TensorProduct.map
        (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
        (splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom))
      (tripleTensorBaseChangeAlgEquiv k S (splitTorus k r).Coord
        (AdditiveGroupCoordinate.affineGroup k).Coord (splitTorus k r).Coord q)
  have hF0 : F 0 = 0 := by simp only [F, map_zero]
  have hFadd : ∀ a b, F (a + b) = F a + F b := fun a b => by simp only [F, map_add]
  let G := fun q => torusPolyTorusBaseChangeEquiv k S r q
  have hG0 : G 0 = 0 := by simp only [G, map_zero]
  have hGadd : ∀ a b, G (a + b) = G a + G b := fun a b => by simp only [G, map_add]
  change F q = G q
  induction q using TensorProduct.induction_on with
  | zero =>
      calc
        F 0 = 0 := hF0
        _ = G 0 := hG0.symm
  | tmul s t =>
      induction t using TensorProduct.induction_on with
      | zero =>
          rw [TensorProduct.tmul_zero]
          calc
            F 0 = 0 := hF0
            _ = G 0 := hG0.symm
      | tmul x z =>
          induction z using TensorProduct.induction_on with
          | zero =>
              rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]
              calc
                F 0 = 0 := hF0
                _ = G 0 := hG0.symm
          | tmul p y =>
              dsimp only [F, G]
              change (Algebra.TensorProduct.map
                    (splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom
                    (Algebra.TensorProduct.map
                      (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
                      (splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom))
                  (tripleTensorBaseChangeAlgEquiv k S (splitTorus k r).Coord
                    (AdditiveGroupCoordinate.affineGroup k).Coord (splitTorus k r).Coord
                    (s ⊗ₜ[k] (x ⊗ₜ[k] (p ⊗ₜ[k] y))))
                =
                torusPolyTorusBaseChangeEquiv k S r
                  (s ⊗ₜ[k] (x ⊗ₜ[k] (p ⊗ₜ[k] y)))
              rw [tripleTensorBaseChangeAlgEquiv_tmul,
                Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
                torusPolyTorusBaseChangeEquiv_tmul, polyTorusBaseChangeEquiv_tmul]
              rfl
          | add p q hp hq =>
              rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
              calc
                F (s ⊗ₜ[k] (x ⊗ₜ[k] p) + s ⊗ₜ[k] (x ⊗ₜ[k] q))
                    = F (s ⊗ₜ[k] (x ⊗ₜ[k] p)) + F (s ⊗ₜ[k] (x ⊗ₜ[k] q)) :=
                  hFadd _ _
                _ = G (s ⊗ₜ[k] (x ⊗ₜ[k] p)) + G (s ⊗ₜ[k] (x ⊗ₜ[k] q)) :=
                  congrArg₂ HAdd.hAdd hp hq
                _ = G (s ⊗ₜ[k] (x ⊗ₜ[k] p) + s ⊗ₜ[k] (x ⊗ₜ[k] q)) :=
                  (hGadd _ _).symm
      | add p q hp hq =>
          rw [TensorProduct.tmul_add]
          calc
            F (s ⊗ₜ[k] p + s ⊗ₜ[k] q) = F (s ⊗ₜ[k] p) + F (s ⊗ₜ[k] q) :=
              hFadd _ _
            _ = G (s ⊗ₜ[k] p) + G (s ⊗ₜ[k] q) :=
              congrArg₂ HAdd.hAdd hp hq
            _ = G (s ⊗ₜ[k] p + s ⊗ₜ[k] q) :=
              (hGadd _ _).symm
  | add p q hp hq =>
      calc
        F (p + q) = F p + F q := hFadd _ _
        _ = G p + G q := congrArg₂ HAdd.hAdd hp hq
        _ = G (p + q) := (hGadd _ _).symm

/-- The inverse factor of the base-changed torus embedding is the scalar
extension of the original inverse factor, followed by the split-torus
comparison. -/
theorem AffineGroupHopf.SplitReductiveDatum.baseChange_inverseSchemeHom
    {G : AffineGroupHopf.{u, v} k} (D : AffineGroupHopf.SplitReductiveDatum G) :
    AffineGroupHopf.inverseSchemeHom (D.baseChangeTorusEmb S)
      = (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (AffineGroupHopf.inverseSchemeHom D.torusEmb)) := by
  change ((splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom.comp
      ((D.torusEmb.baseChange S : (G.baseChange S).Coord →ₐ[S]
        ((splitTorus k D.rank).baseChange S).Coord).comp
        (AffineGroupPoints.antipodeAlgHom S (G.baseChange S).Coord)))
    = _
  rw [AffineGroupHopf.Hom.baseChange_comp_antipode]
  rfl

/-- Inverse-map transport for an arbitrary represented split-torus embedding.
This is the factor form used when assembling base-changed conjugation. -/
theorem AffineGroupHopf.baseChange_inverseSchemeHom
    {G : AffineGroupHopf.{u, v} k} {r : ℕ}
    (ι : AffineGroupHopf.Hom (splitTorus k r) G) :
    AffineGroupHopf.inverseSchemeHom
      (AffineGroupHopf.Hom.comp (ι.baseChange S)
        ((splitTorusBaseChangeEquiv k S r).toBialgHom))
      = (splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (AffineGroupHopf.inverseSchemeHom ι)) := by
  change ((splitTorusBaseChangeEquiv k S r).toAlgEquiv.toAlgHom.comp
      ((ι.baseChange S : (G.baseChange S).Coord →ₐ[S]
        ((splitTorus k r).baseChange S).Coord).comp
        (AffineGroupPoints.antipodeAlgHom S (G.baseChange S).Coord)))
    = _
  rw [AffineGroupHopf.Hom.baseChange_comp_antipode]
  rfl

/-- Coordinate form of the base-changed torus factor: first scalar extend the
original embedding, then apply the split-torus comparison. -/
theorem AffineGroupHopf.SplitReductiveDatum.baseChangeTorusEmb_toSchemeHom
    {G : AffineGroupHopf.{u, v} k} (D : AffineGroupHopf.SplitReductiveDatum G) :
    (D.baseChangeTorusEmb S).toSchemeHom
      = (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom.comp
        (D.torusEmb.baseChange S : (G.baseChange S).Coord →ₐ[S]
          ((splitTorus k D.rank).baseChange S).Coord) := rfl

/-- Coordinate form of the base-changed root factor: first scalar extend the
original root embedding, then apply the additive-group comparison. -/
theorem AffineGroupHopf.SplitReductiveDatum.baseChangeRootEmb_toSchemeHom
    {G : AffineGroupHopf.{u, v} k} (D : AffineGroupHopf.SplitReductiveDatum G)
    (α : Fin D.rank → ℤ) (hα : α ∈ D.roots) :
    (D.baseChangeRootEmb S α hα).toSchemeHom
      = (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom.comp
        ((D.rootEmb α hα).baseChange S : (G.baseChange S).Coord →ₐ[S]
          ((AdditiveGroupCoordinate.affineGroup k).baseChange S).Coord) := rfl

/-- The root-weight coordinate map of a base-changed root subgroup is the
scalar extension of the original root-weight map, followed by the explicit
`O(T) ⊗ O(𝔾ₐ)` comparison. -/
theorem AffineGroupHopf.SplitReductiveDatum.baseChange_rootWeightMap
    {G : AffineGroupHopf.{u, v} k} (D : AffineGroupHopf.SplitReductiveDatum G)
    (α : Fin D.rank → ℤ) (hα : α ∈ D.roots) :
    AffineGroupHopf.rootWeightMap α (D.baseChangeRootEmb S α hα)
      = (torusPolyBaseChangeEquiv k S D.rank).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (AffineGroupHopf.rootWeightMap α (D.rootEmb α hα))) := by
  refine baseChange_algHom_ext (fun a => ?_)
  change Polynomial.aeval (torusCharacter S D.rank α ⊗ₜ[S] (Polynomial.X : Polynomial S))
      ((additiveGroupBaseChangeEquiv k S)
        ((D.rootEmb α hα).baseChange S ((1 : S) ⊗ₜ[k] a))) = _
  rw [AffineGroupHopf.Hom.baseChange_tmul]
  exact aeval_torusCharacter_baseChange k S D.rank α ((D.rootEmb α hα) a)

/-- Collapsing the repeated torus factor has the expected coordinate formula. -/
theorem duplicateTorusFactor_tmul (r : ℕ) (x : (splitTorus k r).Coord)
    (p : Polynomial k) (y : (splitTorus k r).Coord) :
    duplicateTorusFactor k r (x ⊗ₜ[k] (p ⊗ₜ[k] y)) = (x * y) ⊗ₜ[k] p := by
  simp [duplicateTorusFactor, Algebra.TensorProduct.tmul_mul_tmul]

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
/-- Collapsing the repeated torus factor commutes with scalar extension. -/
theorem duplicateTorusFactor_baseChange (r : ℕ)
    (q : (splitTorus k r).Coord ⊗[k]
      (Polynomial k ⊗[k] (splitTorus k r).Coord)) :
    duplicateTorusFactor S r
      (torusPolyTorusBaseChangeEquiv k S r ((1 : S) ⊗ₜ[k] q))
      = torusPolyBaseChangeEquiv k S r ((1 : S) ⊗ₜ[k]
        (duplicateTorusFactor k r q)) := by
  -- Mathlib Dec 2026: the composites are taken as functions (see above).
  let F := fun q => duplicateTorusFactor S r (torusPolyTorusBaseChangeEquiv k S r q)
  have hF0 : F 0 = 0 := by simp only [F]; repeat erw [map_zero]
  have hFadd : ∀ a b, F (a + b) = F a + F b := fun a b => by simp only [F]; repeat erw [map_add]
  let G : S ⊗[k] ((splitTorus k r).Coord ⊗[k] (Polynomial k ⊗[k] (splitTorus k r).Coord)) →
      (splitTorus S r).Coord ⊗[S] Polynomial S := fun q => torusPolyBaseChangeEquiv k S r
    (Algebra.TensorProduct.map (AlgHom.id S S) (duplicateTorusFactor k r) q)
  have hG0 : G 0 = 0 := by
    simp only [G]; repeat erw [map_zero]
    rfl
  have hGadd : ∀ a b, G (a + b) = G a + G b := fun a b => by
    simp only [G]; repeat erw [map_add]
    rfl
  change F ((1 : S) ⊗ₜ[k] q) = G ((1 : S) ⊗ₜ[k] q)
  induction q using TensorProduct.induction_on with
  | zero =>
      rw [TensorProduct.tmul_zero]
      calc
        F 0 = 0 := hF0
        _ = G 0 := hG0.symm
  | tmul x t =>
      induction t using TensorProduct.induction_on with
      | zero =>
          rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]
          calc
        F 0 = 0 := hF0
        _ = G 0 := hG0.symm
      | tmul p y =>
          dsimp only [F, G]
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          change duplicateTorusFactor S r
              (torusPolyTorusBaseChangeEquiv k S r
                ((1 : S) ⊗ₜ[k] (x ⊗ₜ[k] (p ⊗ₜ[k] y))))
            = torusPolyBaseChangeEquiv k S r
              ((1 : S) ⊗ₜ[k] (duplicateTorusFactor k r (x ⊗ₜ[k] (p ⊗ₜ[k] y))))
          erw [torusPolyTorusBaseChangeEquiv_tmul, polyTorusBaseChangeEquiv_tmul,
            duplicateTorusFactor_tmul, duplicateTorusFactor_tmul,
            torusPolyBaseChangeEquiv_tmul]
          erw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
          simp only [one_mul]
          rfl
      | add p q hp hq =>
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
          calc
            F (1 ⊗ₜ[k] (x ⊗ₜ[k] p) + 1 ⊗ₜ[k] (x ⊗ₜ[k] q))
                = F (1 ⊗ₜ[k] (x ⊗ₜ[k] p)) + F (1 ⊗ₜ[k] (x ⊗ₜ[k] q)) :=
              hFadd _ _
            _ = G (1 ⊗ₜ[k] (x ⊗ₜ[k] p)) + G (1 ⊗ₜ[k] (x ⊗ₜ[k] q)) := by
              erw [hp, hq]
            _ = G (1 ⊗ₜ[k] (x ⊗ₜ[k] p) + 1 ⊗ₜ[k] (x ⊗ₜ[k] q)) :=
              (hGadd _ _).symm
  | add p q hp hq =>
      erw [TensorProduct.tmul_add]
      calc
        F (1 ⊗ₜ[k] p + 1 ⊗ₜ[k] q) = F (1 ⊗ₜ[k] p) + F (1 ⊗ₜ[k] q) :=
          hFadd _ _
        _ = G (1 ⊗ₜ[k] p) + G (1 ⊗ₜ[k] q) := by
          erw [hp, hq]
        _ = G (1 ⊗ₜ[k] p + 1 ⊗ₜ[k] q) :=
          (hGadd _ _).symm

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Three-fold multiplication commutes with scalar extension.  The inner
binary multiplication is replaced by `baseChange_multiplyMaps`, then the
outer factor is handled by `baseChange_map_comul`; the target is the explicit
parenthesized comparison above. -/
theorem baseChange_multiplyThreeMaps (A : Type*) [CommRing A] [Bialgebra k A]
    (X : Type u) [CommRing X] [Algebra k X]
    (Y : Type u) [CommRing Y] [Algebra k Y]
    (Z : Type u) [CommRing Z] [Algebra k Z]
    (f : A →ₐ[k] X) (g : A →ₐ[k] Y) (h : A →ₐ[k] Z) :
    (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id S S) f)
        ((Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (AlgHom.id S S) g)
            (Algebra.TensorProduct.map (AlgHom.id S S) h)).comp
          (Bialgebra.comulAlgHom S (S ⊗[k] A)))).comp
        (Bialgebra.comulAlgHom S (S ⊗[k] A))
      = (tripleTensorBaseChangeAlgEquiv k S X Y Z).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          ((Algebra.TensorProduct.map f
              ((Algebra.TensorProduct.map g h).comp (Bialgebra.comulAlgHom k A))).comp
            (Bialgebra.comulAlgHom k A))) := by
  refine baseChange_algHom_ext (fun a => ?_)
  simp only [AlgHom.comp_apply]
  change
    (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id S S) f)
        ((Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (AlgHom.id S S) g)
            (Algebra.TensorProduct.map (AlgHom.id S S) h)).comp
          (Bialgebra.comulAlgHom S (S ⊗[k] A))))
      (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[k] a))
      =
    (tripleTensorBaseChangeAlgEquiv k S X Y Z)
      ((1 : S) ⊗ₜ[k]
        ((Algebra.TensorProduct.map f
            ((Algebra.TensorProduct.map g h).comp (Bialgebra.comulAlgHom k A)))
          (Coalgebra.comul (R := k) a)))
  simp only [comul_tmul, CommSemiring.comul_apply]
  generalize Coalgebra.comul (R := k) a = t
  induction t using TensorProduct.induction_on with
  | zero =>
      simp
  | tmul x y =>
      rw [AlgebraTensorModule.tensorTensorTensorComm_tmul]
      rw [Algebra.TensorProduct.map_tmul]
      rw [Algebra.TensorProduct.map_tmul]
      rw [Algebra.TensorProduct.map_tmul]
      simp only [AlgHom.id_apply]
      change (1 ⊗ₜ[k] f x) ⊗ₜ[S]
          ((Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (AlgHom.id S S) g)
              (Algebra.TensorProduct.map (AlgHom.id S S) h))
            (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[k] y)))
        =
        (tripleTensorBaseChangeAlgEquiv k S X Y Z)
          ((1 : S) ⊗ₜ[k]
            (f x ⊗ₜ[k]
              (Algebra.TensorProduct.map g h (Coalgebra.comul (R := k) y))))
      rw [baseChange_multiplyMaps_tmul k S A Y Z g h y,
        tripleTensorBaseChangeAlgEquiv_tmul_right]
  | add p q hp hq =>
      simp only [TensorProduct.tmul_add, map_add, hp, hq]

/-- Postcomposing each factor of a three-fold multiplication map is the same
as postcomposing the product map by the tensor product of the three
postcomposition maps. -/
theorem AffineGroupHopf.multiplyThreeMaps_postcomp
    {R : Type u} [CommRing R]
    {G : AffineGroupHopf.{u, v} R}
    {X Y Z X' Y' Z' : AffineGroupHopf.{u, w} R}
    (eX : X.Coord →ₐ[R] X'.Coord) (eY : Y.Coord →ₐ[R] Y'.Coord)
    (eZ : Z.Coord →ₐ[R] Z'.Coord)
    (f : G.Coord →ₐ[R] X.Coord) (g : G.Coord →ₐ[R] Y.Coord)
    (h : G.Coord →ₐ[R] Z.Coord) :
    AffineGroupHopf.multiplyThreeMaps (eX.comp f) (eY.comp g) (eZ.comp h)
      = (Algebra.TensorProduct.map eX (Algebra.TensorProduct.map eY eZ)).comp
        (AffineGroupHopf.multiplyThreeMaps f g h) := by
  ext a
  simp only [AffineGroupHopf.multiplyThreeMaps, AffineGroupHopf.multiplyMaps]
  rw [Algebra.TensorProduct.map_comp eY g eZ h, AlgHom.comp_assoc,
    Algebra.TensorProduct.map_comp eX f (Algebra.TensorProduct.map eY eZ)
      ((Algebra.TensorProduct.map g h).comp G.comulAlgHom), AlgHom.comp_assoc]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The torus-conjugation coordinate map of base-changed root data is the
scalar extension of the original torus-conjugation map, followed by the
explicit `O(T) ⊗ O(𝔾ₐ)` comparison. -/
theorem AffineGroupHopf.SplitReductiveDatum.baseChange_torusConjugationMap
    {G : AffineGroupHopf.{u, v} k} (D : AffineGroupHopf.SplitReductiveDatum G)
    (α : Fin D.rank → ℤ) (hα : α ∈ D.roots) :
    AffineGroupHopf.torusConjugationMap (D.baseChangeTorusEmb S)
        (D.baseChangeRootEmb S α hα)
      = (torusPolyBaseChangeEquiv k S D.rank).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (AffineGroupHopf.torusConjugationMap D.torusEmb (D.rootEmb α hα))) := by
  refine baseChange_algHom_ext (fun a => ?_)
  change duplicateTorusFactor S D.rank
      (AffineGroupHopf.multiplyThreeMaps
        (D.baseChangeTorusEmb S).toSchemeHom
        (D.baseChangeRootEmb S α hα).toSchemeHom
        (AffineGroupHopf.inverseSchemeHom (D.baseChangeTorusEmb S))
        ((1 : S) ⊗ₜ[k] a))
    =
    torusPolyBaseChangeEquiv k S D.rank
      ((1 : S) ⊗ₜ[k]
        (duplicateTorusFactor k D.rank
          (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
            (D.rootEmb α hα).toSchemeHom
            (AffineGroupHopf.inverseSchemeHom D.torusEmb) a)))
  rw [AffineGroupHopf.SplitReductiveDatum.baseChangeTorusEmb_toSchemeHom,
    AffineGroupHopf.SplitReductiveDatum.baseChangeRootEmb_toSchemeHom,
    AffineGroupHopf.SplitReductiveDatum.baseChange_inverseSchemeHom]
  rw [show
      AffineGroupHopf.multiplyThreeMaps
          ((splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom.comp
            (D.torusEmb.baseChange S : (G.baseChange S).Coord →ₐ[S]
              ((splitTorus k D.rank).baseChange S).Coord))
          ((additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom.comp
            ((D.rootEmb α hα).baseChange S : (G.baseChange S).Coord →ₐ[S]
              ((AdditiveGroupCoordinate.affineGroup k).baseChange S).Coord))
          ((splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom.comp
            (Algebra.TensorProduct.map (AlgHom.id S S)
              (AffineGroupHopf.inverseSchemeHom D.torusEmb)))
        =
      (Algebra.TensorProduct.map
          (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
          (Algebra.TensorProduct.map
            (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
            (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom)).comp
        (AffineGroupHopf.multiplyThreeMaps
          (D.torusEmb.baseChange S : (G.baseChange S).Coord →ₐ[S]
            ((splitTorus k D.rank).baseChange S).Coord)
          ((D.rootEmb α hα).baseChange S : (G.baseChange S).Coord →ₐ[S]
            ((AdditiveGroupCoordinate.affineGroup k).baseChange S).Coord)
          (Algebra.TensorProduct.map (AlgHom.id S S)
            (AffineGroupHopf.inverseSchemeHom D.torusEmb)) ) from
      AffineGroupHopf.multiplyThreeMaps_postcomp
        (R := S) (G := G.baseChange S) (X := (splitTorus k D.rank).baseChange S)
        (Y := (AdditiveGroupCoordinate.affineGroup k).baseChange S)
        (Z := (splitTorus k D.rank).baseChange S) (X' := splitTorus S D.rank)
        (Y' := AdditiveGroupCoordinate.affineGroup S) (Z' := splitTorus S D.rank)
        (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
        (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
        (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
        (D.torusEmb.baseChange S : (G.baseChange S).Coord →ₐ[S]
          ((splitTorus k D.rank).baseChange S).Coord)
        ((D.rootEmb α hα).baseChange S : (G.baseChange S).Coord →ₐ[S]
          ((AdditiveGroupCoordinate.affineGroup k).baseChange S).Coord)
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (AffineGroupHopf.inverseSchemeHom D.torusEmb))]
  change duplicateTorusFactor S D.rank
      (((Algebra.TensorProduct.map
          (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
          (Algebra.TensorProduct.map
            (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
            (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom)).comp
        ((Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (AlgHom.id S S) D.torusEmb.toSchemeHom)
            ((Algebra.TensorProduct.map
                (Algebra.TensorProduct.map (AlgHom.id S S) (D.rootEmb α hα).toSchemeHom)
                (Algebra.TensorProduct.map (AlgHom.id S S)
                  (AffineGroupHopf.inverseSchemeHom D.torusEmb))).comp
              (Bialgebra.comulAlgHom S (S ⊗[k] G.Coord)))).comp
          (Bialgebra.comulAlgHom S (S ⊗[k] G.Coord))))
        ((1 : S) ⊗ₜ[k] a))
    =
    torusPolyBaseChangeEquiv k S D.rank
      ((1 : S) ⊗ₜ[k]
        (duplicateTorusFactor k D.rank
          (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
            (D.rootEmb α hα).toSchemeHom
            (AffineGroupHopf.inverseSchemeHom D.torusEmb) a)))
  rw [baseChange_multiplyThreeMaps k S G.Coord (splitTorus k D.rank).Coord
    (Polynomial k) (splitTorus k D.rank).Coord D.torusEmb.toSchemeHom
    (D.rootEmb α hα).toSchemeHom (AffineGroupHopf.inverseSchemeHom D.torusEmb)]
  have harg :
      (((tripleTensorBaseChangeAlgEquiv k S (splitTorus k D.rank).Coord
              (AdditiveGroupCoordinate.affineGroup k).Coord
              (splitTorus k D.rank).Coord).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id S S)
            ((Algebra.TensorProduct.map D.torusEmb.toSchemeHom
                  ((Algebra.TensorProduct.map (D.rootEmb α hα).toSchemeHom
                      (AffineGroupHopf.inverseSchemeHom D.torusEmb)).comp
                    (Bialgebra.comulAlgHom k G.Coord))).comp
              (Bialgebra.comulAlgHom k G.Coord))))
        ((1 : S) ⊗ₜ[k] a))
        =
      (tripleTensorBaseChangeAlgEquiv k S (splitTorus k D.rank).Coord
          (AdditiveGroupCoordinate.affineGroup k).Coord (splitTorus k D.rank).Coord)
        ((1 : S) ⊗ₜ[k]
          (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
            (D.rootEmb α hα).toSchemeHom
            (AffineGroupHopf.inverseSchemeHom D.torusEmb) a)) := by
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  change duplicateTorusFactor S D.rank
      (((Algebra.TensorProduct.map
          (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
          (Algebra.TensorProduct.map
            (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
            (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom)).comp
        ((tripleTensorBaseChangeAlgEquiv k S (splitTorus k D.rank).Coord
            (AdditiveGroupCoordinate.affineGroup k).Coord
            (splitTorus k D.rank).Coord).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id S S)
            ((Algebra.TensorProduct.map D.torusEmb.toSchemeHom
                  ((Algebra.TensorProduct.map (D.rootEmb α hα).toSchemeHom
                      (AffineGroupHopf.inverseSchemeHom D.torusEmb)).comp
                    (Bialgebra.comulAlgHom k G.Coord))).comp
              (Bialgebra.comulAlgHom k G.Coord)))))
        ((1 : S) ⊗ₜ[k] a))
    =
    torusPolyBaseChangeEquiv k S D.rank
      ((1 : S) ⊗ₜ[k]
        (duplicateTorusFactor k D.rank
          (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
            (D.rootEmb α hα).toSchemeHom
            (AffineGroupHopf.inverseSchemeHom D.torusEmb) a)))
  have hout :
      (((Algebra.TensorProduct.map
          (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
          (Algebra.TensorProduct.map
            (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
            (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom)).comp
        ((tripleTensorBaseChangeAlgEquiv k S (splitTorus k D.rank).Coord
            (AdditiveGroupCoordinate.affineGroup k).Coord
            (splitTorus k D.rank).Coord).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id S S)
            ((Algebra.TensorProduct.map D.torusEmb.toSchemeHom
                  ((Algebra.TensorProduct.map (D.rootEmb α hα).toSchemeHom
                      (AffineGroupHopf.inverseSchemeHom D.torusEmb)).comp
                    (Bialgebra.comulAlgHom k G.Coord))).comp
              (Bialgebra.comulAlgHom k G.Coord)))))
        ((1 : S) ⊗ₜ[k] a))
        =
      (Algebra.TensorProduct.map
          (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
          (Algebra.TensorProduct.map
            (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
            (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom))
        ((tripleTensorBaseChangeAlgEquiv k S (splitTorus k D.rank).Coord
            (AdditiveGroupCoordinate.affineGroup k).Coord
            (splitTorus k D.rank).Coord)
          ((1 : S) ⊗ₜ[k]
            (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
              (D.rootEmb α hα).toSchemeHom
              (AffineGroupHopf.inverseSchemeHom D.torusEmb) a))) := by
    exact congrArg
      (fun z =>
        (Algebra.TensorProduct.map
          (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom
          (Algebra.TensorProduct.map
            (additiveGroupBaseChangeEquiv k S).toAlgEquiv.toAlgHom
            (splitTorusBaseChangeEquiv k S D.rank).toAlgEquiv.toAlgHom)) z)
      harg
  rw [hout]
  rw [torusPolyTorusBaseChangeEquiv_eq_map_triple]
  change duplicateTorusFactor S D.rank
      (torusPolyTorusBaseChangeEquiv k S D.rank
        ((1 : S) ⊗ₜ[k]
          (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
            (D.rootEmb α hα).toSchemeHom
            (AffineGroupHopf.inverseSchemeHom D.torusEmb) a)))
    =
    torusPolyBaseChangeEquiv k S D.rank
      ((1 : S) ⊗ₜ[k]
        (duplicateTorusFactor k D.rank
          (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
            (D.rootEmb α hα).toSchemeHom
            (AffineGroupHopf.inverseSchemeHom D.torusEmb) a)))
  exact duplicateTorusFactor_baseChange k S D.rank
    (AffineGroupHopf.multiplyThreeMaps D.torusEmb.toSchemeHom
      (D.rootEmb α hα).toSchemeHom (AffineGroupHopf.inverseSchemeHom D.torusEmb) a)

/-- The root-weight condition of a split reductive datum is preserved by the
explicit base-changed torus and root subgroup embeddings. -/
theorem AffineGroupHopf.SplitReductiveDatum.baseChange_root_weight
    {G : AffineGroupHopf.{u, v} k} (D : AffineGroupHopf.SplitReductiveDatum G)
    (α : Fin D.rank → ℤ) (hα : α ∈ D.roots) :
    AffineGroupHopf.torusConjugationMap (D.baseChangeTorusEmb S)
        (D.baseChangeRootEmb S α hα)
      = AffineGroupHopf.rootWeightMap α (D.baseChangeRootEmb S α hα) := by
  rw [AffineGroupHopf.SplitReductiveDatum.baseChange_torusConjugationMap,
    AffineGroupHopf.SplitReductiveDatum.baseChange_rootWeightMap,
    D.root_weight α hα]

/-- Descent data for arbitrary closed subgroups after scalar extension.  This
is the missing Hopf-ideal extension/contraction theorem needed by the
generation clause: every closed subgroup of `G_S` must be the base change of an
actual closed subgroup of `G`. -/
structure SplitReductiveClosedSubgroupBaseChangeDescent
    (G : AffineGroupHopf.{u, v} k) (S : Type u) [CommRing S] [Algebra k S] where
  contract : (G.baseChange S).ClosedSubgroup → G.ClosedSubgroup
  baseChange_contract : ∀ H : (G.baseChange S).ClosedSubgroup, (contract H).baseChange S = H

namespace SplitReductiveClosedSubgroupBaseChangeDescent

/-- Closed-subgroup descent follows formally from Hopf-ideal
extension/contraction descent on the coordinate Hopf algebra. -/
noncomputable def ofHopfIdealBaseChangeDescent
    {G : AffineGroupHopf.{u, v} k}
    (D : HopfIdeal.BaseChangeDescent (R := k) (A := G.Coord) S) :
    SplitReductiveClosedSubgroupBaseChangeDescent (k := k) G S where
  contract H := ⟨D.contract H.ideal⟩
  baseChange_contract H := by
    apply AffineGroupHopf.ClosedSubgroup.ext
    exact D.baseChange_contract H.ideal

end SplitReductiveClosedSubgroupBaseChangeDescent

/-- The canonical coordinate map into a faithfully effective scalar extension,
as an explicit injectivity hypothesis for a represented affine group. -/
def AffineGroupHopfBaseChangeCoordinateInjective
    (G : AffineGroupHopf.{u, v} k) (S : Type u) [CommRing S] [Algebra k S] : Prop :=
  Function.Injective (G.toBaseChange S)

/-- If arbitrary closed subgroups of `G_S` descend from `G`, and the canonical
coordinate maps of the split torus and additive group are injective after base
change, then the generation clause of a split reductive datum ascends.  The
external boundary is closed-subgroup descent, not a caller-selected generation
predicate. -/
theorem AffineGroupHopf.SplitReductiveDatum.baseChange_generated_of_closedSubgroupDescent
    {G : AffineGroupHopf.{u, v} k} (D : AffineGroupHopf.SplitReductiveDatum G)
    (descent : SplitReductiveClosedSubgroupBaseChangeDescent (k := k) G S)
    (torusInj : AffineGroupHopfBaseChangeCoordinateInjective (k := k)
      (splitTorus k D.rank) S)
    (rootInj : AffineGroupHopfBaseChangeCoordinateInjective (k := k)
      (AdditiveGroupCoordinate.affineGroup k) S) :
    ∀ H : (G.baseChange S).ClosedSubgroup,
      (∀ a ∈ H.ideal.toIdeal, D.baseChangeTorusEmb S a = 0) →
      (∀ (α : Fin D.rank → ℤ) (hα : α ∈ D.roots), ∀ a ∈ H.ideal.toIdeal,
        D.baseChangeRootEmb S α hα a = 0) →
      H.ideal.toIdeal = ⊥ := by
  intro H htorus hroot
  let K := descent.contract H
  have hK : K.ideal.toIdeal = ⊥ := by
    apply D.generated K
    · intro a ha
      have hmem : G.toBaseChange S a ∈ H.ideal.toIdeal := by
        have hbase : G.toBaseChange S a ∈ (K.baseChange S).ideal.toIdeal :=
          HopfIdeal.one_tmul_mem_baseChangeIdeal (R := k) S ha
        simpa [K] using! congrArg
          (fun L : (G.baseChange S).ClosedSubgroup => G.toBaseChange S a ∈ L.ideal.toIdeal)
          (descent.baseChange_contract H) |>.mp hbase
      have hz := htorus (G.toBaseChange S a) hmem
      have hcalc :
          D.baseChangeTorusEmb S (G.toBaseChange S a) =
            (splitTorusBaseChangeEquiv k S D.rank)
              ((splitTorus k D.rank).toBaseChange S (D.torusEmb a)) := by
        change (splitTorusBaseChangeEquiv k S D.rank)
            ((D.torusEmb.baseChange S) ((1 : S) ⊗ₜ[k] a)) = _
        rw [AffineGroupHopf.Hom.baseChange_tmul]
        rfl
      rw [hcalc] at hz
      apply torusInj
      have htb0 : ((splitTorus k D.rank).toBaseChange S) 0 = 0 := by
        first
          | exact map_zero _
          | (show Algebra.TensorProduct.includeRight (0 : (splitTorus k D.rank).Coord) = 0; exact map_zero _)
          | (simp only [AffineGroupHopf.toBaseChange, Algebra.TensorProduct.includeRight_apply]; exact TensorProduct.tmul_zero _ _)
          | rfl
      exact (splitTorusBaseChangeEquiv k S D.rank).injective (hz.trans (by rw [htb0]; exact (map_zero _).symm))
    · intro α hα a ha
      have hmem : G.toBaseChange S a ∈ H.ideal.toIdeal := by
        have hbase : G.toBaseChange S a ∈ (K.baseChange S).ideal.toIdeal :=
          HopfIdeal.one_tmul_mem_baseChangeIdeal (R := k) S ha
        simpa [K] using! congrArg
          (fun L : (G.baseChange S).ClosedSubgroup => G.toBaseChange S a ∈ L.ideal.toIdeal)
          (descent.baseChange_contract H) |>.mp hbase
      have hz := hroot α hα (G.toBaseChange S a) hmem
      have hcalc :
          D.baseChangeRootEmb S α hα (G.toBaseChange S a) =
            (additiveGroupBaseChangeEquiv k S)
              ((AdditiveGroupCoordinate.affineGroup k).toBaseChange S
                ((D.rootEmb α hα) a)) := by
        change (additiveGroupBaseChangeEquiv k S)
            (((D.rootEmb α hα).baseChange S) ((1 : S) ⊗ₜ[k] a)) = _
        rw [AffineGroupHopf.Hom.baseChange_tmul]
        rfl
      rw [hcalc] at hz
      apply rootInj
      exact (additiveGroupBaseChangeEquiv k S).injective (by rw [map_zero]; exact hz)
  rw [← descent.baseChange_contract H]
  rw [AffineGroupHopf.ClosedSubgroup.baseChange_ideal, HopfIdeal.baseChange_toIdeal, hK]
  simp [HopfIdeal.baseChangeIdeal]

/-- Ascent of split reductivity after the explicit weight-transport theorem:
only the generation clause remains as an input. -/
theorem isReductive_baseChange_of_generated
    {G : AffineGroupHopf.{u, v} k}
    (D : AffineGroupHopf.SplitReductiveDatum G)
    (hgen : ∀ H : (G.baseChange S).ClosedSubgroup,
      (∀ a ∈ H.ideal.toIdeal, D.baseChangeTorusEmb S a = 0) →
      (∀ (α : Fin D.rank → ℤ) (hα : α ∈ D.roots), ∀ a ∈ H.ideal.toIdeal,
        D.baseChangeRootEmb S α hα a = 0) →
      H.ideal.toIdeal = ⊥) :
    AffineGroupHopf.IsReductive (G.baseChange S) :=
  isReductive_baseChange_of_weight_of_generated S D
    (AffineGroupHopf.SplitReductiveDatum.baseChange_root_weight k S D) hgen

/-- Ascent of split reductivity after the explicit weight transport and the
closed-subgroup descent boundary for generation.  This is the current sharp
base-change frontier: it needs descent of arbitrary closed subgroups of `G_S`
and injectivity of the canonical coordinate maps for the split torus and
additive group, not a restated root-weight hypothesis. -/
theorem isReductive_baseChange_of_closedSubgroupDescent
    {G : AffineGroupHopf.{u, v} k}
    (D : AffineGroupHopf.SplitReductiveDatum G)
    (descent : SplitReductiveClosedSubgroupBaseChangeDescent (k := k) G S)
    (torusInj : AffineGroupHopfBaseChangeCoordinateInjective (k := k)
      (splitTorus k D.rank) S)
    (rootInj : AffineGroupHopfBaseChangeCoordinateInjective (k := k)
      (AdditiveGroupCoordinate.affineGroup k) S) :
    AffineGroupHopf.IsReductive (G.baseChange S) :=
  isReductive_baseChange_of_generated k S D
    (AffineGroupHopf.SplitReductiveDatum.baseChange_generated_of_closedSubgroupDescent
      k S D descent torusInj rootInj)

/-- Faithfully flat version of the closed-subgroup-descent frontier.  The
coordinate injectivity required to reflect containment of the base-changed
torus and root subgroups is supplied by faithful flatness of `S/k`. -/
theorem isReductive_baseChange_of_closedSubgroupDescent_faithfullyFlat
    {G : AffineGroupHopf.{u, v} k} [Module.FaithfullyFlat k S]
    (D : AffineGroupHopf.SplitReductiveDatum G)
    (descent : SplitReductiveClosedSubgroupBaseChangeDescent (k := k) G S) :
    AffineGroupHopf.IsReductive (G.baseChange S) :=
  isReductive_baseChange_of_closedSubgroupDescent k S D descent
    (AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat (splitTorus k D.rank) S)
    (AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat
      (AdditiveGroupCoordinate.affineGroup k) S)

/-- Faithfully flat split-reductive base change reduced to Hopf-ideal
extension/contraction for the ambient coordinate Hopf algebra. -/
theorem isReductive_baseChange_of_hopfIdealDescent_faithfullyFlat
    {G : AffineGroupHopf.{u, v} k} [Module.FaithfullyFlat k S]
    (D : AffineGroupHopf.SplitReductiveDatum G)
    (descent : HopfIdeal.BaseChangeDescent (R := k) (A := G.Coord) S) :
    AffineGroupHopf.IsReductive (G.baseChange S) :=
  isReductive_baseChange_of_closedSubgroupDescent_faithfullyFlat k S D
    (SplitReductiveClosedSubgroupBaseChangeDescent.ofHopfIdealBaseChangeDescent
      k S descent)

end WeightNaturality

end VasiuICM
