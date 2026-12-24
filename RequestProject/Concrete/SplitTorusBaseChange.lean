import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import RequestProject.Concrete.AffineGroupBaseChange
import RequestProject.Concrete.ReductiveGroupScheme

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# Base change of split tori and of split reductive data

This module supplies part of the open item
`VasiuICM.OpenSplitReductive.isReductive_baseChange`
(`RequestProject/Open/FppfLocallySplitReductive.lean`): the ascent of the
*split* reductivity predicate of
`RequestProject/Concrete/ReductiveGroupScheme.lean` along a base change
`k → S`.

What is constructed here is the actual comparison of represented groups:

* `VasiuICM.multiplicativeGroupBaseChangeEquiv` — `(𝔾ₘ)_S ≅ 𝔾ₘ` over `S`, as a
  bialgebra equivalence of the actual coordinate algebras
  `S ⊗[k] k[T,T⁻¹] ≅ S[T,T⁻¹]`;
* `VasiuICM.splitTorusBaseChangeEquiv` — `(𝔾ₘ^r)_S ≅ 𝔾ₘ^r` over `S`, by
  induction on the rank, using the base-change comparison for products;
* `VasiuICM.splitTorus_baseChange_isReductive` — the base change of a split
  torus is split reductive over `S`.

Nothing here assumes the ascent of the generation clause for a general group:
the torus case is obtained by *transporting the datum of the split torus over
`S`* along the constructed isomorphism, so the generation clause is the one
already proved over `S`.
-/

namespace VasiuICM

universe u

open TensorProduct

section BaseChangeExt

variable {k : Type u} [CommRing k] {S : Type u} [CommRing S] [Algebra k S]

/-- Two `S`-algebra maps out of a base-changed algebra agree as soon as they
agree on the canonical image `1 ⊗ a` of the original algebra. -/
theorem baseChange_algHom_ext {A : Type*} [CommRing A] [Algebra k A]
    {B : Type*} [Semiring B] [Algebra S B] {f g : (S ⊗[k] A) →ₐ[S] B}
    (h : ∀ a : A, f (1 ⊗ₜ[k] a) = g (1 ⊗ₜ[k] a)) : f = g := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s a =>
      have hs : (s ⊗ₜ[k] a : S ⊗[k] A) = s • ((1 : S) ⊗ₜ[k] a) := by
        rw [TensorProduct.smul_tmul']; simp
      rw [hs, map_smul, map_smul, h]
  | add p q hp hq => simp [hp, hq]

/-- Two `S`-algebra maps out of the base change of the Laurent algebra agree as
soon as they agree on the base-changed characters `1 ⊗ T^n`. -/
theorem baseChange_laurent_algHom_ext {B : Type*} [Semiring B] [Algebra S B]
    {f g : (S ⊗[k] LaurentPolynomial k) →ₐ[S] B}
    (h : ∀ n : ℤ, f (1 ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k))
      = g (1 ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k))) : f = g := by
  refine baseChange_algHom_ext (fun a => ?_)
  -- Mathlib v4.34: Laurent polynomials are a structure; induct through `AddMonoidAlgebra`.
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
  | single n c =>
      have hsingle : ((1 : S) ⊗ₜ[k] (AddMonoidAlgebra.single n c : LaurentPolynomial k))
          = (algebraMap k S c) •
            ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul, LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul,
          mul_one]
      rw [hsingle, map_smul, map_smul, h]

end BaseChangeExt

section MultiplicativeGroup

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]

/-- Coefficient extension takes the character `T^n` of `𝔾ₘ` over `k` to the
character `T^n` of `𝔾ₘ` over `S`. -/
theorem mapRangeRingHom_single_one (M : Type*) [AddMonoid M] [DecidableEq M] (n : M) :
    (AddMonoidAlgebra.mapRingHom (M := M) (algebraMap k S))
        (AddMonoidAlgebra.single n (1 : k))
      = AddMonoidAlgebra.single n (1 : S) := by
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

/-- The scalar-extension comparison `S ⊗[k] k[T,T⁻¹] ≅ S[T,T⁻¹]` sends the
base-changed character `1 ⊗ T^n` to `T^n`. -/
theorem scalarTensorEquiv_one_tmul_T (n : ℤ) :
    (AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) S)
        ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k))
      = LaurentPolynomial.T n := by
  rw [AddMonoidAlgebra.scalarTensorEquiv_tmul, one_smul]
  exact mapRangeRingHom_single_one k S ℤ n

/-- The comultiplication of the base-changed Laurent algebra on a base-changed
character: `1 ⊗ T^n` stays group-like. -/
theorem comul_one_tmul_T (n : ℤ) :
    Coalgebra.comul (R := S)
        ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k))
      = ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k)) ⊗ₜ[S]
        ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k)) := by
  simp only [comul_tmul, CommSemiring.comul_apply, LaurentPolynomial.comul_T,
    AlgebraTensorModule.tensorTensorTensorComm_tmul]

/-- **Base change of the Laurent algebra as a bialgebra**:
`S ⊗[k] k[T,T⁻¹] ≅ S[T,T⁻¹]`, the coordinate form of the base change of the
multiplicative group. -/
noncomputable def laurentBaseChangeBialgEquiv :
    (S ⊗[k] LaurentPolynomial k) ≃ₐc[S] LaurentPolynomial S :=
  BialgEquiv.ofAlgEquiv (AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) S)
    (by
      refine baseChange_laurent_algHom_ext (fun n => ?_)
      rw [AlgHom.comp_apply,
        show ((AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) S :
              (S ⊗[k] LaurentPolynomial k) ≃ₐ[S] LaurentPolynomial S) :
            (S ⊗[k] LaurentPolynomial k) →ₐ[S] LaurentPolynomial S)
            ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k))
          = LaurentPolynomial.T n from scalarTensorEquiv_one_tmul_T k S n]
      simp)
    (by
      refine baseChange_laurent_algHom_ext (fun n => ?_)
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, comul_one_tmul_T k S n,
        Algebra.TensorProduct.map_tmul,
        show ((AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) S :
              (S ⊗[k] LaurentPolynomial k) ≃ₐ[S] LaurentPolynomial S) :
            (S ⊗[k] LaurentPolynomial k) →ₐ[S] LaurentPolynomial S)
            ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k))
          = LaurentPolynomial.T n from scalarTensorEquiv_one_tmul_T k S n,
        LaurentPolynomial.comul_T])

@[simp]
theorem laurentBaseChangeBialgEquiv_one_tmul_T (n : ℤ) :
    laurentBaseChangeBialgEquiv k S
        ((1 : S) ⊗ₜ[k] (LaurentPolynomial.T n : LaurentPolynomial k))
      = LaurentPolynomial.T n :=
  scalarTensorEquiv_one_tmul_T k S n

/-- **Base change of the multiplicative group.**  The coordinate algebra of the
base change of `𝔾ₘ` is the Laurent algebra over `S`, as an `S`-bialgebra. -/
noncomputable def multiplicativeGroupBaseChangeEquiv :
    ((AffineGroupHopf.multiplicativeGroup k).baseChange S).Coord ≃ₐc[S]
      (AffineGroupHopf.multiplicativeGroup S).Coord :=
  laurentBaseChangeBialgEquiv k S

end MultiplicativeGroup

section TensorBaseChange

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]
  (A : Type u) [CommRing A] [Algebra k A] (B : Type u) [CommRing B] [Algebra k B]

/-- **Base change of a tensor product**, as an `S`-algebra equivalence
`S ⊗[k] (A ⊗[k] B) ≅ (S ⊗[k] A) ⊗[S] (S ⊗[k] B)`. -/
noncomputable def tensorBaseChangeAlgEquiv :
    S ⊗[k] (A ⊗[k] B) ≃ₐ[S] (S ⊗[k] A) ⊗[S] (S ⊗[k] B) :=
  ((Algebra.TensorProduct.cancelBaseChange k S S (S ⊗[k] A) B).trans
    (Algebra.TensorProduct.assoc k k S S A B)).symm

@[simp]
theorem tensorBaseChangeAlgEquiv_tmul (s : S) (a : A) (b : B) :
    tensorBaseChangeAlgEquiv k S A B (s ⊗ₜ[k] (a ⊗ₜ[k] b))
      = (s ⊗ₜ[k] a) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] b) := rfl

variable {k S A B}

/-- Two `S`-algebra maps out of the base change of a tensor product agree as
soon as they agree on the two families of generators `1 ⊗ (a ⊗ 1)` and
`1 ⊗ (1 ⊗ b)`. -/
theorem baseChange_tensor_algHom_ext {C : Type*} [Semiring C] [Algebra S C]
    {f g : (S ⊗[k] (A ⊗[k] B)) →ₐ[S] C}
    (ha : ∀ a : A, f (1 ⊗ₜ[k] (a ⊗ₜ[k] (1 : B))) = g (1 ⊗ₜ[k] (a ⊗ₜ[k] (1 : B))))
    (hb : ∀ b : B, f (1 ⊗ₜ[k] ((1 : A) ⊗ₜ[k] b)) = g (1 ⊗ₜ[k] ((1 : A) ⊗ₜ[k] b))) :
    f = g := by
  refine baseChange_algHom_ext (fun x => ?_)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      have hmul : ((1 : S) ⊗ₜ[k] (a ⊗ₜ[k] b))
          = ((1 : S) ⊗ₜ[k] (a ⊗ₜ[k] (1 : B))) * ((1 : S) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] b)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, mul_one]
      rw [hmul, map_mul, map_mul, ha, hb]
  | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]

end TensorBaseChange


private theorem splitTorus_algHom_zero {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    f 0 = 0 := map_zero f

private theorem splitTorus_algHom_add {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a b : A) :
    f (a + b) = f a + f b := map_add f a b

section TensorBaseChangeBialgebra

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]
  (A : Type u) [CommRing A] [Bialgebra k A] (B : Type u) [CommRing B] [Bialgebra k B]

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
/-- The comultiplication comparison on the first family of generators. -/
theorem tensorBaseChange_comul_left (a : A) :
    (Algebra.TensorProduct.map (tensorBaseChangeAlgEquiv k S A B : _ →ₐ[S] _)
        (tensorBaseChangeAlgEquiv k S A B : _ →ₐ[S] _))
        (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[k] (a ⊗ₜ[k] (1 : B))))
      = Coalgebra.comul (R := S)
        (tensorBaseChangeAlgEquiv k S A B ((1 : S) ⊗ₜ[k] (a ⊗ₜ[k] (1 : B)))) := by
  rw [tensorBaseChangeAlgEquiv_tmul]
  simp only [comul_tmul, CommSemiring.comul_apply, Bialgebra.comul_one]
  generalize Coalgebra.comul (R := k) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      LinearEquiv.map_zero, LinearMap.map_zero, splitTorus_algHom_zero]
  | tmul x y =>
      simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul]
      rfl
  | add p q hp hq =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, LinearEquiv.map_add, LinearMap.map_add, splitTorus_algHom_add, hp, hq]

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
/-- The comultiplication comparison on the second family of generators. -/
theorem tensorBaseChange_comul_right (b : B) :
    (Algebra.TensorProduct.map (tensorBaseChangeAlgEquiv k S A B : _ →ₐ[S] _)
        (tensorBaseChangeAlgEquiv k S A B : _ →ₐ[S] _))
        (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] b)))
      = Coalgebra.comul (R := S)
        (tensorBaseChangeAlgEquiv k S A B ((1 : S) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] b))) := by
  rw [tensorBaseChangeAlgEquiv_tmul]
  simp only [comul_tmul, CommSemiring.comul_apply, Bialgebra.comul_one]
  generalize Coalgebra.comul (R := k) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      LinearEquiv.map_zero, LinearMap.map_zero, splitTorus_algHom_zero]
  | tmul x y =>
      simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul]
      rfl
  | add p q hp hq =>
      simp only [TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, splitTorus_algHom_add, hp, hq]

theorem tensorBaseChange_comul_pure_linear (s : S) (a : A) (b : B) :
    TensorProduct.map (tensorBaseChangeAlgEquiv k S A B).toLinearMap
      (tensorBaseChangeAlgEquiv k S A B).toLinearMap
      (Coalgebra.comul (R := S) (s ⊗ₜ[k] (a ⊗ₜ[k] b))) =
      Coalgebra.comul (R := S)
        ((tensorBaseChangeAlgEquiv k S A B).toLinearMap (s ⊗ₜ[k] (a ⊗ₜ[k] b))) := by
  simp only [AlgEquiv.toLinearMap_apply, tensorBaseChangeAlgEquiv_tmul,
    comul_tmul, CommSemiring.comul_apply]
  generalize Coalgebra.comul (R := k) a = ta
  generalize Coalgebra.comul (R := k) b = tb
  induction ta using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      LinearEquiv.map_zero, LinearMap.map_zero]
  | tmul a₁ a₂ =>
    induction tb using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul b₁ b₂ =>
      simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        AlgEquiv.toLinearMap_apply, tensorBaseChangeAlgEquiv_tmul]
    | add p q hp hq =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul,
        LinearEquiv.map_add, LinearMap.map_add, hp, hq]
  | add p q hp hq =>
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul,
      LinearEquiv.map_add, LinearMap.map_add, hp, hq]

theorem tensorBaseChange_comul_linear_square :
    (TensorProduct.map (tensorBaseChangeAlgEquiv k S A B).toLinearMap
      (tensorBaseChangeAlgEquiv k S A B).toLinearMap).comp (Coalgebra.comul (R := S)) =
      (Coalgebra.comul (R := S)).comp (tensorBaseChangeAlgEquiv k S A B).toLinearMap := by
  ext a b
  exact tensorBaseChange_comul_pure_linear k S A B 1 a b

theorem tensorBaseChange_counit_linear_square :
    (Coalgebra.counit (R := S)).comp (tensorBaseChangeAlgEquiv k S A B).toLinearMap =
      Coalgebra.counit (R := S) := by
  ext a b
  change Coalgebra.counit (R := S)
    (tensorBaseChangeAlgEquiv k S A B ((1 : S) ⊗ₜ[k] (a ⊗ₜ[k] b))) =
      Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[k] (a ⊗ₜ[k] b))
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    tensorBaseChangeAlgEquiv_tmul, counit_tmul, CommSemiring.counit_apply,
    Algebra.smul_def, smul_eq_mul, map_mul, mul_one, mul_assoc,
    Algebra.algebraMap_self, RingHom.id_apply]

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 20000 in
/-- Base change commutes with tensor products of bialgebras, using direct
comultiplication and counit identities on the actual tensor modules. -/
noncomputable def tensorBaseChangeBialgEquiv :
    S ⊗[k] (A ⊗[k] B) ≃ₐc[S] (S ⊗[k] A) ⊗[S] (S ⊗[k] B) :=
  { tensorBaseChangeAlgEquiv k S A B with
    map_smul' := map_smul (tensorBaseChangeAlgEquiv k S A B)
    counit_comp := tensorBaseChange_counit_linear_square k S A B
    map_comp_comul := tensorBaseChange_comul_linear_square k S A B }

@[simp]
theorem tensorBaseChangeBialgEquiv_tmul (s : S) (a : A) (b : B) :
    tensorBaseChangeBialgEquiv k S A B (s ⊗ₜ[k] (a ⊗ₜ[k] b))
      = (s ⊗ₜ[k] a) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] b) := by
  exact tensorBaseChangeAlgEquiv_tmul k S A B s a b

end TensorBaseChangeBialgebra

section TensorCongr

variable {S : Type u} [CommRing S]

/-- Congruence for tensor products of bialgebras over a fixed base. -/
noncomputable def tensorBialgEquivCongr {A A' B B' : Type u} [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [Bialgebra S A] [Bialgebra S A'] [Bialgebra S B]
    [Bialgebra S B'] (e : A ≃ₐc[S] A') (f : B ≃ₐc[S] B') :
    (A ⊗[S] B) ≃ₐc[S] (A' ⊗[S] B') :=
  BialgEquiv.ofBijective
    (Bialgebra.TensorProduct.map e.toBialgHom f.toBialgHom)
    (by
      have hcoe : ⇑(Bialgebra.TensorProduct.map e.toBialgHom f.toBialgHom)
          = ⇑(Algebra.TensorProduct.congr (e : A ≃ₐ[S] A') (f : B ≃ₐ[S] B')) := rfl
      rw [hcoe]
      exact (Algebra.TensorProduct.congr (e : A ≃ₐ[S] A') (f : B ≃ₐ[S] B')).bijective)

@[simp]
theorem tensorBialgEquivCongr_tmul {A A' B B' : Type u} [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [Bialgebra S A] [Bialgebra S A'] [Bialgebra S B]
    [Bialgebra S B'] (e : A ≃ₐc[S] A') (f : B ≃ₐc[S] B') (a : A) (b : B) :
    tensorBialgEquivCongr e f (a ⊗ₜ[S] b) = e a ⊗ₜ[S] f b := rfl

end TensorCongr

section SplitTorusBaseChange

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]

/-- **Base change of a split torus.**  The base change of `𝔾ₘ^r` over `k` is
`𝔾ₘ^r` over `S`: the comparison is built by induction on the rank from the
multiplicative-group comparison and the comparison for products. -/
noncomputable def splitTorusBaseChangeEquiv : (r : ℕ) →
    ((splitTorus k r).baseChange S).Coord ≃ₐc[S] (splitTorus S r).Coord
  | 0 => Bialgebra.TensorProduct.rid k S S
  | r + 1 =>
      (tensorBaseChangeBialgEquiv k S (LaurentPolynomial k)
          (splitTorus k r).Coord).trans
        (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv k S)
          (splitTorusBaseChangeEquiv r))

/-- **The base change of a split torus is weakly (root-generation) reductive**
(`IsReductive`, not SGA 3 reductivity; see `IsSplitReductiveSGA3`).  This is the split
torus case of the open ascent statement
`VasiuICM.OpenSplitReductive.isReductive_baseChange`; the split reductive datum
used is the one of the split torus over `S`, transported along the constructed
comparison, so no ascent of the generation clause is assumed. -/
theorem splitTorus_baseChange_isReductive (r : ℕ) :
    AffineGroupHopf.IsReductive ((splitTorus k r).baseChange S) :=
  (splitTorus_isReductive S r).transport (splitTorusBaseChangeEquiv k S r).symm

/-- The base change of `𝔾ₘ` is weakly (root-generation) reductive
(`IsReductive`). -/
theorem multiplicativeGroup_baseChange_isReductive :
    AffineGroupHopf.IsReductive
      ((AffineGroupHopf.multiplicativeGroup k).baseChange S) :=
  (multiplicativeGroup_isReductive S).transport
    (multiplicativeGroupBaseChangeEquiv k S).symm

/-- The base change of the trivial group is weakly (root-generation)
reductive (`IsReductive`). -/
theorem trivial_baseChange_isReductive :
    AffineGroupHopf.IsReductive ((AffineGroupHopf.trivial k).baseChange S) :=
  splitTorus_baseChange_isReductive k S 0

end SplitTorusBaseChange

section AdditiveGroup

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]

/-- Two `S`-algebra maps out of the base change of a polynomial algebra agree
as soon as they agree on the base-changed coordinate `1 ⊗ X`. -/
theorem baseChange_polynomial_algHom_ext {B : Type*} [Semiring B] [Algebra S B]
    {f g : (S ⊗[k] Polynomial k) →ₐ[S] B}
    (h : f ((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k))
      = g ((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k))) : f = g := by
  refine baseChange_algHom_ext (fun a => ?_)
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
  | monomial n c =>
      have hmon : ((1 : S) ⊗ₜ[k] (Polynomial.monomial n c : Polynomial k))
          = (algebraMap k S c) •
            (((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k)) ^ n) := by
        rw [Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, map_smul, map_smul, map_pow, map_pow, h]

/-- The `S`-algebra comparison `S ⊗[k] k[X] ≅ S[X]`. -/
noncomputable def polynomialBaseChangeAlgEquiv :
    S ⊗[k] Polynomial k ≃ₐ[S] Polynomial S :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
      (Polynomial.toFinsuppIsoAlg k)).trans
    ((AddMonoidAlgebra.scalarTensorEquiv k (M := ℕ) S).trans
      (Polynomial.toFinsuppIsoAlg S).symm)

@[simp]
theorem polynomialBaseChangeAlgEquiv_one_tmul_X :
    polynomialBaseChangeAlgEquiv k S ((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k))
      = Polynomial.X := by
  show (Polynomial.toFinsuppIsoAlg S).symm
      ((AddMonoidAlgebra.scalarTensorEquiv k (M := ℕ) S)
        ((1 : S) ⊗ₜ[k] (Polynomial.toFinsuppIsoAlg k) Polynomial.X)) = _
  rw [show (Polynomial.toFinsuppIsoAlg k) (Polynomial.X : Polynomial k)
        = AddMonoidAlgebra.single 1 (1 : k) from rfl,
    AddMonoidAlgebra.scalarTensorEquiv_tmul, one_smul,
    show (AddMonoidAlgebra.mapAlgHom ℕ (Algebra.ofId k S))
        (AddMonoidAlgebra.single 1 (1 : k)) = AddMonoidAlgebra.single 1 (1 : S) from
      mapRangeRingHom_single_one k S ℕ 1]
  rfl

/-- A primitive element stays primitive after base change. -/
theorem comul_one_tmul_primitive (A : Type u) [CommRing A] [Bialgebra k A] {x : A}
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] x) :
    Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[k] x : S ⊗[k] A)
      = ((1 : S) ⊗ₜ[k] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] (1 : A))
        + ((1 : S) ⊗ₜ[k] (1 : A)) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] x) := by
  simp only [comul_tmul, CommSemiring.comul_apply, hx, TensorProduct.tmul_add, map_add,
    AlgebraTensorModule.tensorTensorTensorComm_tmul]

/-- An element killed by the counit stays killed after base change. -/
theorem counit_one_tmul_eq_zero (A : Type u) [CommRing A] [Bialgebra k A] {x : A}
    (hx : Coalgebra.counit (R := k) x = 0) :
    Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[k] x : S ⊗[k] A) = 0 := by
  simp [hx]

/-- The comultiplication of the coordinate `X` of `𝔾ₐ` over any base. -/
theorem additiveGroup_comul_X :
    Coalgebra.comul (R := k) (A := (AdditiveGroupCoordinate.affineGroup k).Coord)
        Polynomial.X
      = Polynomial.X ⊗ₜ[k] (1 : Polynomial k) + (1 : Polynomial k) ⊗ₜ[k] Polynomial.X := by
  show AdditiveGroupCoordinate.comulAlgHom k Polynomial.X = _
  simp

/-- The counit of the coordinate `X` of `𝔾ₐ` over any base. -/
theorem additiveGroup_counit_X :
    Coalgebra.counit (R := k) (A := (AdditiveGroupCoordinate.affineGroup k).Coord)
        Polynomial.X = 0 := by
  show AdditiveGroupCoordinate.counitAlgHom k Polynomial.X = 0
  simp

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
/-- **Base change of the additive group.**  The coordinate algebra of the base
change of `𝔾ₐ` is the polynomial algebra over `S`, with its primitive
comultiplication. -/
noncomputable def additiveGroupBaseChangeEquiv :
    ((AdditiveGroupCoordinate.affineGroup k).baseChange S).Coord ≃ₐc[S]
      (AdditiveGroupCoordinate.affineGroup S).Coord :=
  BialgEquiv.ofAlgEquiv (R := S)
    (A := ((AdditiveGroupCoordinate.affineGroup k).baseChange S).Coord)
    (B := (AdditiveGroupCoordinate.affineGroup S).Coord)
    (polynomialBaseChangeAlgEquiv k S)
    (by
      refine baseChange_polynomial_algHom_ext (B := S) k S ?_
      have h1 : Coalgebra.counit (R := S)
          (A := (AdditiveGroupCoordinate.affineGroup S).Coord)
          ((polynomialBaseChangeAlgEquiv k S)
            ((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k))) = 0 := by
        rw [polynomialBaseChangeAlgEquiv_one_tmul_X k S]
        exact additiveGroup_counit_X S
      have h2 : Coalgebra.counit (R := S)
          (A := S ⊗[k] (AdditiveGroupCoordinate.affineGroup k).Coord)
          ((1 : S) ⊗ₜ[k]
            (Polynomial.X : (AdditiveGroupCoordinate.affineGroup k).Coord)) = 0 :=
        counit_one_tmul_eq_zero k S _ (additiveGroup_counit_X k)
      exact h1.trans h2.symm)
    (by
      refine baseChange_polynomial_algHom_ext
        (B := (AdditiveGroupCoordinate.affineGroup S).Coord ⊗[S]
          (AdditiveGroupCoordinate.affineGroup S).Coord) k S ?_
      have h1 : (Algebra.TensorProduct.map ((polynomialBaseChangeAlgEquiv k S).toAlgHom)
            ((polynomialBaseChangeAlgEquiv k S).toAlgHom))
          (Coalgebra.comul (R := S)
            (A := S ⊗[k] (AdditiveGroupCoordinate.affineGroup k).Coord)
            ((1 : S) ⊗ₜ[k]
              (Polynomial.X : (AdditiveGroupCoordinate.affineGroup k).Coord)))
          = Polynomial.X ⊗ₜ[S] (1 : Polynomial S)
            + (1 : Polynomial S) ⊗ₜ[S] Polynomial.X := by
        -- Mathlib v4.34: instance search for this ring structure loops, so give it directly.
        letI : NonUnitalNonAssocSemiring (S ⊗[k] Polynomial k) :=
          Algebra.TensorProduct.instNonUnitalNonAssocSemiring
        rw [comul_one_tmul_primitive k S _ (additiveGroup_comul_X k)]
        erw [map_add]
        erw [
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          show ((polynomialBaseChangeAlgEquiv k S).toAlgHom)
              ((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k)) = Polynomial.X from
            polynomialBaseChangeAlgEquiv_one_tmul_X k S,
          show ((polynomialBaseChangeAlgEquiv k S).toAlgHom)
              ((1 : S) ⊗ₜ[k] (1 : Polynomial k)) = 1 from map_one _]
      have h2 : Coalgebra.comul (R := S)
          (A := (AdditiveGroupCoordinate.affineGroup S).Coord)
          ((polynomialBaseChangeAlgEquiv k S)
            ((1 : S) ⊗ₜ[k] (Polynomial.X : Polynomial k)))
          = Polynomial.X ⊗ₜ[S] (1 : Polynomial S)
            + (1 : Polynomial S) ⊗ₜ[S] Polynomial.X := by
        rw [polynomialBaseChangeAlgEquiv_one_tmul_X k S]
        exact additiveGroup_comul_X S
      exact h1.trans h2.symm)

/-- The base-changed additive group has the polynomial coordinate algebra over
`S`; in particular `𝔾ₐ` is stable under base change. -/
theorem additiveGroupBaseChangeEquiv_one_tmul_X :
    additiveGroupBaseChangeEquiv k S
        ((1 : S) ⊗ₜ[k] (Polynomial.X : (AdditiveGroupCoordinate.affineGroup k).Coord))
      = Polynomial.X :=
  polynomialBaseChangeAlgEquiv_one_tmul_X k S

end AdditiveGroup

end VasiuICM

#print axioms VasiuICM.tensorBaseChange_comul_left
#print axioms VasiuICM.tensorBaseChange_comul_right
#print axioms VasiuICM.tensorBaseChangeBialgEquiv
#print axioms VasiuICM.splitTorusBaseChangeEquiv
