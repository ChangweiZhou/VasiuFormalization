import RequestProject.Crystalline.IntrinsicDrinfeldBasis
import RequestProject.Crystalline.DrinfeldIndexArithmetic
import RequestProject.Reuse.AnthropicDrinfeldBasisKernel
import Mathlib.Data.ZMod.Basic

/-! # Arithmetic of the actual Drinfeld basis sections

The represented point group is the existing hom-group in `Over`; the donor
linear combinations are identified with its powers. Torsion of the generators
is deduced from the literal graph-product ideal equality.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

/-- Evaluation of the actual multiplication morphism on the existing point group. -/
theorem over_section_pow_left (P : Over.mk t ⟶ G.overObj) (n : ℕ) :
    (P ^ n).left = P.left ≫ G.mulByN n := by
  have h := MonObj.comp_pow (𝟙 G.overObj) n P
  simpa only [Category.comp_id, Over.comp_left] using!
    (congrArg (fun q : Over.mk t ⟶ G.overObj => q.left) h).symm

theorem section_pow_left (P : SchemeHomOver t G.hom) (n : ℕ) :
    ((schemeHomOverToOverHom P) ^ n).left = P.1 ≫ G.mulByN n :=
  G.over_section_pow_left t (schemeHomOverToOverHom P) n

theorem section_pow_eq_one_iff (P : SchemeHomOver t G.hom) (n : ℕ) :
    (schemeHomOverToOverHom P) ^ n = 1 ↔ P.1 ≫ G.mulByN n = t ≫ G.one := by
  constructor
  · intro h
    have h' := congrArg (fun q : Over.mk t ⟶ G.overObj => q.left) h
    simpa only [G.section_pow_left, G.one_over_left] using! h'
  · intro h
    apply Over.OverMorphism.ext
    simpa only [G.section_pow_left, G.one_over_left] using! h

/-- No new point-group structure is needed to interpret the donor combinations. -/
theorem toAnthropicRelativeGroupLaw_linComb (P Q : SchemeHomOver t G.hom) (a b : ℕ) :
    schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b) =
      (schemeHomOverToOverHom P) ^ a * (schemeHomOverToOverHom Q) ^ b := by
  change schemeHomOverToOverHom (overHomToSchemeHomOver
    (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t a P) *
      schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t b Q))) = _
  rw [schemeHomOverToOverHom_overHomToSchemeHomOver,
    G.toAnthropicRelativeGroupLaw_nsmul, G.toAnthropicRelativeGroupLaw_nsmul]

theorem toAnthropicRelativeGroupLaw_linComb_add (P Q : SchemeHomOver t G.hom)
    (a b c d : ℕ) :
    G.toAnthropicRelativeGroupLaw.linCombOver t P Q (a + c) (b + d) =
      G.toAnthropicRelativeGroupLaw.mul t
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b)
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q c d) := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom
    (overHomToSchemeHomOver (schemeHomOverToOverHom _ * schemeHomOverToOverHom _))
  rw [schemeHomOverToOverHom_overHomToSchemeHomOver]
  simp only [G.toAnthropicRelativeGroupLaw_linComb, pow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem toAnthropicRelativeGroupLaw_linComb_nsmul (P Q : SchemeHomOver t G.hom)
    (a b k : ℕ) :
    G.toAnthropicRelativeGroupLaw.nsmul t k
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b) =
      G.toAnthropicRelativeGroupLaw.linCombOver t P Q (a * k) (b * k) := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [G.toAnthropicRelativeGroupLaw_nsmul,
    G.toAnthropicRelativeGroupLaw_linComb, mul_pow, pow_mul]

theorem toAnthropicRelativeGroupLaw_linComb_mod (P Q : SchemeHomOver t G.hom)
    {n : ℕ} (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) (a b : ℕ) :
    G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b =
      G.toAnthropicRelativeGroupLaw.linCombOver t P Q (a % n) (b % n) := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [G.toAnthropicRelativeGroupLaw_linComb]
  rw [pow_eq_pow_mod a hP, pow_eq_pow_mod b hQ]

/-- Scaling both generators is the actual index-scaling operation used by level forgetting. -/
theorem toAnthropicRelativeGroupLaw_linComb_scaled (P Q : SchemeHomOver t G.hom)
    (d a b : ℕ) :
    G.toAnthropicRelativeGroupLaw.linCombOver t
        (G.toAnthropicRelativeGroupLaw.nsmul t d P)
        (G.toAnthropicRelativeGroupLaw.nsmul t d Q) a b =
      G.toAnthropicRelativeGroupLaw.linCombOver t P Q (d * a) (d * b) := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [G.toAnthropicRelativeGroupLaw_linComb,
    G.toAnthropicRelativeGroupLaw_nsmul, pow_mul]

/-- Every indexed combination of a genuine basis factors through actual torsion. -/
theorem IsDrinfeldBasisOver.basisTuple_mulByN_eq [IsSeparated G.hom]
    {n : ℕ} {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q)
    (i : Fin (n * n)) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i ≫ G.mulByN n = t ≫ G.one := by
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have hle : (G.torsionIncl n).ker.comap (pullback.fst G.hom t) ≤
      (graphOver G.hom (a i) (ha i)).ker := by
    change G.torsionIdealOver n t ≤ _
    rw [← (G.isDrinfeldBasisOver_iff n t P Q).mp h]
    exact AnthropicBasisKernelAux.prodKerGraph_le G.hom a ha i
  obtain ⟨p, hp⟩ := AnthropicBasisKernelAux.exists_comp_eq_of_comap_le_ker_graphOver
    G.hom (G.torsionIncl n) (a i) (ha i) hle
  have hpt : p ≫ G.torsionStruct n = t := by
    rw [← G.torsionIncl_comp_hom, ← Category.assoc, hp]
    exact ha i
  change a i ≫ G.mulByN n = _
  rw [← hp, Category.assoc, G.torsionIncl_comp_mulByN, ← Category.assoc, hpt]

/-- The actual basis condition, without an added torsion assumption, kills both generators. -/
theorem IsDrinfeldBasisOver.generators_pow_eq_one [IsSeparated G.hom]
    {n : ℕ} (hn : 2 ≤ n) {P Q : SchemeHomOver t G.hom}
    (h : G.IsDrinfeldBasisOver n t P Q) :
    (schemeHomOverToOverHom P) ^ n = 1 ∧ (schemeHomOverToOverHom Q) ^ n = 1 := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hnn : n < n * n := by nlinarith
  have h1nn : 1 < n * n := lt_trans hn1 hnn
  have hP := IsDrinfeldBasisOver.basisTuple_mulByN_eq G t h ⟨n, hnn⟩
  have hQ := IsDrinfeldBasisOver.basisTuple_mulByN_eq G t h ⟨1, h1nn⟩
  simp only [RelativeGroupLaw.basisTupleOver, RelativeGroupLaw.linCombOver,
    Nat.div_self hn0, Nat.mod_self, Nat.div_eq_of_lt hn1, Nat.mod_eq_of_lt hn1,
    RelativeGroupLaw.nsmul_one_apply, RelativeGroupLaw.nsmul_zero,
    RelativeGroupLaw.mul_one, RelativeGroupLaw.one_mul] at hP hQ
  exact ⟨(G.section_pow_eq_one_iff t P n).mpr hP,
    (G.section_pow_eq_one_iff t Q n).mpr hQ⟩

/-- The finite constant index group maps to actual represented sections. -/
def drinfeldIndexHom {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) :
    Multiplicative (ZMod n × ZMod n) →* (Over.mk t ⟶ G.overObj) where
  toFun z := (schemeHomOverToOverHom P) ^ z.toAdd.1.val *
    (schemeHomOverToOverHom Q) ^ z.toAdd.2.val
  map_one' := by simp
  map_mul' z w := by
    change _ ^ (z.toAdd.1 + w.toAdd.1).val * _ ^ (z.toAdd.2 + w.toAdd.2).val = _
    rw [ZMod.val_add, ZMod.val_add, ← pow_eq_pow_mod _ hP, ← pow_eq_pow_mod _ hQ]
    simp only [pow_add]
    exact mul_mul_mul_comm _ _ _ _

@[simp] theorem drinfeldIndexHom_apply {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver t G.hom) (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) (z : ZMod n × ZMod n) :
    G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd z) =
      schemeHomOverToOverHom
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q z.1.val z.2.val) :=
  (G.toAnthropicRelativeGroupLaw_linComb t P Q z.1.val z.2.val).symm

/-- The homomorphism uses exactly the sections in the checked geometric splitting. -/
theorem drinfeldIndexHom_left {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver t G.hom) (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) (z : ZMod n × ZMod n) :
    (G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd z)).left =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
        (DrinfeldIndex.pairEquiv z) := by
  rw [drinfeldIndexHom_apply]
  simp only [schemeHomOverToOverHom_left, RelativeGroupLaw.basisTupleOver,
    DrinfeldIndex.pairEquiv_val_div, DrinfeldIndex.pairEquiv_val_mod]

/-- The zero modular index is the actual identity section. -/
theorem basisTuple_zero_index {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver t G.hom) (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
        (DrinfeldIndex.pairEquiv (0 : ZMod n × ZMod n)) = t ≫ G.one := by
  have h := congrArg (fun q : Over.mk t ⟶ G.overObj => q.left)
    (G.drinfeldIndexHom t P Q hP hQ).map_one
  change (G.drinfeldIndexHom t P Q hP hQ
      (Multiplicative.ofAdd (0 : ZMod n × ZMod n))).left = _ at h
  rw [G.drinfeldIndexHom_left] at h
  exact h

/-- Multiplication acts on the literal indexed sections by modular index multiplication. -/
theorem basisTuple_mulByN_index {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver t G.hom) (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) (z : ZMod n × ZMod n) (k : ℕ) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
        (DrinfeldIndex.pairEquiv z) ≫ G.mulByN k =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
        (DrinfeldIndex.pairEquiv (k • z)) := by
  have h := congrArg (fun q : Over.mk t ⟶ G.overObj => q.left)
    ((G.drinfeldIndexHom t P Q hP hQ).map_pow (Multiplicative.ofAdd z) k)
  change (G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd (k • z))).left =
    (G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd z) ^ k).left at h
  rw [G.over_section_pow_left, G.drinfeldIndexHom_left, G.drinfeldIndexHom_left] at h
  exact h.symm

/-- The index inclusion evaluates to the combinations of the scaled generators. -/
theorem drinfeldIndexHom_lower_left {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m ∣ n) (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) (z : ZMod m × ZMod m) :
    (G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd
      (DrinfeldIndex.lower z.1, DrinfeldIndex.lower z.2))).left =
      (G.toAnthropicRelativeGroupLaw.linCombOver t
        (G.toAnthropicRelativeGroupLaw.nsmul t (n / m) P)
        (G.toAnthropicRelativeGroupLaw.nsmul t (n / m) Q) z.1.val z.2.val).1 := by
  rw [drinfeldIndexHom_apply]
  simp only [schemeHomOverToOverHom_left, DrinfeldIndex.lower_val hmn,
    G.toAnthropicRelativeGroupLaw_linComb_scaled]

end VasiuICM.CommGroupSchemeOver
