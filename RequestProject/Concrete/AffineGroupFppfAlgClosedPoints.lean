import RequestProject.Concrete.AffineGroupMorphismProperties
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Algebraically closed points of an fppf quotient

An fppf-surjective morphism of represented affine groups is surjective on
points over an algebraically closed field.  The proof is coordinate-algebraic:
faithful flatness supplies a prime over the kernel of the target point, a
maximal ideal above it gives a residue field, and Zariski's lemma makes that
residue field algebraic over the base.  Algebraic closedness then returns the
lift to the original field.
-/

namespace VasiuICM
namespace AffineGroupHopf.Hom

/-- An fppf-surjective morphism of represented affine groups is surjective on
points over every algebraically closed base field. -/
theorem IsFppfSurjective.pointsMap_surjective_of_isAlgClosed
    {K : Type} [Field K] [IsAlgClosed K]
    {G H : AffineGroupHopf K}
    (phi : AffineGroupHopf.Hom G H)
    (hphi : phi.IsFppfSurjective) :
    Function.Surjective (AffineGroupHopf.Hom.pointsMap (A := K) phi) := by
  intro y
  let A := H.Coord
  let B := G.Coord
  let f : A →ₐ[K] B := phi
  let m : Ideal A := RingHom.ker y.toAlgHom.toRingHom
  have hySurjective : Function.Surjective y.toAlgHom := by
    intro z
    refine ⟨algebraMap K A z, ?_⟩
    exact y.toAlgHom.commutes z
  have hm : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective y.toAlgHom.toRingHom hySurjective

  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Module.FaithfullyFlat A B := hphi.1
  obtain ⟨P, hP, hPover⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := B) m
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  have hm_le_comap : m ≤ Ideal.comap f.toRingHom M := by
    intro a ha
    have hfaP : f a ∈ P := by
      change a ∈ P.under A
      rw [← hPover.over]
      exact ha
    exact hPM hfaP
  have hcomap_ne_top : Ideal.comap f.toRingHom M ≠ ⊤ := by
    intro htop
    have hOneComap : (1 : A) ∈ Ideal.comap f.toRingHom M := by
      rw [htop]
      exact Submodule.mem_top
    have hOne : (1 : B) ∈ M := by
      simpa using! hOneComap
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr hOne)
  have hcomap : Ideal.comap f.toRingHom M = m :=
    (hm.eq_of_le hcomap_ne_top hm_le_comap).symm

  letI : M.IsMaximal := hM
  letI : Field (B ⧸ M) := Ideal.Quotient.field M
  let L := B ⧸ M
  let q : B →ₐ[K] L := Ideal.Quotient.mkₐ K M
  letI : Algebra.FiniteType K L := by infer_instance
  letI : Module.Finite K L :=
    finite_of_finite_type_of_isJacobsonRing K L
  letI : Algebra.IsAlgebraic K L := Algebra.IsIntegral.isAlgebraic
  let ell : L →ₐ[K] K := IsAlgClosed.lift
  let xAlg : B →ₐ[K] K := ell.comp q
  let x : G.Points K := AffineGroupHopf.Points.ofAlgHom xAlg
  refine ⟨x, ?_⟩
  apply AffineGroupHopf.Points.ext
  intro a
  change xAlg (f a) = y a
  have hd : a - algebraMap K A (y a) ∈ m := by
    change y.toAlgHom (a - algebraMap K A (y a)) = 0
    have hycomm : y.toAlgHom (algebraMap K A (y a)) = y a := by
      calc
        y.toAlgHom (algebraMap K A (y a)) = algebraMap K K (y a) :=
          y.toAlgHom.commutes (y a)
        _ = y a := by rfl
    rw [map_sub, hycomm]
    change y a - y a = 0
    exact sub_self _
  have hfd : f (a - algebraMap K A (y a)) ∈ M := by
    have : a - algebraMap K A (y a) ∈ Ideal.comap f.toRingHom M := by
      rw [hcomap]
      exact hd
    exact this
  have hq : q (f a) = algebraMap K L (y a) := by
    rw [← sub_eq_zero]
    have hcalc :
        q (f (a - algebraMap K A (y a))) =
          q (f a) - algebraMap K L (y a) := by
      rw [map_sub, f.commutes, map_sub, q.commutes]
    rw [← hcalc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfd
  change ell (q (f a)) = y a
  rw [hq]
  simpa using! ell.commutes (y a)

end AffineGroupHopf.Hom
end VasiuICM
