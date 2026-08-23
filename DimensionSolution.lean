/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CompositionAlgebras.Composition.Hurwitz

/-!
# Solution: Hurwitz's theorem, dimension form

A **Euclidean composition algebra** over `ℝ` is a real vector space `C` carrying a unital,
not necessarily associative or commutative, `ℝ`-bilinear product, together with a symmetric
positive-definite bilinear form `B` whose quadratic form `N x = B x x` is *multiplicative*:
`N (x y) = N x · N y`.  Equivalently: a positive-definite quadratic form on a real vector
space that admits a unital bilinear composition.

**Hurwitz's theorem (1898)** says such an algebra can only exist in dimension `1`, `2`, `4`
or `8`.  That is the theorem stated below.

Everything the statement mentions is defined in this file from Mathlib primitives: the class
`CompositionAlgebra` with its four fields, and Mathlib's `Module.finrank`.  Three of the four
dimensions are exhibited here too — `ℝ`, `ℂ` and `ℍ` — so the statement is not vacuous; the
fourth witness, the octonions, is a longer construction and is not repeated in this file.

**What this is not.** This is the *dimension* bound, not the classification. That every such
algebra is isomorphic to `ℝ`, `ℂ`, `ℍ` or `𝕆` — not merely that it has one of their
dimensions — is a strictly stronger statement, registered separately as
`HurwitzClassification.hurwitz_classification`.

**On `[Nontrivial C]`.** The zero algebra satisfies every other hypothesis vacuously and has
dimension `0`, so nontriviality is genuinely needed and is not bookkeeping. It is exactly the
statement `(1 : C) ≠ 0`.

This file repeats the definitions of `DimensionChallenge.lean` verbatim and discharges the
theorem from `CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight` of the accompanying
development.  The two classes have the same four fields, so the bridge is one anonymous
constructor.
-/

open scoped Quaternion

noncomputable section

universe u

namespace HurwitzDimension

/-- A **Euclidean composition algebra**: a unital, `ℝ`-bilinear, not necessarily associative
or commutative product together with a symmetric positive-definite bilinear form whose
quadratic form is multiplicative.

The ambient hypotheses `[NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
[SMulCommClass ℝ C C]` say exactly: a unital ring with `ℝ`-bilinear multiplication, with
**no associativity and no commutativity**.  Mathlib's `Algebra ℝ C` is not usable here — it
presupposes associativity, which is the hypothesis Hurwitz's theorem must not have.

The form is carried as a symmetric bilinear map rather than as a `QuadraticForm`; over `ℝ`
the two are interchangeable.  There are four fields and no more, so nothing is smuggled into
the class and out of the theorem below. -/
class CompositionAlgebra (C : Type u) [instRing : NonAssocRing C] [instMod : Module ℝ C]
    [instTower : IsScalarTower ℝ C C] [instSMulComm : SMulCommClass ℝ C C] where
  /-- The defining bilinear form. -/
  B : C →ₗ[ℝ] C →ₗ[ℝ] ℝ
  /-- The form is symmetric. -/
  B_symm : ∀ x y, B x y = B y x
  /-- The form is positive definite. -/
  B_pos : ∀ x : C, x ≠ 0 → 0 < B x x
  /-- The **composition law**: the associated quadratic form is multiplicative. -/
  B_comp : ∀ x y : C, B (x * y) (x * y) = B x x * B y y

/-! ### The class is not vacuous

Three witnesses, at dimensions `1`, `2` and `4`.  A theorem quantified over an empty class is
vacuously true, so these are part of what makes the statement below content-bearing.  The
fourth witness, the octonions at dimension `8`, is a longer construction and is not repeated
here; it is `Octonion.instCompositionAlgebra` of the accompanying development. -/

/-- `ℝ` is a Euclidean composition algebra with `N x = x²`. -/
instance Real.instCompositionAlgebra : CompositionAlgebra ℝ where
  B := LinearMap.mul ℝ ℝ
  B_symm x y := by simp only [LinearMap.mul_apply']; ring
  B_pos x hx := by simp only [LinearMap.mul_apply']; exact mul_self_pos.mpr hx
  B_comp x y := by simp only [LinearMap.mul_apply']; ring

/-- The real inner product on `ℂ`. -/
def Complex.ipBilin : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.re * y.re + x.im * y.im)
    (by intro x y z; simp only [Complex.add_re, Complex.add_im]; ring)
    (by intro c x y; simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]; ring)
    (by intro x y z; simp only [Complex.add_re, Complex.add_im]; ring)
    (by intro c x y; simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]; ring)

@[simp] theorem Complex.ipBilin_apply (x y : ℂ) :
    Complex.ipBilin x y = x.re * y.re + x.im * y.im := rfl

/-- `ℂ` is a Euclidean composition algebra with `N z = |z|²`; the composition law is the
Diophantus two-square identity. -/
instance Complex.instCompositionAlgebra : CompositionAlgebra ℂ where
  B := Complex.ipBilin
  B_symm x y := by simp only [Complex.ipBilin_apply]; ring
  B_pos x hx := by
    have h : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
    simpa [Complex.normSq_apply] using h
  B_comp x y := by
    simp only [Complex.ipBilin_apply, Complex.mul_re, Complex.mul_im]; ring

/-! `ℍ` carries its own componentwise `SMul ℝ ℍ[ℝ]`, which shadows `Algebra.toSMul`, so
`IsScalarTower.right` and `Algebra.to_smulCommClass` do not apply and the two bilinearity
classes are proved against the componentwise action. -/

instance Quaternion.instIsScalarTowerSelf : IsScalarTower ℝ ℍ[ℝ] ℍ[ℝ] where
  smul_assoc r x y := by
    ext <;>
      simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, smul_eq_mul] <;> ring

instance Quaternion.instSMulCommClassSelf : SMulCommClass ℝ ℍ[ℝ] ℍ[ℝ] where
  smul_comm r x y := by
    ext <;>
      simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, smul_eq_mul] <;> ring

/-- The real inner product on `ℍ`. -/
def Quaternion.ipBilin : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK)
    (by intro x y z; simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add]; ring)
    (by intro c x y; simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, smul_eq_mul]; ring)
    (by intro x y z; simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add]; ring)
    (by intro c x y; simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, smul_eq_mul]; ring)

@[simp] theorem Quaternion.ipBilin_apply (x y : ℍ[ℝ]) :
    Quaternion.ipBilin x y = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK := rfl

theorem Quaternion.ipBilin_self (x : ℍ[ℝ]) : Quaternion.ipBilin x x = Quaternion.normSq x := by
  rw [Quaternion.normSq_def']
  simp only [Quaternion.ipBilin_apply]
  ring

/-- `ℍ` is a Euclidean composition algebra; the composition law is Euler's four-square
identity, which Mathlib supplies as multiplicativity of `Quaternion.normSq`. -/
instance Quaternion.instCompositionAlgebra : CompositionAlgebra ℍ[ℝ] where
  B := Quaternion.ipBilin
  B_symm x y := by simp only [Quaternion.ipBilin_apply]; ring
  B_pos x hx := by
    rw [Quaternion.ipBilin_self]
    exact lt_of_le_of_ne (Quaternion.normSq_nonneg) (Ne.symm ((Quaternion.normSq_ne_zero).mpr hx))
  B_comp x y := by
    rw [Quaternion.ipBilin_self, Quaternion.ipBilin_self, Quaternion.ipBilin_self]
    exact map_mul Quaternion.normSq x y

theorem Real.finrank_comp : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ

theorem Complex.finrank_comp : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex

theorem Quaternion.finrank_comp : Module.finrank ℝ ℍ[ℝ] = 4 := Quaternion.finrank_eq_four

/-- The library's class, from this file's copy. The two have the same four fields, so this is
a field-by-field repackaging and nothing is proved here. -/
instance toLibrary {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [inst : CompositionAlgebra C] : _root_.CompositionAlgebra C where
  B := inst.B
  B_symm := inst.B_symm
  B_pos := inst.B_pos
  B_comp := inst.B_comp

/-- **Hurwitz's theorem (dimension form).** A finite-dimensional Euclidean composition
algebra over `ℝ` has real dimension `1`, `2`, `4` or `8`.

No associativity, no commutativity, and no division hypothesis is assumed: the four class
fields above are the whole input. `ℝ`, `ℂ` and `ℍ` above attain the first three values and
the octonions attain the fourth, so none of the four can be dropped. -/
theorem finrank_eq_one_or_two_or_four_or_eight
    {C : Type u} [instRing : NonAssocRing C] [instMod : Module ℝ C]
    [instTower : IsScalarTower ℝ C C] [instSMulComm : SMulCommClass ℝ C C]
    [instCA : CompositionAlgebra C] [instNT : Nontrivial C] [instFD : FiniteDimensional ℝ C] :
    Module.finrank ℝ C = 1 ∨ Module.finrank ℝ C = 2 ∨ Module.finrank ℝ C = 4 ∨
      Module.finrank ℝ C = 8 :=
  _root_.CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight

end HurwitzDimension
