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
import Mathlib.Tactic.NormNum
import CompositionAlgebras.Composition.Classification

/-!
# Solution: Hurwitz's theorem, the classification

A **Euclidean composition algebra** over `ℝ` is a real vector space `C` carrying a unital,
not necessarily associative or commutative, `ℝ`-bilinear product, together with a symmetric
positive-definite bilinear form `B` whose quadratic form `N x = B x x` is *multiplicative*:
`N (x y) = N x · N y`.

**Hurwitz's theorem (1898)**: there are exactly four of them, `ℝ`, `ℂ`, `ℍ` and `𝕆`.

That is the theorem stated below.  It is the *classification*, not the dimension bound: the
conclusion is an isomorphism onto a named algebra, not a statement about `finrank`.  The
dimension form — that `finrank ℝ C ∈ {1, 2, 4, 8}` — is strictly weaker, and is registered
separately as `HurwitzDimension.finrank_eq_one_or_two_or_four_or_eight`.

## Reading this statement

Everything it mentions is defined in this file from Mathlib primitives.

* the class `CompositionAlgebra`, with four fields and no more, so no hypothesis is hidden in
  the class and out of the theorem;
* `nf`, the norm form, and `IsCompIso`, an `ℝ`-linear equivalence preserving the unit, the
  product **and the norm form** — three fields, so the conclusion is an isomorphism of
  *normed* algebras and not merely of rings;
* all four targets as objects: `ℝ` and `ℂ` and `ℍ` over Mathlib's carriers, and `𝕆` as `Oct`,
  written out as `ℝ⁸` with the Fano multiplication table.  `Oct` is named `Oct` rather than
  `Octonion` only so that the solution file can name the library's type alongside this one.

Two things to check deliberately.

* **The four instances are built, not assumed.**  In particular `Oct.norm_multiplicative` is
  Degen's eight-square identity proved from the multiplication table, and it is what
  discharges the composition law for `𝕆`.  A theorem quantified over an empty class would be
  vacuously true, and these are what rules that out.
* **`[Nontrivial C]` is a real hypothesis.**  The zero algebra satisfies everything else
  vacuously and is isomorphic to none of the four.  It is exactly `(1 : C) ≠ 0`.

## References

* Hurwitz, *Über die Composition der quadratischen Formen von beliebig vielen Variablen*,
  Nachr. Ges. Wiss. Göttingen (1898) 309-316.
* Baez, *The Octonions*, Bull. Amer. Math. Soc. 39 (2002) 145-205, arXiv:math/0105155.

This file repeats the definitions of `HurwitzChallenge.lean` verbatim and discharges the
theorem from `CompositionAlgebra.hurwitz_classification` of the accompanying development.
Two bridges are needed: the two `CompositionAlgebra` classes have the same four fields, so
one is a field-by-field repackaging; and `Oct` and the library's `Octonion` are the same
structure with the same multiplication table, so the other is the coordinate-preserving
`octEquiv`, all of whose compatibilities hold by definitional unfolding.
-/

open scoped Quaternion

noncomputable section

universe u v

namespace HurwitzClassification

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

/-- The norm form `N x = B x x` of a composition algebra.  Positive definite by `B_pos`, and
multiplicative by `B_comp`. -/
def nf {C : Type u} [instRing : NonAssocRing C] [instMod : Module ℝ C]
    [instTower : IsScalarTower ℝ C C] [instSMulComm : SMulCommClass ℝ C C]
    [instCA : CompositionAlgebra C] (x : C) : ℝ := CompositionAlgebra.B x x

/-- An **isomorphism of composition algebras**: an `ℝ`-linear equivalence preserving the unit,
the product **and the norm form**.

The norm clause is carried rather than derived.  It makes the conclusion below strictly
stronger than the unit-and-product-only notion, and it is what says the two algebras agree as
*normed* algebras and not merely as rings. -/
structure IsCompIso {C : Type u} {D : Type v}
    [instRingC : NonAssocRing C] [instModC : Module ℝ C] [instTowerC : IsScalarTower ℝ C C]
    [instSMulCommC : SMulCommClass ℝ C C] [instCAC : CompositionAlgebra C]
    [instRingD : NonAssocRing D] [instModD : Module ℝ D] [instTowerD : IsScalarTower ℝ D D]
    [instSMulCommD : SMulCommClass ℝ D D] [instCAD : CompositionAlgebra D]
    (f : C ≃ₗ[ℝ] D) : Prop where
  /-- The unit is preserved. -/
  map_one : f 1 = 1
  /-- The product is preserved. -/
  map_mul : ∀ x y : C, f (x * y) = f x * f y
  /-- The norm form is preserved. -/
  map_nf : ∀ x : C, nf (f x) = nf x

/-! ### The four targets

`ℝ`, `ℂ`, `ℍ` and (below) `𝕆`, at dimensions `1`, `2`, `4` and `8`.  All four are built in
this file, because the statement "`C` is isomorphic to one of the four" is only meaningful
once the four are objects, and because a theorem quantified over an empty class would be
vacuously true. -/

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

/-! ## The octonions

`Oct` is `𝕆`, written out as `ℝ⁸` with the Fano multiplication table.  It is named `Oct`
rather than `Octonion` only so that the solution file can name the library's type alongside
this one without ambiguity. -/

/-- The **octonions**, as `ℝ⁸` with a named basis: `e₀ = 1` and `e₁, …, e₇` imaginary. -/
structure Oct where
  /-- The eight real components. -/
  coords : Fin 8 → ℝ

namespace Oct

instance instZero : Zero Oct := ⟨⟨fun _ => 0⟩⟩
instance instAdd : Add Oct := ⟨fun a b => ⟨fun i => a.coords i + b.coords i⟩⟩
instance instNeg : Neg Oct := ⟨fun a => ⟨fun i => -(a.coords i)⟩⟩
instance instSMul : SMul ℝ Oct := ⟨fun r a => ⟨fun i => r * a.coords i⟩⟩

@[ext]
theorem ext {a b : Oct} (h : ∀ i, a.coords i = b.coords i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

@[simp] lemma zero_coords (i : Fin 8) : (0 : Oct).coords i = 0 := rfl
@[simp] lemma add_coords (a b : Oct) (i : Fin 8) : (a + b).coords i = a.coords i + b.coords i := rfl
@[simp] lemma smul_coords (r : ℝ) (a : Oct) (i : Fin 8) : (r • a).coords i = r * a.coords i := rfl
@[simp] lemma neg_coords (a : Oct) (i : Fin 8) : (-a).coords i = -(a.coords i) := rfl

/-- The real unit `e₀ = (1, 0, 0, 0, 0, 0, 0, 0)`. -/
def one : Oct := ⟨fun i => if i = 0 then 1 else 0⟩

/-- **Octonionic multiplication**, from the Fano plane table (Baez convention).

Triples: `(1,2,4)`, `(2,3,5)`, `(3,4,6)`, `(4,5,7)`, `(5,6,1)`, `(6,7,2)`, `(7,1,3)`.  For
each `(i,j,k)`: `eᵢ eⱼ = e_k` and `eⱼ eᵢ = -e_k`.  `e₀` is a two-sided identity and
`eᵢ² = -e₀` for `i > 0`.  Extended bilinearly, which is what the eight formulas are. -/
def mul (a b : Oct) : Oct where
  coords k :=
    if k.val = 0 then a.coords 0 * b.coords 0 - a.coords 1 * b.coords 1 - a.coords 2 * b.coords 2 - a.coords 3 * b.coords 3 - a.coords 4 * b.coords 4 - a.coords 5 * b.coords 5 - a.coords 6 * b.coords 6 - a.coords 7 * b.coords 7
    else if k.val = 1 then a.coords 0 * b.coords 1 + a.coords 1 * b.coords 0 + a.coords 2 * b.coords 4 - a.coords 4 * b.coords 2 + a.coords 3 * b.coords 7 - a.coords 7 * b.coords 3 + a.coords 5 * b.coords 6 - a.coords 6 * b.coords 5
    else if k.val = 2 then a.coords 0 * b.coords 2 + a.coords 2 * b.coords 0 + a.coords 4 * b.coords 1 - a.coords 1 * b.coords 4 + a.coords 3 * b.coords 5 - a.coords 5 * b.coords 3 + a.coords 6 * b.coords 7 - a.coords 7 * b.coords 6
    else if k.val = 3 then a.coords 0 * b.coords 3 + a.coords 3 * b.coords 0 + a.coords 5 * b.coords 2 - a.coords 2 * b.coords 5 + a.coords 4 * b.coords 6 - a.coords 6 * b.coords 4 + a.coords 7 * b.coords 1 - a.coords 1 * b.coords 7
    else if k.val = 4 then a.coords 0 * b.coords 4 + a.coords 4 * b.coords 0 + a.coords 1 * b.coords 2 - a.coords 2 * b.coords 1 + a.coords 6 * b.coords 3 - a.coords 3 * b.coords 6 + a.coords 5 * b.coords 7 - a.coords 7 * b.coords 5
    else if k.val = 5 then a.coords 0 * b.coords 5 + a.coords 5 * b.coords 0 + a.coords 2 * b.coords 3 - a.coords 3 * b.coords 2 + a.coords 7 * b.coords 4 - a.coords 4 * b.coords 7 + a.coords 6 * b.coords 1 - a.coords 1 * b.coords 6
    else if k.val = 6 then a.coords 0 * b.coords 6 + a.coords 6 * b.coords 0 + a.coords 3 * b.coords 4 - a.coords 4 * b.coords 3 + a.coords 1 * b.coords 5 - a.coords 5 * b.coords 1 + a.coords 7 * b.coords 2 - a.coords 2 * b.coords 7
    else a.coords 0 * b.coords 7 + a.coords 7 * b.coords 0 + a.coords 4 * b.coords 5 - a.coords 5 * b.coords 4 + a.coords 2 * b.coords 6 - a.coords 6 * b.coords 2 + a.coords 1 * b.coords 3 - a.coords 3 * b.coords 1

instance instMul : Mul Oct where mul := mul

/-- The norm-squared, `N(a) = ∑ aᵢ²`. -/
def norm_sq (a : Oct) : ℝ := Finset.univ.sum fun i => (a.coords i) ^ 2

theorem mul_one' (a : Oct) : mul a one = a := by
  ext i; fin_cases i <;> simp [mul, one]

theorem one_mul' (a : Oct) : mul one a = a := by
  ext i; fin_cases i <;> simp [mul, one]

-- Eight-square identity (Degen), expanded component-wise.
set_option maxHeartbeats 800000 in
/-- **The norm is multiplicative**, `N(ab) = N(a) N(b)`: Degen's eight-square identity.  This
is the composition law for `𝕆`, and it is proved here from the multiplication table with no
reference to composition algebras. -/
theorem norm_multiplicative (a b : Oct) :
    norm_sq (mul a b) = norm_sq a * norm_sq b := by
  simp only [norm_sq, Fin.sum_univ_eight, mul, Fin.isValue, Fin.val_zero, Fin.val_one]
  norm_num; ring

set_option maxHeartbeats 800000 in
theorem mul_add' (a b c : Oct) : mul a (b + c) = mul a b + mul a c := by
  ext i; fin_cases i <;> simp [mul, add_coords, Fin.isValue] <;> ring

set_option maxHeartbeats 800000 in
theorem add_mul' (a b c : Oct) : mul (a + b) c = mul a c + mul b c := by
  ext i; fin_cases i <;> simp [mul, add_coords, Fin.isValue] <;> ring

set_option maxHeartbeats 800000 in
theorem smul_mul (r : ℝ) (a b : Oct) : mul (r • a) b = r • mul a b := by
  ext i; fin_cases i <;> simp [mul, smul_coords, Fin.isValue] <;> ring

set_option maxHeartbeats 800000 in
theorem mul_smul' (r : ℝ) (a b : Oct) : mul a (r • b) = r • mul a b := by
  ext i; fin_cases i <;> simp [mul, smul_coords, Fin.isValue] <;> ring

instance instAddCommGroup : AddCommGroup Oct where
  add := (· + ·)
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero := 0
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  neg := Neg.neg
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _

instance instModule : Module ℝ Oct where
  smul := (· • ·)
  one_smul a := by ext i; exact one_mul _
  mul_smul r s a := by ext i; exact mul_assoc _ _ _
  smul_zero r := by ext i; exact mul_zero _
  smul_add r a b := by ext i; exact mul_add _ _ _
  add_smul r s a := by ext i; exact add_mul _ _ _
  zero_smul a := by ext i; exact zero_mul _

@[simp] theorem mul_zero' (x : Oct) : mul x 0 = 0 := by
  ext i; fin_cases i <;> simp [mul]

@[simp] theorem zero_mul' (x : Oct) : mul 0 x = 0 := by
  ext i; fin_cases i <;> simp [mul]

instance instOne : One Oct := ⟨Oct.one⟩

instance instNonAssocRing : NonAssocRing Oct where
  __ := Oct.instAddCommGroup
  mul := (· * ·)
  left_distrib := Oct.mul_add'
  right_distrib := Oct.add_mul'
  zero_mul := Oct.zero_mul'
  mul_zero := Oct.mul_zero'
  one_mul := Oct.one_mul'
  mul_one := Oct.mul_one'

instance instIsScalarTower : IsScalarTower ℝ Oct Oct where
  smul_assoc r x y := Oct.smul_mul r x y

instance instSMulCommClass : SMulCommClass ℝ Oct Oct where
  smul_comm r x y := (Oct.mul_smul' r x y).symm

/-- The Euclidean inner product on `𝕆`, `⟪x, y⟫ = ∑ xᵢ yᵢ`. -/
def octIp (x y : Oct) : ℝ := ∑ i, x.coords i * y.coords i

theorem octIp_comm (x y : Oct) : octIp x y = octIp y x := by
  simp only [octIp]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

@[simp] theorem octIp_add_left (x y z : Oct) :
    octIp (x + y) z = octIp x z + octIp y z := by
  simp only [octIp, add_coords, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem octIp_smul_left (r : ℝ) (x y : Oct) :
    octIp (r • x) y = r * octIp x y := by
  simp only [octIp, smul_coords, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem octIp_add_right (x y z : Oct) :
    octIp x (y + z) = octIp x y + octIp x z := by
  rw [octIp_comm, octIp_add_left, octIp_comm y x, octIp_comm z x]

@[simp] theorem octIp_smul_right (r : ℝ) (x y : Oct) :
    octIp x (r • y) = r * octIp x y := by
  rw [octIp_comm, octIp_smul_left, octIp_comm y x]

theorem octIp_self_nonneg (x : Oct) : 0 ≤ octIp x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem octIp_self_eq_zero {x : Oct} (h : octIp x x = 0) : x = 0 := by
  ext i
  have hle : x.coords i * x.coords i ≤ octIp x x :=
    Finset.single_le_sum (f := fun j => x.coords j * x.coords j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have : x.coords i * x.coords i = 0 := by
    linarith [mul_self_nonneg (x.coords i)]
  simpa using mul_self_eq_zero.mp this

/-- The Euclidean inner product on `𝕆`, bundled as a bilinear map. -/
def ipBilin : Oct →ₗ[ℝ] Oct →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ Oct.octIp
    (by intro x y z; exact Oct.octIp_add_left x y z)
    (by intro c x y; simp [Oct.octIp_smul_left])
    (by intro x y z; exact Oct.octIp_add_right x y z)
    (by intro c x y; simp [Oct.octIp_smul_right])

@[simp] theorem ipBilin_apply (x y : Oct) : ipBilin x y = Oct.octIp x y := rfl

theorem octIp_self_eq_norm_sq (x : Oct) : Oct.octIp x x = Oct.norm_sq x := by
  simp only [Oct.octIp, Oct.norm_sq, sq]

/-- `𝕆` is a Euclidean composition algebra; the composition law is Degen's eight-square
identity, supplied by `norm_multiplicative` above. -/
instance instCompositionAlgebra : CompositionAlgebra Oct where
  B := ipBilin
  B_symm x y := Oct.octIp_comm x y
  B_pos x hx := by
    simp only [ipBilin_apply]
    refine lt_of_le_of_ne (Oct.octIp_self_nonneg x) (fun h => hx ?_)
    exact Oct.octIp_self_eq_zero h.symm
  B_comp x y := by
    simp only [ipBilin_apply, octIp_self_eq_norm_sq]
    exact Oct.norm_multiplicative x y

end Oct

/-! ## The two bridges -/

/-- The library's class, from this file's copy.  The two have the same four fields, so this is
a repackaging: in particular the library's `nf` on `C` unfolds to this file's. -/
def toLibrary {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
    [SMulCommClass ℝ C C] [inst : CompositionAlgebra C] : _root_.CompositionAlgebra C where
  B := inst.B
  B_symm := inst.B_symm
  B_pos := inst.B_pos
  B_comp := inst.B_comp

/-- `Oct` and the library's `Octonion` are the same one-field structure with the same
coordinatewise module structure, so renaming one to the other is linear. -/
def octEquiv : _root_.Octonion ≃ₗ[ℝ] Oct where
  toFun a := ⟨a.coords⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨a.coords⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

@[simp] theorem octEquiv_apply (a : _root_.Octonion) : octEquiv a = ⟨a.coords⟩ := rfl

/-- The rename preserves the unit. -/
theorem octEquiv_one : octEquiv 1 = (1 : Oct) := rfl

/-- The rename preserves the product: the two multiplication tables are the same eight
formulas. -/
theorem octEquiv_mul (a b : _root_.Octonion) :
    octEquiv (a * b) = octEquiv a * octEquiv b := rfl

/-- The rename preserves the norm form: both are `∑ xᵢ²`. -/
theorem octEquiv_nf (a : _root_.Octonion) :
    nf (octEquiv a) = _root_.CompositionAlgebra.nf a := rfl

/-! ## The theorem -/

/-- **Hurwitz's theorem (classification form).**  Every finite-dimensional Euclidean
composition algebra over `ℝ` is isomorphic, as a composition algebra, to `ℝ`, `ℂ`, `ℍ` or
`𝕆` — and the isomorphism preserves the unit, the product and the norm form.

No associativity, no commutativity, and no division hypothesis is assumed: the four class
fields are the whole input.  The four targets are built above, so each branch is attained and
none is decorative. -/
theorem hurwitz_classification
    {C : Type u} [instRing : NonAssocRing C] [instMod : Module ℝ C]
    [instTower : IsScalarTower ℝ C C] [instSMulComm : SMulCommClass ℝ C C]
    [instCA : CompositionAlgebra C] [instNT : Nontrivial C] [instFD : FiniteDimensional ℝ C] :
    (∃ f : C ≃ₗ[ℝ] ℝ, IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] ℂ, IsCompIso f) ∨
      (∃ f : C ≃ₗ[ℝ] ℍ[ℝ], IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] Oct, IsCompIso f) := by
  letI : _root_.CompositionAlgebra C := toLibrary
  rcases _root_.CompositionAlgebra.hurwitz_classification (C := C) with
    ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨f, hf⟩
  · exact Or.inl ⟨f, ⟨hf.map_one, hf.map_mul, hf.map_nf⟩⟩
  · exact Or.inr (Or.inl ⟨f, ⟨hf.map_one, hf.map_mul, hf.map_nf⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f, ⟨hf.map_one, hf.map_mul, hf.map_nf⟩⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨f.trans octEquiv, ⟨?_, ?_, ?_⟩⟩))
    · show octEquiv (f 1) = (1 : Oct)
      rw [hf.map_one, octEquiv_one]
    · intro x y
      show octEquiv (f (x * y)) = octEquiv (f x) * octEquiv (f y)
      rw [hf.map_mul, octEquiv_mul]
    · intro x
      show nf (octEquiv (f x)) = nf x
      rw [octEquiv_nf]
      exact hf.map_nf x

end HurwitzClassification
