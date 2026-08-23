/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import CompositionAlgebras.Composition.CayleyDickson

/-!
# Solution: the Cayley-Dickson double of an associative composition algebra

The **Cayley-Dickson construction** doubles an algebra `D` to `D × D` with the product

```
(a, b) (c, d) = (a c - d* b, d a + b c*)
```

and the unit `(1, 0)`.  Run from `ℝ` it produces `ℂ`, then `ℍ`, then `𝕆`, then the sedenions,
and each step loses a property: `ℂ` loses the order, `ℍ` loses commutativity, `𝕆` loses
associativity, and the sedenions lose the multiplicative norm.

The theorem below says exactly where that last loss happens: **the double of a Euclidean
composition algebra is again one, provided the algebra doubled is associative.**  That is why
the construction survives three steps and no more — `ℝ`, `ℂ` and `ℍ` are associative, so
`ℂ`, `ℍ` and `𝕆` are composition algebras; `𝕆` is not associative, so the hypothesis fails at
the fourth step, and indeed the sedenions have zero divisors.

Associativity is used exactly once, in the cross term.  Expanding
`N((a,b)(c,d)) = N(a,b) N(c,d)` leaves the residue `⟪d a, b c*⟫ = ⟪a c, d* b⟫`, and the two
adjoint identities `⟪xy, z⟫ = ⟪y, x* z⟫` and `⟪xy, z⟫ = ⟪x, z y*⟫` turn each side into
`⟪a, (d* b) c*⟫` and `⟪a, d* (b c*)⟫`.

## Reading this statement

Everything it mentions is defined in this file from Mathlib primitives: the class
`CompositionAlgebra` with its four fields; `ip` and `nf`; the conjugation `cstar`, which is
*derived* from the form rather than supplied as data; the type synonym `CD D = D × D` with
its `One` and `Mul`; and the doubled form `bilin`.

The conclusion is stated as the conjunction of the three composition-algebra properties for
`bilin` rather than as a `CompositionAlgebra (CD D)` instance, so that it is a `Prop` and the
form being asserted about is visible in the statement rather than chosen by the prover.

**On `[Nontrivial D]`.** It is needed, and not as bookkeeping: the argument runs through
`N(x*) = N(x)`, which needs `N 1 = 1`, which fails in the zero algebra.

This file repeats the definitions of `CayleyDicksonChallenge.lean` verbatim and discharges
the theorem from `CompositionAlgebra.CD.compositionAlgebraOfAssoc` of the accompanying
development.  The two classes have the same four fields and the two `CD`s are the same type
synonym with the same product, so the bridge is a field-by-field repackaging.
-/

noncomputable section

universe u

namespace CayleyDickson

/-- A **Euclidean composition algebra**: a unital, `ℝ`-bilinear, not necessarily associative
or commutative product together with a symmetric positive-definite bilinear form whose
quadratic form is multiplicative.  Four fields and no more. -/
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

namespace CompositionAlgebra

variable {C : Type u} [instRing : NonAssocRing C] [instMod : Module ℝ C]
  [instTower : IsScalarTower ℝ C C] [instSMulComm : SMulCommClass ℝ C C]
  [instCA : CompositionAlgebra C]

/-- The inner product `⟪x, y⟫` of a composition algebra. -/
def ip (x y : C) : ℝ := B x y

/-- The norm form `N x = ⟪x, x⟫`. -/
def nf (x : C) : ℝ := B x x

@[simp] theorem ip_add_left (x y z : C) : ip (x + y) z = ip x z + ip y z := by simp [ip]
@[simp] theorem ip_add_right (x y z : C) : ip x (y + z) = ip x y + ip x z := by simp [ip]
@[simp] theorem ip_sub_left (x y z : C) : ip (x - y) z = ip x z - ip y z := by simp [ip]
@[simp] theorem ip_sub_right (x y z : C) : ip x (y - z) = ip x y - ip x z := by simp [ip]
@[simp] theorem ip_smul_left (r : ℝ) (x y : C) : ip (r • x) y = r * ip x y := by simp [ip]
@[simp] theorem ip_smul_right (r : ℝ) (x y : C) : ip x (r • y) = r * ip x y := by simp [ip]
@[simp] theorem ip_zero_left (y : C) : ip (0 : C) y = 0 := by simp [ip]
@[simp] theorem ip_zero_right (x : C) : ip x (0 : C) = 0 := by simp [ip]
@[simp] theorem ip_neg_left (x y : C) : ip (-x) y = -ip x y := by simp [ip]
@[simp] theorem ip_neg_right (x y : C) : ip x (-y) = -ip x y := by simp [ip]

/-- **Conjugation**, `x* = 2⟪x,1⟫ · 1 - x`.  It is *derived* from the form rather than
supplied as extra data: a composition algebra has no `Star` field, and this is the reflection
of `x` in the line through the unit. -/
def cstar (x : C) : C := (2 * ip x 1) • (1 : C) - x

end CompositionAlgebra

open CompositionAlgebra

/-- The **Cayley-Dickson double** of `D`: the module `D × D` with the product
`(a,b)(c,d) = (a c - d* b, d a + b c*)` and unit `(1,0)`.

Kept as a type synonym rather than a structure so that the additive and `ℝ`-module structure
transfer from `Prod` verbatim; the product and the unit are the only new data. -/
def CD (D : Type u) : Type u := D × D

namespace CD

variable {D : Type u} [instRing : NonAssocRing D] [instMod : Module ℝ D]
  [instTower : IsScalarTower ℝ D D] [instSMulComm : SMulCommClass ℝ D D]

instance instAddCommGroup : AddCommGroup (CD D) := inferInstanceAs (AddCommGroup (D × D))

instance instModule : Module ℝ (CD D) := inferInstanceAs (Module ℝ (D × D))

/-- Assemble an element of the double from its two components. -/
def mk (a b : D) : CD D := (a, b)

/-- The first component of an element of the double. -/
def fst (x : CD D) : D := Prod.fst (α := D) (β := D) x

/-- The second component of an element of the double. -/
def snd (x : CD D) : D := Prod.snd (α := D) (β := D) x

@[simp] theorem fst_mk (a b : D) : (mk a b).fst = a := rfl
@[simp] theorem snd_mk (a b : D) : (mk a b).snd = b := rfl

@[ext] theorem ext {x y : CD D} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  Prod.ext (α := D) (β := D) h1 h2

@[simp] theorem fst_zero : (0 : CD D).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : CD D).snd = 0 := rfl
@[simp] theorem fst_add (x y : CD D) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : CD D) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : CD D) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : CD D) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : CD D) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : CD D) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem fst_smul (r : ℝ) (x : CD D) : (r • x).fst = r • x.fst := rfl
@[simp] theorem snd_smul (r : ℝ) (x : CD D) : (r • x).snd = r • x.snd := rfl

variable [instCA : CompositionAlgebra D]

instance instOne : One (CD D) := ⟨mk 1 0⟩

@[simp] theorem fst_one : (1 : CD D).fst = 1 := rfl
@[simp] theorem snd_one : (1 : CD D).snd = 0 := rfl

/-- **The Cayley-Dickson product.**  This is the only new data of the construction, and the
conjugation in it is the derived `cstar` of `D`. -/
instance instMul : Mul (CD D) :=
  ⟨fun x y => mk (x.fst * y.fst - cstar y.snd * x.snd) (y.snd * x.fst + x.snd * cstar y.fst)⟩

@[simp] theorem fst_mul (x y : CD D) :
    (x * y).fst = x.fst * y.fst - cstar y.snd * x.snd := rfl

@[simp] theorem snd_mul (x y : CD D) :
    (x * y).snd = y.snd * x.fst + x.snd * cstar y.fst := rfl

theorem mul_def (a b c d : D) :
    mk a b * mk c d = mk (a * c - cstar d * b) (d * a + b * cstar c) := rfl

/-- The form of the double: `⟪(a,b), (c,d)⟫ = ⟪a,c⟫ + ⟪b,d⟫`, i.e. the orthogonal direct sum
of two copies of the form on `D`. -/
def bilin : CD D →ₗ[ℝ] CD D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ip x.fst y.fst + ip x.snd y.snd)
    (by intro x y z; simp; ring)
    (by intro c x y; simp; ring)
    (by intro x y z; simp; ring)
    (by intro c x y; simp; ring)

@[simp] theorem bilin_apply (x y : CD D) :
    bilin x y = ip x.fst y.fst + ip x.snd y.snd := rfl

end CD

/-- The library's class, from this file's copy.  The two have the same four fields, so this is
a repackaging: in particular the library's `ip`, `nf` and `cstar` on `D` unfold to this
file's, and therefore so do the library's `CD.mk`, `CD.instMul` and `CD.bilin`. -/
instance toLibrary {D : Type u} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] [inst : CompositionAlgebra D] : _root_.CompositionAlgebra D where
  B := inst.B
  B_symm := inst.B_symm
  B_pos := inst.B_pos
  B_comp := inst.B_comp

/-- **The Cayley-Dickson double of an associative Euclidean composition algebra is a
Euclidean composition algebra**, with the doubled form `bilin`.

The three conjuncts are, in order, symmetry of the form, positive-definiteness, and the
composition law `N(x y) = N(x) N(y)`.  Associativity of `D` is a hypothesis of the theorem
rather than of the class, so what the statement isolates is exactly where it is needed. -/
theorem CD.isCompositionAlgebra {D : Type u} [instRing : NonAssocRing D]
    [instMod : Module ℝ D] [instTower : IsScalarTower ℝ D D]
    [instSMulComm : SMulCommClass ℝ D D] [instCA : CompositionAlgebra D] [instNT : Nontrivial D]
    (hassoc : ∀ p q r : D, (p * q) * r = p * (q * r)) :
    (∀ x y : CD D, CD.bilin x y = CD.bilin y x) ∧
    (∀ x : CD D, x ≠ 0 → 0 < CD.bilin x x) ∧
    (∀ x y : CD D, CD.bilin (x * y) (x * y) = CD.bilin x x * CD.bilin y y) :=
  let H := _root_.CompositionAlgebra.CD.compositionAlgebraOfAssoc (D := D) hassoc
  ⟨H.B_symm, H.B_pos, H.B_comp⟩

end CayleyDickson
