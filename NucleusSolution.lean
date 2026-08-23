/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import CompositionAlgebras.OctonionNucleus

/-!
# Solution: the nucleus of the octonions is `ℝ · 1`

The **nucleus** of a not-necessarily-associative algebra is the set of elements that
associate with everything else.  For an associative algebra it is the whole algebra; for the
octonions it is as small as it can possibly be, the real line `ℝ · 1`.

**What is formalized here is the substantive inclusion**, nucleus `⊆ ℝ · 1`: an element that
associates in the last position against every pair has vanishing imaginary coordinates.  The
converse inclusion — that every real multiple of `1` does associate — is immediate and is
**not** formalized in this entry, so the equality in the heading is not itself a theorem below.

The statement is the "third slot" form: if `c` associates in the last position, that is
`(x y) c = x (y c)` for **all** `x` and `y`, then `c` has no imaginary part.  Nothing weaker
is assumed about `c` — in particular it is not assumed real, or invertible, or nonzero.

Read against the alternative laws this is sharp.  The octonions are alternative, so any
*two* elements already generate an associative subalgebra; the nucleus asks for association
against every pair at once, and only the reals survive that.

## Reading this statement

Everything it mentions is defined in this file from Mathlib primitives: the carrier `Oct` is
`Fin 8 → ℝ` in a one-field structure, and the product is the Fano multiplication table
written out in coordinates.  The conclusion is the seven equations `c.coords i = 0` for
`i = 1, …, 7`, i.e. `c ∈ ℝ · e₀`.

There is no `Mul` instance and no algebraic typeclass anywhere in this file: the product is
the bare function `Oct.mul`, so the statement cannot be satisfied by some other product
sneaking in through instance resolution.

This file repeats the definitions of `NucleusChallenge.lean` verbatim and discharges the
theorem from `Octonion.nucleus_real` of the accompanying development.  `Oct` and the
library's `Octonion` are the same one-field structure with the same multiplication table, so
the bridge is the coordinate-preserving map `toLib`, whose multiplicativity is `rfl`.
-/

noncomputable section

namespace OctonionNucleus

/-- The **octonions**, as `ℝ⁸` with a named basis.  `Oct` rather than `Octonion` only so that
the solution file can name the library's type alongside this one without ambiguity.

Basis: `e₀ = 1` (the real unit) and `e₁, …, e₇` (the imaginary units). -/
structure Oct where
  /-- The eight real components. -/
  coords : Fin 8 → ℝ

namespace Oct

@[ext]
theorem ext {a b : Oct} (h : ∀ i, a.coords i = b.coords i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

/-- **Octonionic multiplication**, written out from the Fano plane table (Baez convention).

The seven Fano triples are `(1,2,4)`, `(2,3,5)`, `(3,4,6)`, `(4,5,7)`, `(5,6,1)`, `(6,7,2)`,
`(7,1,3)`.  For each triple `(i,j,k)`: `eᵢ eⱼ = e_k` and `eⱼ eᵢ = -e_k`.  `e₀` is a two-sided
identity and `eᵢ² = -e₀` for `i > 0`.  The table is extended bilinearly, which is what the
eight component formulas below are.

This product is neither associative nor commutative. -/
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

end Oct

/-- `Oct` and the library's `Octonion` are the same structure; this renames one to the other. -/
def toLib (a : Oct) : _root_.Octonion := ⟨a.coords⟩

/-- The rename is multiplicative.  The two `mul` definitions are the same eight formulas, so
this holds by definitional unfolding. -/
theorem toLib_mul (a b : Oct) :
    toLib (Oct.mul a b) = _root_.Octonion.mul (toLib a) (toLib b) := rfl

/-- The rename is onto: every octonion is `toLib` of its own coordinate tuple. -/
@[simp] theorem toLib_coords (x : _root_.Octonion) : toLib ⟨x.coords⟩ = x := rfl

/-- **The nucleus of the octonions is `ℝ · 1`.**  If `c` associates in the third slot against
every pair `x, y`, then all seven imaginary coordinates of `c` vanish.

The converse is immediate and is not part of the statement: `e₀` is a two-sided identity, so
every real multiple of it associates with everything. -/
theorem nucleus_real (c : Oct)
    (h : ∀ x y : Oct, Oct.mul (Oct.mul x y) c = Oct.mul x (Oct.mul y c)) :
    c.coords 1 = 0 ∧ c.coords 2 = 0 ∧ c.coords 3 = 0 ∧ c.coords 4 = 0 ∧
    c.coords 5 = 0 ∧ c.coords 6 = 0 ∧ c.coords 7 = 0 := by
  have h' : ∀ x y : _root_.Octonion,
      _root_.Octonion.mul (_root_.Octonion.mul x y) (toLib c)
        = _root_.Octonion.mul x (_root_.Octonion.mul y (toLib c)) := by
    intro x y
    have hx := congrArg toLib (h ⟨x.coords⟩ ⟨y.coords⟩)
    simpa only [toLib_mul, toLib_coords] using hx
  exact _root_.Octonion.nucleus_real (toLib c) h'

end OctonionNucleus
