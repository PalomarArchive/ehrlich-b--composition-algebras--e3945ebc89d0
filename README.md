# Euclidean composition algebras and the octonions — Lean 4

A **Euclidean composition algebra** over `ℝ` is a real vector space `C` carrying a unital,
not necessarily associative or commutative, `ℝ`-bilinear product, together with a symmetric
positive-definite bilinear form `B` whose quadratic form `N x = B x x` is *multiplicative*:

```
N (x · y) = N x · N y
```

**Hurwitz's theorem (1898)** says there are exactly four of them: `ℝ`, `ℂ`, `ℍ` and `𝕆`.
This repository proves it, in both its forms — the dimension bound and the classification —
from the four class fields alone, with no associativity, commutativity or division
hypothesis anywhere.

It also carries the octonions as a concrete object: the Fano multiplication table written
out in coordinates, Degen's eight-square identity, the Moufang identities, the trace form,
and the substantive half of `nucleus 𝕆 = ℝ · 1`: an octonion associating against every pair
lies in `ℝ · 1` (the converse inclusion is immediate and not formalized).

## The main results

| Result | Declaration |
| --- | --- |
| Hurwitz, classification form | `CompositionAlgebra.hurwitz_classification` |
| Hurwitz, dimension form | `CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight` |
| Cayley–Dickson doubling preserves the composition law | `CompositionAlgebra.CD.instCompositionAlgebra` |
| nucleus `𝕆 ⊆ ℝ · 1`, the substantive inclusion | `Octonion.nucleus_real` |
| Degen's eight-square identity | `Octonion.norm_multiplicative` |
| the middle Moufang identity | `Octonion.moufang_middle` |
| the octonionic trace form is symmetric and associative | `Octonion.re_mul_comm`, `Octonion.re_mul_assoc` |
| `finrank ℝ 𝕆 = 8` | `Octonion.finrank_eq_eight` |
| hermitian matrices over a composition algebra, with the Jordan product | `CompositionAlgebra.HermMat`, `CompositionAlgebra.jmul` |

The classification, at the statement level:

```lean
import CompositionAlgebras

namespace CompositionAlgebra

theorem hurwitz_classification
    {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
    [CompositionAlgebra C] [Nontrivial C] [FiniteDimensional ℝ C] :
    (∃ f : C ≃ₗ[ℝ] ℝ, IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] ℂ, IsCompIso f) ∨
      (∃ f : C ≃ₗ[ℝ] ℍ[ℝ], IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] Octonion, IsCompIso f)
```

`IsCompIso f` is an `ℝ`-linear equivalence preserving the unit, the product **and the norm
form** — three fields — so the conclusion is an isomorphism of *normed* algebras, not merely
of rings.

## How the proof runs

`Composition/Doubling.lean` doubles *inside* an algebra: given a composition subalgebra
`A ≤ C` and a unit `u ⊥ A`, the submodule `A ⊕ A u` is again one, and its dimension is twice
`A`'s. Starting from `ℝ · 1` and doubling while there is room gives dimensions `1, 2, 4, 8`;
a fourth doubling would force `A₃` associative, hence `A₂` commutative, hence `A₁` inside
`ℝ · 1`, which is a contradiction. That is `finrank_eq_one_or_two_or_four_or_eight`.

The classification needs the other half: `Composition/CayleyDickson.lean` builds the external
type former `CD D = D × D` with the product `(a,b)(c,d) = (ac − d*b, da + bc*)`, and proves
it is a composition algebra **whenever `D` is associative**. Associativity enters exactly
once, in the cross term. `Composition/Isomorphisms.lean` identifies `CD ℝ ≃ ℂ`, `CD ℂ ≃ ℍ`
and `CD ℍ ≃ 𝕆`, and `Composition/Classification.lean` runs the doubling chain again with an
embedding carried alongside it, renaming the source at each step.

So the same identity — `⟪da, bc*⟫ = ⟪ac, d*b⟫` — appears twice, read in opposite directions:
inside `C` it *forces* associativity and kills the fourth doubling; outside, it *buys* the
composition law for the double. That is why the list stops at `𝕆`, and why the sedenions have
zero divisors.

## Registered results

Four [Palomar](https://palomar-registry.org) submissions are prepared here, as four Comparator
configurations. Each `*Challenge.lean` states its theorem against Mathlib alone — carrier,
class, product and all — and is the file a reader is meant to audit; each `*Solution.lean`
repeats those definitions verbatim and proves the theorem.

| Configuration | Statement | Proof | Registers |
| --- | --- | --- | --- |
| [`comparator-hurwitz.json`](comparator-hurwitz.json) | [`HurwitzChallenge.lean`](HurwitzChallenge.lean) | [`HurwitzSolution.lean`](HurwitzSolution.lean) | `HurwitzClassification.hurwitz_classification` |
| [`comparator-dimension.json`](comparator-dimension.json) | [`DimensionChallenge.lean`](DimensionChallenge.lean) | [`DimensionSolution.lean`](DimensionSolution.lean) | `HurwitzDimension.finrank_eq_one_or_two_or_four_or_eight` |
| [`comparator-cayley-dickson.json`](comparator-cayley-dickson.json) | [`CayleyDicksonChallenge.lean`](CayleyDicksonChallenge.lean) | [`CayleyDicksonSolution.lean`](CayleyDicksonSolution.lean) | `CayleyDickson.CD.isCompositionAlgebra` |
| [`comparator-nucleus.json`](comparator-nucleus.json) | [`NucleusChallenge.lean`](NucleusChallenge.lean) | [`NucleusSolution.lean`](NucleusSolution.lean) | `OctonionNucleus.nucleus_real` |

Each challenge file builds the objects its statement mentions rather than assuming them. In
particular `HurwitzChallenge.lean` constructs all four targets — including `𝕆` from the
multiplication table, with Degen's identity proved — because a theorem quantified over an
empty class would be vacuously true.

## Axiom hygiene

The library declares no axioms of its own and contains no `sorry` and no `native_decide`. The
only `sorry`s in the repository are the four in the challenge files, one per registered
theorem, which is what makes them challenges.

[`AxiomAudit.lean`](AxiomAudit.lean) enforces this on **elaboration**, so it fails rather than
warns:

```bash
lake env lean AxiomAudit.lean
```

Four gates: a census over every persisted declaration in the tracked tree (closure ⊆
`propext`, `Classical.choice`, `Quot.sound`; no custom `axiom` declaration anywhere; the set of
modules on disk equals the set imported equals a frozen 13-name manifest); exact-closure
sentinels on the advertised results; printed-type freezes on the two Hurwitz statements, on
`nucleus_real`, and on the `CompositionAlgebra` and `IsCompIso` constructors; and sentinels on
the four registered solution theorems, which live outside the tracked prefix.

## Build

```bash
lake exe cache get   # prebuilt Mathlib oleans at the pinned revision
lake build
```

Toolchain `leanprover/lean4:v4.33.0`; Mathlib `v4.33.0`, pinned in `lake-manifest.json`.

`lake build` builds the library and all eight challenge/solution modules, and prints exactly
four `declaration uses 'sorry'` warnings — one per challenge file.

## What is *not* here

* **`Aut(𝕆) = G₂`** and `S⁶ = G₂/SU(3)` are not stated. Neither is triality, Spin(8), or
  anything else about the exceptional groups.
* **`H₃(𝕆)` is not proved to be a Jordan algebra.** `Composition/HermMat.lean` builds
  `H_ι(C)` with the symmetrised product `A ∘ B = ½(AB + BA)` for an arbitrary composition
  algebra `C`, and proves the Jordan identity only when `C` is associative — which over the
  Hurwitz list means `ℝ`, `ℂ`, `ℍ` and *not* `𝕆`. The rank-three octonionic case is true
  (Jordan–von Neumann–Wigner) and is not proved here.
* **The Jacobson coordinatization theorem** is not proved. `HermMat` is the carrier its
  right-hand side needs, and nothing more.
* **Alternativity of `𝕆` in bundled form.** `Octonion.left_alternative` and
  `right_alternative` are proved on the bare `mul`; no `IsAlternative`-style class is
  installed, because Mathlib has none.

## Provenance

Extracted from a larger private development on sequential products and Euclidean Jordan
algebras, as a standalone package with no dependency on that work. The extraction changed
import paths and docstrings only; no statement and no proof was altered.

## License

Apache-2.0. See [`LICENSE`](LICENSE).
