/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import CompositionAlgebras.Octonions
import CompositionAlgebras.OctonionTrace
import CompositionAlgebras.OctonionNucleus
import CompositionAlgebras.OctonionModule
import CompositionAlgebras.Composition.Defs
import CompositionAlgebras.Composition.Instances
import CompositionAlgebras.Composition.Doubling
import CompositionAlgebras.Composition.CayleyDickson
import CompositionAlgebras.Composition.Hurwitz
import CompositionAlgebras.Composition.Isomorphisms
import CompositionAlgebras.Composition.Classification
import CompositionAlgebras.Composition.HermMat

/-!
# Euclidean composition algebras over `ℝ`

The root module: importing this pulls in the whole development.

## Layout

* `Octonions.lean` -- the octonions as a concrete 8-tuple of reals, with the
  Cayley-Dickson multiplication table written out, conjugation, and the real part
* `OctonionTrace.lean` -- the trace form `re (x y)` and its symmetry and cyclicity
* `OctonionNucleus.lean` -- `nucleus 𝕆 = ℝ` and the Moufang identities
* `OctonionModule.lean` -- `AddCommGroup`, `Module ℝ`, `FiniteDimensional ℝ` on `𝕆`,
  the Euclidean form `octIp`, and `finrank ℝ 𝕆 = 8`
* `Composition/Defs.lean` -- the `CompositionAlgebra` class and its identity toolkit
* `Composition/Instances.lean` -- `ℝ`, `ℂ`, `ℍ`, `𝕆` as composition algebras
* `Composition/Doubling.lean` -- composition subalgebras and the doubling step
* `Composition/CayleyDickson.lean` -- the `CD` type former and its instance
* `Composition/Hurwitz.lean` -- the dimension theorem
* `Composition/Isomorphisms.lean` -- the iterated doubles are `ℝ`, `ℂ`, `ℍ`, `𝕆`
* `Composition/Classification.lean` -- Hurwitz's classification theorem
* `Composition/HermMat.lean` -- hermitian matrices over a composition algebra,
  with the Jordan product
-/
