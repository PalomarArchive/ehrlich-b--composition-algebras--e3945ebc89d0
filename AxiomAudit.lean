import CompositionAlgebras
import HurwitzSolution
import DimensionSolution
import CayleyDicksonSolution
import NucleusSolution

/-! # Axiom census, closure allowlist, coverage, and headline sentinels

Three gates, all enforced by elaborating this file (`lake env lean AxiomAudit.lean`),
which therefore fails rather than warns:

1. a **tracked-tree census** — over every *persisted* declaration whose defining module
   has prefix `CompositionAlgebras` (this file is not visited; an anonymous
   `example := by sorry` persists no declaration and is not visited either) it enforces
   three things at once:
   (a) the axiom closure depends only on Lean's three core axioms (`propext`,
   `Classical.choice`, `Quot.sound`) — the tree carries NO custom axioms, and a
   `sorryAx`, a `native_decide`, or any other axiom fails elaboration;
   (b) NO custom axiom *declaration* exists in the tracked tree — any stray `axiom` in
   any tracked module fails, which a closure census alone would miss for an axiom
   nothing yet consumes; and
   (c) **source coverage + frozen manifest**: the set of `CompositionAlgebras` modules on
   disk equals the set imported here *and* equals a pinned 13-name manifest, so a new
   unimported module, a removed root import, a name-colliding source path, or a
   coordinated module+import deletion (which preserves `disk == imported`) all fail.
   The source→module map is first checked to reject dotted path segments and to be
   injective, so a file like `Composition.Defs.lean` cannot collide with the nested
   module `Composition/Defs`;
2. **exact-closure sentinels** — the advertised results, each pinned by `#guard_msgs` to
   *exactly* the three core axioms. The census above already bounds every tracked
   declaration; these name the endpoints a reader is being asked to trust;
3. **statement freezes** — the printed types of the headline theorems and of the
   `CompositionAlgebra` and `IsCompIso` constructors, so that a silent weakening of a
   statement under an unchanged name fails;
4. **registered-entry sentinels** — the four Palomar solution theorems, which live outside the
   `CompositionAlgebras` prefix and so are not visited by the census, each pinned to exactly
   the three core axioms.  The matching challenge modules are deliberately not imported: they
   carry a `sorry` by construction.
-/

-- A recursive `.lean` source enumeration for the coverage check in gate 1(c).
-- `open` is kept local: an ambient `open Lean` would make gate 3 print `_root_.Module`.
open Lean System in
partial def auditCollectLeanFiles (dir : FilePath) : IO (Array FilePath) := do
  let mut acc : Array FilePath := #[]
  for entry in (← dir.readDir) do
    let p := entry.path
    if (← p.isDir) then
      acc := acc ++ (← auditCollectLeanFiles p)
    else if p.extension == some "lean" then
      acc := acc.push p
  return acc

-- Map a source path like `CompositionAlgebras/Composition/Defs.lean` to the module name
-- `CompositionAlgebras.Composition.Defs`.
open Lean System in
def auditPathToModule (p : FilePath) : Name :=
  let s := p.toString
  let s := if s.endsWith ".lean" then s.take (s.length - 5) else s
  (s.replace "/" ".").toName

-- Gate 1: tracked-tree census (closure allowlist + custom-axiom set + coverage).
open Lean System in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let citedAxioms : List Name := []
  let isProject := fun (n : Name) =>
    match env.getModuleFor? n with
    | some m => (`CompositionAlgebras).isPrefixOf m
    | none => false
  -- (a) closure census + custom-axiom collection.
  let mut seenAxioms : Array Name := #[]
  let mut projectAxiomDecls : Array Name := #[]
  let mut offenders : Array Name := #[]
  for (n, info) in env.constants.toList do
    if isProject n then
      let axs ← Lean.collectAxioms n
      for a in axs do
        if !seenAxioms.contains a then
          seenAxioms := seenAxioms.push a
      if axs.any (fun a => !allowed.contains a) then
        offenders := offenders.push n
      match info with
      | .axiomInfo _ => projectAxiomDecls := projectAxiomDecls.push n
      | _ => pure ()
  let bad := seenAxioms.filter (fun a => !allowed.contains a)
  if !bad.isEmpty then
    throwError m!"Tracked-tree axiom census FAILED. Unpermitted axioms: {bad}. Offending declarations: {offenders}"
  -- (b) exactly the disclosed custom-axiom set exists, i.e. none.
  let unexpectedAx := projectAxiomDecls.toList.filter (fun a => !citedAxioms.contains a)
  let missingAx := citedAxioms.filter (fun a => !projectAxiomDecls.contains a)
  if !unexpectedAx.isEmpty || !missingAx.isEmpty then
    throwError m!"Custom-axiom set drift. Unexpected project axioms: {unexpectedAx}. Missing disclosed axioms: {missingAx}"
  -- (c) source coverage: disk `CompositionAlgebras` modules == imported ones == manifest.
  let caDir : FilePath := "CompositionAlgebras"
  unless (← caDir.isDir) do
    throwError m!"Module-coverage gate: run from the package root ('CompositionAlgebras/' not found in the current directory)"
  let files ← auditCollectLeanFiles caDir
  -- (c0) reject malformed source paths: below the `.lean` suffix every path segment must be
  -- a single module identifier with no embedded dot, or two distinct files could rewrite to
  -- one module name and an unimported `sorry`/`axiom` source could hide behind the collision.
  for p in files do
    let s := p.toString
    for seg in s.splitOn "/" do
      let dots := (seg.toList.filter (fun c => c == '.')).length
      let ok := if seg.endsWith ".lean" then dots == 1 else dots == 0
      unless ok do
        throwError m!"Module-coverage gate FAILED: source path with a dotted segment (module-name collision hazard): {p}"
  -- (c1) the source-path → module-name map must be injective on the source tree.
  let mappedMods : List Name := files.toList.map auditPathToModule
  if mappedMods.length ≠ mappedMods.eraseDups.length then
    throwError m!"Module-coverage gate FAILED: source-path→module map is not injective; distinct source files share a module name: {mappedMods}"
  let diskMods : List Name := (`CompositionAlgebras :: mappedMods).eraseDups
  let importedMods : List Name :=
    (env.header.moduleNames.toList.filter (fun m => (`CompositionAlgebras).isPrefixOf m)).eraseDups
  -- (c2) frozen expected-module manifest.  `disk == imported` alone is preserved by deleting
  -- a module AND its sole root import together (both sets shrink equally), so the tracked
  -- surface is additionally pinned to this exact 13-name list: any coordinated deletion,
  -- count-preserving swap, or addition fails against `expectedMods`.
  let expectedMods : List Name :=
    [`CompositionAlgebras,
     `CompositionAlgebras.Octonions,
     `CompositionAlgebras.OctonionTrace,
     `CompositionAlgebras.OctonionNucleus,
     `CompositionAlgebras.OctonionModule,
     `CompositionAlgebras.Composition.Defs,
     `CompositionAlgebras.Composition.Instances,
     `CompositionAlgebras.Composition.Doubling,
     `CompositionAlgebras.Composition.CayleyDickson,
     `CompositionAlgebras.Composition.Hurwitz,
     `CompositionAlgebras.Composition.Isomorphisms,
     `CompositionAlgebras.Composition.Classification,
     `CompositionAlgebras.Composition.HermMat]
  let missingFromManifest := diskMods.filter (fun m => !expectedMods.contains m)
  let manifestNotOnDisk := expectedMods.filter (fun m => !diskMods.contains m)
  if !missingFromManifest.isEmpty || !manifestNotOnDisk.isEmpty then
    throwError m!"Frozen module manifest FAILED. On disk but not in the manifest: {missingFromManifest}. In the manifest but not on disk: {manifestNotOnDisk}"
  let onlyDisk := diskMods.filter (fun m => !importedMods.contains m)
  let onlyImported := importedMods.filter (fun m => !diskMods.contains m)
  if !onlyDisk.isEmpty || !onlyImported.isEmpty then
    throwError m!"Module-coverage gate FAILED. On disk but not imported (unimported source): {onlyDisk}. Imported but absent from disk (removed source / stale build): {onlyImported}"
  logInfo m!"Census PASS: {diskMods.length} tracked CompositionAlgebras modules (== frozen 13-name manifest), custom axioms exactly {citedAxioms}, every tracked persisted declaration's closure ⊆ {allowed}"

/-! ## Gate 2: exact-closure sentinels

Each `#guard_msgs (whitespace := lax)` fails elaboration unless the named declaration's
axiom closure is *exactly* Lean's three core axioms. -/

/-- info: 'CompositionAlgebra.hurwitz_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompositionAlgebra.hurwitz_classification

/-- info: 'CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight

/-- info: 'CompositionAlgebra.CD.instCompositionAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompositionAlgebra.CD.instCompositionAlgebra

/-- info: 'CompositionAlgebra.CD.compositionAlgebraOfAssoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompositionAlgebra.CD.compositionAlgebraOfAssoc

/-- info: 'Octonion.nucleus_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Octonion.nucleus_real

/-- info: 'Octonion.norm_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Octonion.norm_multiplicative

/-- info: 'Octonion.moufang_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Octonion.moufang_middle

/-- info: 'Octonion.finrank_eq_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Octonion.finrank_eq_eight

/-- info: 'Octonion.re_mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Octonion.re_mul_assoc

/-- info: 'CompositionAlgebra.jmul_jordan_of_isCompIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompositionAlgebra.jmul_jordan_of_isCompIso

/-! ## Gate 3: statement freezes

The printed *types* of the registered theorems and of the two structures they are stated
over.  A closure census says nothing about what was proved; these say that what was proved
did not quietly weaken.  `pp.funBinderTypes` is on so that the four codomains of the
classification (`ℝ`, `ℂ`, `ℍ`, `𝕆`) are printed rather than elided. -/

/--
info: @CompositionAlgebra.hurwitz_classification : ∀ {C : Type u_1} [inst : NonAssocRing C] [inst_1 : Module ℝ C]
  [inst_2 : IsScalarTower ℝ C C] [inst_3 : SMulCommClass ℝ C C] [inst_4 : CompositionAlgebra C] [Nontrivial C]
  [FiniteDimensional ℝ C],
  (∃ (f : C ≃ₗ[ℝ] ℝ), CompositionAlgebra.IsCompIso f) ∨
    (∃ (f : C ≃ₗ[ℝ] ℂ), CompositionAlgebra.IsCompIso f) ∨
      (∃ (f : C ≃ₗ[ℝ] Quaternion ℝ), CompositionAlgebra.IsCompIso f) ∨
        ∃ (f : C ≃ₗ[ℝ] Octonion), CompositionAlgebra.IsCompIso f
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check @CompositionAlgebra.hurwitz_classification

/--
info: @CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight : ∀ {C : Type u_1} [inst : NonAssocRing C]
  [inst_1 : Module ℝ C] [inst_2 : IsScalarTower ℝ C C] [inst_3 : SMulCommClass ℝ C C] [CompositionAlgebra C]
  [Nontrivial C] [FiniteDimensional ℝ C],
  Module.finrank ℝ C = 1 ∨ Module.finrank ℝ C = 2 ∨ Module.finrank ℝ C = 4 ∨ Module.finrank ℝ C = 8
-/
#guard_msgs (whitespace := lax) in
#check @CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight

/--
info: Octonion.nucleus_real : ∀ (c : Octonion),
  (∀ (x y : Octonion), (x.mul y).mul c = x.mul (y.mul c)) →
    c.coords 1 = 0 ∧ c.coords 2 = 0 ∧ c.coords 3 = 0 ∧ c.coords 4 = 0 ∧ c.coords 5 = 0 ∧ c.coords 6 = 0 ∧ c.coords 7 = 0
-/
#guard_msgs (whitespace := lax) in
#check @Octonion.nucleus_real

/--
info: @CompositionAlgebra.CD.compositionAlgebraOfAssoc : {D : Type u_1} →
  [inst : NonAssocRing D] →
    [inst_1 : Module ℝ D] →
      [inst_2 : IsScalarTower ℝ D D] →
        [inst_3 : SMulCommClass ℝ D D] →
          [inst_4 : CompositionAlgebra D] →
            [inst_5 : Nontrivial D] →
              (∀ (p q r : D), p * q * r = p * (q * r)) → CompositionAlgebra (CompositionAlgebra.CD D)
-/
#guard_msgs (whitespace := lax) in
#check @CompositionAlgebra.CD.compositionAlgebraOfAssoc

/-! The class the two Hurwitz theorems quantify over: four fields and no more, so a
hypothesis cannot be smuggled into the class and out of the theorem statements. -/

/--
info: @CompositionAlgebra.mk : {C : Type u_1} →
  [inst : NonAssocRing C] →
    [inst_1 : Module ℝ C] →
      [inst_2 : IsScalarTower ℝ C C] →
        [inst_3 : SMulCommClass ℝ C C] →
          (B : C →ₗ[ℝ] C →ₗ[ℝ] ℝ) →
            (∀ (x y : C), (B x) y = (B y) x) →
              (∀ (x : C), x ≠ 0 → 0 < (B x) x) →
                (∀ (x y : C), (B (x * y)) (x * y) = (B x) x * (B y) y) → CompositionAlgebra C
-/
#guard_msgs (whitespace := lax) in
#check @CompositionAlgebra.mk

/--
info: @CompositionAlgebra.IsCompIso.mk : ∀ {C : Type u_1} {D : Type u_2} [inst : NonAssocRing C] [inst_1 : Module ℝ C]
  [inst_2 : IsScalarTower ℝ C C] [inst_3 : SMulCommClass ℝ C C] [inst_4 : CompositionAlgebra C]
  [inst_5 : NonAssocRing D] [inst_6 : Module ℝ D] [inst_7 : IsScalarTower ℝ D D] [inst_8 : SMulCommClass ℝ D D]
  [inst_9 : CompositionAlgebra D] {f : C ≃ₗ[ℝ] D},
  f 1 = 1 →
    (∀ (x y : C), f (x * y) = f x * f y) →
      (∀ (x : C), CompositionAlgebra.nf (f x) = CompositionAlgebra.nf x) → CompositionAlgebra.IsCompIso f
-/
#guard_msgs (whitespace := lax) in
#check @CompositionAlgebra.IsCompIso.mk

/-! ## Gate 4: registered-entry sentinels

The four theorems the comparator configurations register.  Each lives in a `*Solution`
module, outside the `CompositionAlgebras` prefix the census walks, so each is pinned here
by name.  The corresponding `*Challenge` modules are not imported anywhere in this file:
they state the same theorems with `sorry`, which is what makes them challenges. -/

/-- info: 'HurwitzClassification.hurwitz_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HurwitzClassification.hurwitz_classification

/-- info: 'HurwitzDimension.finrank_eq_one_or_two_or_four_or_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HurwitzDimension.finrank_eq_one_or_two_or_four_or_eight

/-- info: 'CayleyDickson.CD.isCompositionAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CayleyDickson.CD.isCompositionAlgebra

/-- info: 'OctonionNucleus.nucleus_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OctonionNucleus.nucleus_real
