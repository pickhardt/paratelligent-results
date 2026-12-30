import Lean
import Lean.Replay

/-! # Independent kernel replay of the period comparison

Run with `lake env lean -s 65536 --run audit/ReplayPeriod.lean modules.txt`.
Replay the public declarations in the new modules under RInputs, RModuli and RHeat, including
all their project dependencies, over an external library environment.
Check the direction of the comparisons separately on the proof terms.
-/
open Lean

private def abortReplay {α : Type} (msg : String) : IO α := throw (IO.userError msg)

/-- Walk the project part of a checked proof without retraversing mathlib. -/
private def checkProof (closed : Std.HashMap Name ConstantInfo) (root : Name)
    (required excluded : Array Name) : IO Unit := do
  unless closed.contains root do abortReplay s!"Missing checked proof {root}"
  let mut queue := #[root]
  let mut seen : NameSet := {}
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    let some c := closed[n]? | continue
    seen := seen.insert n
    for k in c.getUsedConstantsAsSet do queue := queue.push k
  for n in required do
    unless seen.contains n do abortReplay s!"Missing dependency of {root}: {n}"
    IO.println s!"Found in {root}: {n}"
  for n in excluded do
    if seen.contains n then abortReplay s!"Unexpected dependency of {root}: {n}"
    IO.println s!"Absent from {root}: {n}"

def main (args : List String) : IO Unit := do
  let [manifest] := args | abortReplay "Expected the project module list"
  initSearchPath (← findSysroot)
  let project := ((← IO.FS.lines manifest).map String.trim).filter (· != "")
  let names := project.map String.toName
  let entryModules := #[`RInputs,`RModuli,`RHeat]
  let localModules := #[`RSpan,`RHsplit,`RCuBase,`RSheet,`RMetric,
    `RExact,`RSmEnergy,`RSmLocal,`RSmoothSpan,`RPrChart,
    `RPrArc,`RPrLinear,`RPrimitive,`RFullPair,`RMonic,
    `RSmooth,`RCov,`RCoParam,`RPaPolar,`RParts,
    `RPaCut,`RCoArea,`RPaDeriv,`RCuPatch,`RCuSmooth,
    `RCuPull,`RCut,`RCoAnnulus,`RContour,`RChart,
    `RGlLift,`RGlue,`RDeck,`RDevelop,`RChLift,
    `RChDescend,`RIncrement,`RDimension,`RBetti,`RMarked,
    `RFrame,`RLiBranch,`RLiEntire,`RLiTests,`RLinear,
    `RArc,`RPvData,`RPvFinite,`RPotential,`RInputs,
    `RArea,`RTuMetric,`RTurn,`RTransfer,`RInvariant,
    `RModuli,`RHeat]
  let mut roots : Array Name := #[]
  let mut represented : NameSet := {}
  let mut external : Array Import := #[]
  let mut pool : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut needed : NameSet := {}
  for m in entryModules do needed := needed.insert m
  let mut scanned : NameSet := {}
  for m in names.reverse do
    if !needed.contains m then continue
    if scanned.contains m then abortReplay s!"Repeated module {m}"
    scanned := scanned.insert m
    let (md, _) ← readModuleData (← findOLean m)
    for i in md.imports do
      if names.contains i.module then
        needed := needed.insert i.module
      else
        unless #[`Init,`Mathlib,`Std].contains i.module.getRoot do
          abortReplay s!"Invalid external import {i.module}"
        unless external.any (·.module == i.module) do external := external.push i
    for c in md.constants do
      if localModules.contains m && Name.isPrefixOf `Bolza c.name &&
          !c.name.isInternal && !c.isUnsafe && !c.isPartial then
        match c with
        | .thmInfo _ | .defnInfo _ | .inductInfo _ =>
          unless roots.contains c.name do roots := roots.push c.name
          represented := represented.insert m
        | _ => pure ()
      if let some (_, old) := pool[c.name]? then
        unless old.type == c.type && old.levelParams == c.levelParams do
          abortReplay s!"Inconsistent project name {c.name}"
      pool := pool.insert c.name (m,c)
  for m in needed.toList do
    if !scanned.contains m then abortReplay s!"Missing or out-of-order module {m}"
  if #[`PFinal,`QFinal,`RFinal].any scanned.contains then
    abortReplay "Period proof imports a final application"
  for m in localModules do
    unless represented.contains m do abortReplay s!"No local root from {m}"
  let base ← importModules external {} (trustLevel := 0)
  for m in base.header.moduleNames do
    if names.contains m then abortReplay s!"Project module already loaded {m}"
  IO.println s!"External baseline of {base.header.moduleNames.size} modules, no project imports."
  let mut queue := roots
  let mut closed : Std.HashMap Name ConstantInfo := {}
  let mut modules : NameSet := {}
  let mut thms := 0
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if closed.contains n then continue
    if #[`Lean.ofReduceBool, `Lean.ofReduceNat, `sorryAx].contains n then
      abortReplay s!"Forbidden reduction or placeholder {n}"
    if let some bc := base.toKernelEnv.find? n then
      if let some (_,pc) := pool[n]? then
        unless bc.type == pc.type && bc.levelParams == pc.levelParams do
          abortReplay s!"Library name collision {n}"
      continue
    let some (m,c) := pool[n]? | abortReplay s!"Unknown dependency {n}"
    if #[`IntegralCheck,`IntegralBounds,`MirrorComputeCheck,`MirrorQuadraticReplay,`RegDecision,
        `MomentDecision].contains m then abortReplay s!"Native dependency {m}.{n}"
    if c.isUnsafe || c.isPartial then abortReplay s!"Unsafe or partial dependency {n}"
    if let .axiomInfo _ := c then abortReplay s!"Project axiom {n}"
    if let .thmInfo _ := c then thms := thms + 1
    closed := closed.insert n c
    modules := modules.insert m
    for k in c.getUsedConstantsAsSet do queue := queue.push k
    if let .inductInfo d := c then
      for k in d.all ++ d.ctors do queue := queue.push k
  IO.println s!"Selected {closed.size} declarations including {thms} theorems from {modules.toList.length} project modules."
  (← IO.getStdout).flush
  -- Private names are indexed per module. Keep the kernel environment
  -- across module boundaries and reset the per-module elaborator index.
  let mut finalEnv := base
  for m in names do
    if !modules.contains m then continue
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for (n,c) in closed do
      if pool[n]!.1 == m then batch := batch.insert n c
    finalEnv ← finalEnv.replay batch
    finalEnv := Environment.ofKernelEnv finalEnv.toKernelEnv
  for (n,_) in closed do
    if (finalEnv.toKernelEnv.find? n).isNone then abortReplay s!"Replay omitted {n}"
  for n in roots do
    if !closed.contains n then abortReplay s!"Unverified root {n}"
    IO.println s!"Kernel replayed {n}"
  let (_, allRoots) := ((roots.forM CollectAxioms.collect).run finalEnv).run {}
  for a in allRoots.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      abortReplay s!"Unexpected axiom {a}"
  -- begin RBetti
  checkProof closed `Bolza.Geo.UniformDisk.betti
    #[`Bolza.Geo.UniformDisk.develop,`Bolza.Geo.disk_glue,`Bolza.Geo.UniformDisk.closed_pull,
      `Bolza.Geo.deck_four,`Bolza.Geo.UniformDisk.Pulls.precompose,
      `Bolza.Geo.UniformDisk.descend,`Bolza.Geo.UniformDisk.germ_lift,
      `Bolza.Geo.SmoothH1.of_detectors]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.PeriodPairing,`Bolza.Geo.MonicContour]
  -- end RBetti
  -- begin RContour
  checkProof closed `Bolza.Geo.PeriodFrame.contour
    #[`Bolza.Geo.PeriodFrame.smooth_cross,`Bolza.Geo.PeriodFrame.periods_bijective,
      `Bolza.Geo.Pole.exact_correction,`Bolza.Geo.Pole.harmonic_cross,
      `Bolza.Geo.InfinityChart.Series.circle,`Bolza.Geo.Pole.annular_excision,
      `Bolza.Geo.Pole.radial_excision,`Bolza.Geo.Pole.anti_chain,`Bolza.Geo.Pole.param_near,
      `Bolza.Geo.Pole.annulus_integral,`Bolza.Geo.polar_cutoff_parts]
    #[`Bolza.Geo.PoleLaws.contour,`Bolza.Geo.PeriodFrame.poleLaws]
  -- end RContour
  -- begin RFullPair
  checkProof closed `Bolza.Geo.pairing_of_span
    #[`Bolza.Geo.PeriodVector.unique_of_pairing,`Bolza.Geo.Natural.Primitives.basis_of_pairing,
      `Bolza.Geo.Paths.Pairing.integral_separate,`Bolza.Geo.PeriodVector.congr_ordinary,
      `Bolza.Geo.SheetPair.Relation.congr_ordinary,`Bolza.Geo.Natural.Primitives.vector]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.PeriodPairing.of_primitives]
  -- end RFullPair
  -- begin RPrimitive
  checkProof closed `Bolza.Geo.Natural.MonicPrimitives.full
    #[`Bolza.Geo.Natural.Potentials.combine,`Bolza.Geo.Natural.Potentials.integral_combine,
      `Bolza.Geo.Natural.Potentials.onArc_integrable]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.Natural.Primitives.monic]
  -- end RPrimitive
  -- begin RSmoothSpan
  checkProof closed `Bolza.Geo.smooth_span
    #[`Bolza.Geo.first_exact,`Bolza.Geo.first_ae]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.PeriodPairing]
  -- end RSmoothSpan
  -- begin RHsplit
  checkProof closed `Bolza.Geo.splitting_of_bound
    #[`Bolza.Geo.SmoothH1.realize,`Bolza.Geo.SmoothH1.read_injective]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.PeriodPairing]
  -- end RHsplit
  -- begin RMarked
  checkProof closed `Bolza.Geo.UniformDisk.analytic_data
    #[`Bolza.Geo.UniformDisk.betti,`Bolza.Geo.splitting_gauge,
      `Bolza.Geo.HyperbolicData.energy_of_disks]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.PeriodPairing,`Bolza.Geo.MonicContour]
  -- end RMarked
  -- begin RFrame
  checkProof closed `Bolza.Geo.PathPeriods.frame
    #[`Bolza.Geo.pairing_of_span,`Bolza.Geo.PathPeriods.primitives,
      `Bolza.Geo.Natural.MonicPrimitives.full,`Bolza.Geo.Paths.Pairing.span_regular,
      `Bolza.Geo.splitting_of_bound,`Bolza.Geo.smooth_span]
    #[`Bolza.Geo.PathPeriods.ofBetti,`Bolza.Geo.PeriodPairing.of_primitives]
  checkProof closed `Bolza.Geo.PathPeriods.fromDisk
    #[`Bolza.Geo.PathPeriods.toBetti,`Bolza.Geo.PathPeriods.frame,
      `Bolza.Geo.UniformDisk.analytic_data,`Bolza.Geo.PeriodFrame.contour]
    #[`Bolza.Geo.ContourPeriods.toBetti,`Bolza.Geo.PeriodFrame.injective_of_deRham]
  -- end RFrame
  -- begin RLiEntire
  checkProof closed `Bolza.Geo.Quintic.FirstKind.linear
    #[`Bolza.Geo.Quintic.branch_limit,`Bolza.Geo.Quintic.simple_isolated]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.Paths.Pairing,`Bolza.Geo.Paths.Pairing.span_regular]
  -- end RLiEntire
  -- begin RPotential
  checkProof closed `Bolza.Geo.Natural.MonicComparison.primitives
    #[`Bolza.Geo.Natural.localPotentials,`Bolza.Geo.Natural.PrimitiveChart.potentials,
      `Bolza.Geo.Natural.PrimitiveChart.exists_chart,`Bolza.Geo.Natural.PrimitiveChart.finite_chart,
      `Bolza.Geo.Natural.PrimitiveChart.branch_inverse,`Bolza.Geo.Natural.PrimitiveChart.Chart.integrate]
    #[`Bolza.Geo.PeriodFrame,`Bolza.Geo.Natural.Primitives.monic]
  -- end RPotential
  -- begin RArc
  checkProof closed `Bolza.Geo.Natural.AffinePeriods.with_potentials
    #[`Bolza.Geo.Natural.Potentials.affine_ae,`Bolza.Geo.Natural.Potentials.ordinary_formula]
    #[`Bolza.Geo.Natural.MonicPrimitives.affine,`Bolza.Geo.PeriodFrame]
  -- end RArc
  -- begin RLinear
  checkProof closed `Bolza.Geo.Paths.MonicPairing.full
    #[`Bolza.Geo.Paths.span_regular,`Bolza.Geo.Quintic.FirstKind.linear,
      `Bolza.Geo.SheetPair.elementary_left,`Bolza.Geo.SheetPair.elementary_right,
      `Bolza.Geo.SheetPair.change_on_roots]
    #[`Bolza.Geo.Paths.Pairing.monic,`Bolza.Geo.Paths.Pairing.span_regular,`Bolza.Geo.PeriodFrame]
  -- end RLinear
  -- begin RInputs
  checkProof closed `Bolza.Geo.MarkedPeriods.toPaths
    #[`Bolza.Geo.Natural.AffinePeriods.with_potentials,`Bolza.Geo.Natural.localPotentials,
      `Bolza.Geo.Paths.MonicPairing.full]
    #[`Bolza.Geo.MarkedPeriods.ofBetti,`Bolza.Geo.PathPeriods.ofBetti,
      `Bolza.Geo.Paths.Pairing.monic,`Bolza.Geo.Natural.MonicPrimitives.affine]
  checkProof closed `Bolza.Geo.MarkedPeriods.toBetti
    #[`Bolza.Geo.MarkedPeriods.toPaths,`Bolza.Geo.PathPeriods.toBetti,
      `Bolza.Geo.UniformDisk.betti,`Bolza.Geo.PeriodFrame.contour,`Bolza.Geo.pairing_of_span,
      `Bolza.Geo.Natural.MonicPrimitives.full,`Bolza.Geo.Paths.Pairing.span_regular,
      `Bolza.Geo.splitting_of_bound,`Bolza.Geo.smooth_span]
    #[`Bolza.Geo.MarkedPeriods.ofBetti,`Bolza.Geo.ContourPeriods.toBetti,
      `Bolza.Geo.PeriodFrame.injective_of_deRham]
  -- end RInputs
  checkProof closed `Bolza.Geo.RealizesGap.unique
    #[`Bolza.Geo.same_eigenvalue,`Bolza.Geo.transfer_basis,`Bolza.Geo.same_gap,
      `Bolza.Geo.equal_area,`Bolza.Geo.uniform_turn]
    #[`Bolza.Geo.MarkedComparison.maximum,`Bolza.Geo.MarkedPeriods]
  checkProof closed `Bolza.Geo.HeatKernel.trace
    #[`Bolza.Geo.HeatKernel,`Bolza.Thermal.DiskTrace]
    #[`Bolza.Geo.MarkedPeriods]
  IO.println s!"Replayed {roots.size} local roots from {localModules.size} modules with axioms {allRoots.axioms}"
