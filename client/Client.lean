import P2A.FinalAssembly

namespace ScanClient
open P2A P2A.Core
open P2A.CriticalSequence (R)
open P2A.CriticalImage (outputs)
open P2A.CriticalUnion (family)

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

theorem first (pos : 0 < R f) :
    OrbitAssembly.JointThrough f 1 ∧
    (family f ⟨1⟩ (by decide)).ncard = (outputs f).ncard := by
  have atOne := (JointAssembly.depth_one f pos).1
  obtain ⟨bridge, _, maximal⟩ := FinalAssembly.jointOrbit f (T := 1) pos le_rfl
  exact ⟨bridge.mp atOne, (maximal.mpr atOne).trans (one_mul _)⟩

end ScanClient

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#print P2A.AmbiguityUnion.line_union
#print axioms P2A.AmbiguityUnion.line_union
#print P2A.AvoidanceRate.avoiding_names
#print axioms P2A.AvoidanceRate.avoiding_names
#print P2A.AvoidanceUpper.bins
#print axioms P2A.AvoidanceUpper.bins
#print P2A.AvoidanceUpper.containment
#print axioms P2A.AvoidanceUpper.containment
#print P2A.AvoidanceUpper.exception_rate
#print axioms P2A.AvoidanceUpper.exception_rate
#print P2A.BinTransfer.bins_iff_stats
#print axioms P2A.BinTransfer.bins_iff_stats
#print P2A.BinTransfer.transfer
#print axioms P2A.BinTransfer.transfer
#print P2A.BudgetWalk.end_spec
#print axioms P2A.BudgetWalk.end_spec
#print P2A.BudgetWalk.global_spec
#print axioms P2A.BudgetWalk.global_spec
#print P2A.BudgetWalk.recurrence
#print axioms P2A.BudgetWalk.recurrence
#print P2A.ChainPeriod.acyclic_tail
#print axioms P2A.ChainPeriod.acyclic_tail
#print P2A.ChainPeriod.chain_period
#print axioms P2A.ChainPeriod.chain_period
#print P2A.ChainPeriod.choose_rate
#print axioms P2A.ChainPeriod.choose_rate
#print P2A.ChainPeriod.cyclic_tail
#print axioms P2A.ChainPeriod.cyclic_tail
#print P2A.ChainPeriod.endpoint_bounds
#print axioms P2A.ChainPeriod.endpoint_bounds
#print P2A.ChainPeriod.reduced_cycle
#print axioms P2A.ChainPeriod.reduced_cycle
#print P2A.ChainPeriod.shift_for
#print axioms P2A.ChainPeriod.shift_for
#print P2A.ChainPeriod.wins
#print axioms P2A.ChainPeriod.wins
#print P2A.ChainRate.chain_rate
#print axioms P2A.ChainRate.chain_rate
#print P2A.ChainRate.interval_max
#print axioms P2A.ChainRate.interval_max
#print P2A.CollisionPowers.power_iff
#print axioms P2A.CollisionPowers.power_iff
#print P2A.CollisionPowers.sampling_iff
#print axioms P2A.CollisionPowers.sampling_iff
#print P2A.ConvexClient.convex
#print axioms P2A.ConvexClient.convex
#print P2A.ConvexReview.compatible
#print axioms P2A.ConvexReview.compatible
#print P2A.ConvexReview.endpoints
#print axioms P2A.ConvexReview.endpoints
#print P2A.ConvexReview.factors
#print axioms P2A.ConvexReview.factors
#print P2A.ConvexReview.firstFactors
#print axioms P2A.ConvexReview.firstFactors
#print P2A.ConvexReview.interval
#print axioms P2A.ConvexReview.interval
#print P2A.ConvexReview.terminal
#print axioms P2A.ConvexReview.terminal
#print P2A.ConvexReview.whole
#print axioms P2A.ConvexReview.whole
#print P2A.CriticalImage.both
#print axioms P2A.CriticalImage.both
#print P2A.CriticalImage.critical_image
#print axioms P2A.CriticalImage.critical_image
#print P2A.CriticalImage.image_iff
#print axioms P2A.CriticalImage.image_iff
#print P2A.CriticalLift.critical_lift
#print axioms P2A.CriticalLift.critical_lift
#print P2A.CriticalLift.critical_terminal
#print axioms P2A.CriticalLift.critical_terminal
#print P2A.CriticalLift.every_source
#print axioms P2A.CriticalLift.every_source
#print P2A.CriticalLift.separate
#print axioms P2A.CriticalLift.separate
#print P2A.CriticalSequence.bounds
#print axioms P2A.CriticalSequence.bounds
#print P2A.CriticalUnion.backward
#print axioms P2A.CriticalUnion.backward
#print P2A.CriticalUnion.both
#print axioms P2A.CriticalUnion.both
#print P2A.CriticalUnion.forward
#print axioms P2A.CriticalUnion.forward
#print P2A.CriticalUnion.points
#print axioms P2A.CriticalUnion.points
#print P2A.CycleRemoval.copies
#print axioms P2A.CycleRemoval.copies
#print P2A.CycleRemoval.cut
#print axioms P2A.CycleRemoval.cut
#print P2A.CycleRemoval.lower
#print axioms P2A.CycleRemoval.lower
#print P2A.CycleRemoval.remove
#print axioms P2A.CycleRemoval.remove
#print P2A.CycleRemoval.stabilizes
#print axioms P2A.CycleRemoval.stabilizes
#print P2A.CycleRemoval.upper
#print axioms P2A.CycleRemoval.upper
#print P2A.CycleRemoval.walk_bound
#print axioms P2A.CycleRemoval.walk_bound
#print P2A.Defect.bad_subset
#print axioms P2A.Defect.bad_subset
#print P2A.Defect.centered_bound
#print axioms P2A.Defect.centered_bound
#print P2A.Defect.defect_bounds
#print axioms P2A.Defect.defect_bounds
#print P2A.Defect.deficit_subadditive
#print axioms P2A.Defect.deficit_subadditive
#print P2A.Deficit.powerG
#print axioms P2A.Deficit.powerG
#print P2A.Deficit.powerG_isLittleO
#print axioms P2A.Deficit.powerG_isLittleO
#print P2A.Deficit.powerG_signed_isLittleO
#print axioms P2A.Deficit.powerG_signed_isLittleO
#print P2A.Deficit.sampled_nonneg
#print axioms P2A.Deficit.sampled_nonneg
#print P2A.DeficitPowers.joint_power_iff
#print axioms P2A.DeficitPowers.joint_power_iff
#print P2A.DeficitPowers.joint_sampling_iff
#print axioms P2A.DeficitPowers.joint_sampling_iff
#print P2A.DeficitPowers.power_iff
#print axioms P2A.DeficitPowers.power_iff
#print P2A.DeficitPowers.sampling_iff
#print axioms P2A.DeficitPowers.sampling_iff
#print P2A.DelayAssembly.component_laws
#print axioms P2A.DelayAssembly.component_laws
#print P2A.DelayAssembly.delay
#print axioms P2A.DelayAssembly.delay
#print P2A.DelayAssembly.operator_laws
#print axioms P2A.DelayAssembly.operator_laws
#print P2A.DepthRigidity.input_criterion
#print axioms P2A.DepthRigidity.input_criterion
#print P2A.DepthRigidity.input_detect
#print axioms P2A.DepthRigidity.input_detect
#print P2A.DepthRigidity.minimal
#print axioms P2A.DepthRigidity.minimal
#print P2A.DepthRigidity.output_criterion
#print axioms P2A.DepthRigidity.output_criterion
#print P2A.DepthRigidity.output_detect
#print axioms P2A.DepthRigidity.output_detect
#print P2A.DepthRigidity.positive_test
#print axioms P2A.DepthRigidity.positive_test
#print P2A.DepthRigidity.presentation
#print axioms P2A.DepthRigidity.presentation
#print P2A.DepthRigidity.reset_equivalence
#print axioms P2A.DepthRigidity.reset_equivalence
#print P2A.EndpointRates.bounded
#print axioms P2A.EndpointRates.bounded
#print P2A.EndpointRates.slow_rates
#print axioms P2A.EndpointRates.slow_rates
#print P2A.EndpointRates.translation
#print axioms P2A.EndpointRates.translation
#print P2A.FastRecurrence.Translation
#print axioms P2A.FastRecurrence.Translation
#print P2A.FastRecurrence.actual
#print axioms P2A.FastRecurrence.actual
#print P2A.FastRecurrence.divides
#print axioms P2A.FastRecurrence.divides
#print P2A.FastRecurrence.dominance
#print axioms P2A.FastRecurrence.dominance
#print P2A.FastRecurrence.periodic
#print axioms P2A.FastRecurrence.periodic
#print P2A.GapTransport.attained
#print axioms P2A.GapTransport.attained
#print P2A.GapTransport.gap_law
#print axioms P2A.GapTransport.gap_law
#print P2A.InternalAmbiguity.aligned
#print axioms P2A.InternalAmbiguity.aligned
#print P2A.InternalAmbiguity.witnesses
#print axioms P2A.InternalAmbiguity.witnesses
#print P2A.Iterate.D
#print axioms P2A.Iterate.D
#print P2A.Iterate.left_bijective
#print axioms P2A.Iterate.left_bijective
#print P2A.Iterate.scan_line
#print axioms P2A.Iterate.scan_line
#print P2A.Iterate.scan_ring
#print axioms P2A.Iterate.scan_ring
#print P2A.JointAge.early
#print axioms P2A.JointAge.early
#print P2A.JointAge.late_regime
#print axioms P2A.JointAge.late_regime
#print P2A.JointAge.orbit
#print axioms P2A.JointAge.orbit
#print P2A.JointAssembly.depth_one
#print axioms P2A.JointAssembly.depth_one
#print P2A.JointAssembly.joint
#print axioms P2A.JointAssembly.joint
#print P2A.JointAssembly.powerBins
#print axioms P2A.JointAssembly.powerBins
#print P2A.JointAssembly.sampled_joint
#print axioms P2A.JointAssembly.sampled_joint
#print P2A.JointAssembly.signed_lower
#print axioms P2A.JointAssembly.signed_lower
#print P2A.JointAssembly.statistics
#print axioms P2A.JointAssembly.statistics
#print P2A.JointOrbit.finite_joint
#print axioms P2A.JointOrbit.finite_joint
#print P2A.JointOrbit.orbit
#print axioms P2A.JointOrbit.orbit
#print P2A.JointOrbit.through_iff
#print axioms P2A.JointOrbit.through_iff
#print P2A.JointOrbit.unique_index
#print axioms P2A.JointOrbit.unique_index
#print P2A.JointTransfer.eventual_zero
#print axioms P2A.JointTransfer.eventual_zero
#print P2A.JointTransfer.exponential_iff
#print axioms P2A.JointTransfer.exponential_iff
#print P2A.JointTransfer.joint_iff
#print axioms P2A.JointTransfer.joint_iff
#print P2A.JointTransfer.ring_joint
#print axioms P2A.JointTransfer.ring_joint
#print P2A.JointTransfer.statistic_bigO
#print axioms P2A.JointTransfer.statistic_bigO
#print P2A.JointTransfer.uniform_iff
#print axioms P2A.JointTransfer.uniform_iff
#print P2A.JordanGap.collision_budget
#print axioms P2A.JordanGap.collision_budget
#print P2A.JordanGap.collision_law
#print axioms P2A.JordanGap.collision_law
#print P2A.JordanGap.from_collision
#print axioms P2A.JordanGap.from_collision
#print P2A.JordanGap.horizon
#print axioms P2A.JordanGap.horizon
#print P2A.JordanGap.label_exists
#print axioms P2A.JordanGap.label_exists
#print P2A.JordanGap.least
#print axioms P2A.JordanGap.least
#print P2A.JordanGap.literal_law
#print axioms P2A.JordanGap.literal_law
#print P2A.JordanGap.no_gap
#print axioms P2A.JordanGap.no_gap
#print P2A.JordanGap.one_type
#print axioms P2A.JordanGap.one_type
#print P2A.JordanHeight.actual
#print axioms P2A.JordanHeight.actual
#print P2A.JordanHeight.blocks
#print axioms P2A.JordanHeight.blocks
#print P2A.JordanHeight.lower
#print axioms P2A.JordanHeight.lower
#print P2A.JordanHeight.upper
#print axioms P2A.JordanHeight.upper
#print P2A.LabelsClosure.base
#print axioms P2A.LabelsClosure.base
#print P2A.LabelsClosure.recoded_sofic
#print axioms P2A.LabelsClosure.recoded_sofic
#print P2A.LabelsClosure.rigidity
#print axioms P2A.LabelsClosure.rigidity
#print P2A.LabelsClosure.windows
#print axioms P2A.LabelsClosure.windows
#print P2A.LabelsReview.joint
#print axioms P2A.LabelsReview.joint
#print P2A.LabelsReview.strict_drop
#print axioms P2A.LabelsReview.strict_drop
#print P2A.LanguageDecision.bounded_test
#print axioms P2A.LanguageDecision.bounded_test
#print P2A.LanguageDecision.count_eq
#print axioms P2A.LanguageDecision.count_eq
#print P2A.LanguageDecision.orbit_client
#print axioms P2A.LanguageDecision.orbit_client
#print P2A.LanguageDecision.shift_iff
#print axioms P2A.LanguageDecision.shift_iff
#print P2A.LanguagePresentation.avoidance
#print axioms P2A.LanguagePresentation.avoidance
#print P2A.LanguagePresentation.fibres
#print axioms P2A.LanguagePresentation.fibres
#print P2A.LanguagePresentation.finite_test
#print axioms P2A.LanguagePresentation.finite_test
#print P2A.LanguagePresentation.image_sofic
#print axioms P2A.LanguagePresentation.image_sofic
#print P2A.LanguagePresentation.onto
#print axioms P2A.LanguagePresentation.onto
#print P2A.LanguagePresentation.preserve
#print axioms P2A.LanguagePresentation.preserve
#print P2A.LanguagePresentation.radius_formula
#print axioms P2A.LanguagePresentation.radius_formula
#print P2A.LanguagePresentation.resolution
#print axioms P2A.LanguagePresentation.resolution
#print P2A.LaterTail.atCut
#print axioms P2A.LaterTail.atCut
#print P2A.LaterTail.atOffset
#print axioms P2A.LaterTail.atOffset
#print P2A.LaterTail.atOne
#print axioms P2A.LaterTail.atOne
#print P2A.LaterTail.exactTail
#print axioms P2A.LaterTail.exactTail
#print P2A.LaterTail.heightEq
#print axioms P2A.LaterTail.heightEq
#print P2A.LaterTail.indexPeriod
#print axioms P2A.LaterTail.indexPeriod
#print P2A.LaterTail.indexTail
#print axioms P2A.LaterTail.indexTail
#print P2A.LaterTail.lower
#print axioms P2A.LaterTail.lower
#print P2A.LaterTail.noSuffix
#print axioms P2A.LaterTail.noSuffix
#print P2A.LaterTail.upper
#print axioms P2A.LaterTail.upper
#print P2A.LayerTrace.P_prod
#print axioms P2A.LayerTrace.P_prod
#print P2A.LayerTrace.full_product
#print axioms P2A.LayerTrace.full_product
#print P2A.LayerTrace.level_trace
#print axioms P2A.LayerTrace.level_trace
#print P2A.LayerTrace.top_add
#print axioms P2A.LayerTrace.top_add
#print P2A.Merger.layer_edge
#print axioms P2A.Merger.layer_edge
#print P2A.Merger.layer_walk
#print axioms P2A.Merger.layer_walk
#print P2A.NonresetGrowth.nonreset_growth
#print axioms P2A.NonresetGrowth.nonreset_growth
#print P2A.NonresetOrder.fraction
#print axioms P2A.NonresetOrder.fraction
#print P2A.NonresetOrder.full_radius
#print axioms P2A.NonresetOrder.full_radius
#print P2A.NonresetOrder.le_one
#print axioms P2A.NonresetOrder.le_one
#print P2A.NonresetOrder.literal
#print axioms P2A.NonresetOrder.literal
#print P2A.NonresetOrder.machine_order
#print axioms P2A.NonresetOrder.machine_order
#print P2A.NonresetOrder.stack
#print axioms P2A.NonresetOrder.stack
#print P2A.OptimalCycle.closed_rate
#print axioms P2A.OptimalCycle.closed_rate
#print P2A.OptimalCycle.cyclic
#print axioms P2A.OptimalCycle.cyclic
#print P2A.OptimalCycle.select_cycle
#print axioms P2A.OptimalCycle.select_cycle
#print P2A.OptimalCycle.slope
#print axioms P2A.OptimalCycle.slope
#print P2A.OrbitAssembly.avoid_iff
#print axioms P2A.OrbitAssembly.avoid_iff
#print P2A.OrbitAssembly.count
#print axioms P2A.OrbitAssembly.count
#print P2A.OrbitAssembly.criteria
#print axioms P2A.OrbitAssembly.criteria
#print P2A.OrbitAssembly.decide_joint
#print axioms P2A.OrbitAssembly.decide_joint
#print P2A.OrbitAssembly.finite_test
#print axioms P2A.OrbitAssembly.finite_test
#print P2A.OrbitAssembly.generation_union
#print axioms P2A.OrbitAssembly.generation_union
#print P2A.OrbitAssembly.hit
#print axioms P2A.OrbitAssembly.hit
#print P2A.OrbitAssembly.merge
#print axioms P2A.OrbitAssembly.merge
#print P2A.OrbitAssembly.return_orbit
#print axioms P2A.OrbitAssembly.return_orbit
#print P2A.OrbitCancellation.count
#print axioms P2A.OrbitCancellation.count
#print P2A.OrbitCancellation.line_criteria
#print axioms P2A.OrbitCancellation.line_criteria
#print P2A.ParryCut.entropy_rate
#print axioms P2A.ParryCut.entropy_rate
#print P2A.ParryCut.source_law
#print axioms P2A.ParryCut.source_law
#print P2A.ParryCut.stationary
#print axioms P2A.ParryCut.stationary
#print P2A.ParryCut.telescope
#print axioms P2A.ParryCut.telescope
#print P2A.PeripheralBlocks.block
#print axioms P2A.PeripheralBlocks.block
#print P2A.PeripheralBlocks.smaller
#print axioms P2A.PeripheralBlocks.smaller
#print P2A.PeripheralBlocks.uniform
#print axioms P2A.PeripheralBlocks.uniform
#print P2A.PositionWalk.maximum
#print axioms P2A.PositionWalk.maximum
#print P2A.PositionWalk.pairwise
#print axioms P2A.PositionWalk.pairwise
#print P2A.PowerCClosure.peripheral_data
#print axioms P2A.PowerCClosure.peripheral_data
#print P2A.PowerCClosure.powerC
#print axioms P2A.PowerCClosure.powerC
#print P2A.ProjectedAge.recoded
#print axioms P2A.ProjectedAge.recoded
#print P2A.ProjectedAge.threshold
#print axioms P2A.ProjectedAge.threshold
#print P2A.ProjectedAge.uniform
#print axioms P2A.ProjectedAge.uniform
#print P2A.ProjectedAge.window
#print axioms P2A.ProjectedAge.window
#print P2A.ProjectedParry.identify
#print axioms P2A.ProjectedParry.identify
#print P2A.ProjectedParry.path_mass
#print axioms P2A.ProjectedParry.path_mass
#print P2A.ProjectedParry.projected_law
#print axioms P2A.ProjectedParry.projected_law
#print P2A.ProjectedParry.spatial_mass
#print axioms P2A.ProjectedParry.spatial_mass
#print P2A.ProjectedSource.common
#print axioms P2A.ProjectedSource.common
#print P2A.ProjectedSource.coordinate
#print axioms P2A.ProjectedSource.coordinate
#print P2A.ProjectedSource.cut_inputs
#print axioms P2A.ProjectedSource.cut_inputs
#print P2A.ProjectedSource.moment_rate
#print axioms P2A.ProjectedSource.moment_rate
#print P2A.ResetPath.component_words
#print axioms P2A.ResetPath.component_words
#print P2A.ResetPath.positive_words_iff
#print axioms P2A.ResetPath.positive_words_iff
#print P2A.ResetPath.words_ambiguous
#print axioms P2A.ResetPath.words_ambiguous
#print P2A.ReturnObstruction.bounded
#print axioms P2A.ReturnObstruction.bounded
#print P2A.ReturnObstruction.fails_avoid
#print axioms P2A.ReturnObstruction.fails_avoid
#print P2A.ReturnObstruction.fails_both
#print axioms P2A.ReturnObstruction.fails_both
#print P2A.ReturnObstruction.signed
#print axioms P2A.ReturnObstruction.signed
#print P2A.RingGrowth.bijective_of_zero
#print axioms P2A.RingGrowth.bijective_of_zero
#print P2A.RingGrowth.eventually_collision_pos_iff
#print axioms P2A.RingGrowth.eventually_collision_pos_iff
#print P2A.RingGrowth.finite_bounds
#print axioms P2A.RingGrowth.finite_bounds
#print P2A.RingGrowth.loss_growth
#print axioms P2A.RingGrowth.loss_growth
#print P2A.RingGrowth.rho_eq_one
#print axioms P2A.RingGrowth.rho_eq_one
#print P2A.RingReturnLower.common_count
#print axioms P2A.RingReturnLower.common_count
#print P2A.RingReturnLower.exception_lower
#print axioms P2A.RingReturnLower.exception_lower
#print P2A.RingReturnLower.indexed_count
#print axioms P2A.RingReturnLower.indexed_count
#print P2A.RingReturnLower.return_lower
#print axioms P2A.RingReturnLower.return_lower
#print P2A.RingReturnLower.trace_lower
#print axioms P2A.RingReturnLower.trace_lower
#print P2A.RingTrace.cap_and_trace
#print axioms P2A.RingTrace.cap_and_trace
#print P2A.RingTrace.collisions_limsup
#print axioms P2A.RingTrace.collisions_limsup
#print P2A.SampleHeight.atDepth
#print axioms P2A.SampleHeight.atDepth
#print P2A.SampleHeight.counts
#print axioms P2A.SampleHeight.counts
#print P2A.SampleHeight.horizon
#print axioms P2A.SampleHeight.horizon
#print P2A.SampleHeight.identify
#print axioms P2A.SampleHeight.identify
#print P2A.SampleHeight.layers
#print axioms P2A.SampleHeight.layers
#print P2A.SampleHeight.recover
#print axioms P2A.SampleHeight.recover
#print P2A.SampleHeight.transport
#print axioms P2A.SampleHeight.transport
#print P2A.SamplePeriods.offending_layer
#print axioms P2A.SamplePeriods.offending_layer
#print P2A.SamplePeriods.sample_iff_matched
#print axioms P2A.SamplePeriods.sample_iff_matched
#print P2A.SampleReview.all_iff
#print axioms P2A.SampleReview.all_iff
#print P2A.SampleReview.as_samples
#print axioms P2A.SampleReview.as_samples
#print P2A.SampleReview.cover
#print axioms P2A.SampleReview.cover
#print P2A.SampleReview.deficit_pos
#print axioms P2A.SampleReview.deficit_pos
#print P2A.SampleReview.equivalences
#print axioms P2A.SampleReview.equivalences
#print P2A.SampleReview.horizon
#print axioms P2A.SampleReview.horizon
#print P2A.SampleReview.rates
#print axioms P2A.SampleReview.rates
#print P2A.SampleReview.separate
#print axioms P2A.SampleReview.separate
#print P2A.SampleReview.unit_time
#print axioms P2A.SampleReview.unit_time
#print P2A.Scalar.powerIdentity
#print axioms P2A.Scalar.powerIdentity
#print P2A.Scalar.powerLowerBound
#print axioms P2A.Scalar.powerLowerBound
#print P2A.SingleGap.add_gap
#print axioms P2A.SingleGap.add_gap
#print P2A.SingleGap.counts
#print axioms P2A.SingleGap.counts
#print P2A.SingleGap.dichotomy
#print axioms P2A.SingleGap.dichotomy
#print P2A.SourceAge.late
#print axioms P2A.SourceAge.late
#print P2A.SourceAge.orbit_iff
#print axioms P2A.SourceAge.orbit_iff
#print P2A.SourceAge.simultaneous
#print axioms P2A.SourceAge.simultaneous
#print P2A.SourceAge.threshold
#print axioms P2A.SourceAge.threshold
#print P2A.SourceAge.zero_age
#print axioms P2A.SourceAge.zero_age
#print P2A.SourceAvoidance.count_bound
#print axioms P2A.SourceAvoidance.count_bound
#print P2A.SourceAvoidance.moment
#print axioms P2A.SourceAvoidance.moment
#print P2A.SourceAvoidance.persists
#print axioms P2A.SourceAvoidance.persists
#print P2A.SourceAvoidance.source
#print axioms P2A.SourceAvoidance.source
#print P2A.SourceTail.exp_moment
#print axioms P2A.SourceTail.exp_moment
#print P2A.SourceTail.observed_cover
#print axioms P2A.SourceTail.observed_cover
#print P2A.SourceTail.source_tail
#print axioms P2A.SourceTail.source_tail
#print P2A.SpatialDetection.converses
#print axioms P2A.SpatialDetection.converses
#print P2A.SpatialDetection.critical_of_tail
#print axioms P2A.SpatialDetection.critical_of_tail
#print P2A.SpatialDetection.detect_input
#print axioms P2A.SpatialDetection.detect_input
#print P2A.SpatialDetection.detect_output
#print axioms P2A.SpatialDetection.detect_output
#print P2A.SpatialDetection.input_iff
#print axioms P2A.SpatialDetection.input_iff
#print P2A.SpatialDetection.output_iff
#print axioms P2A.SpatialDetection.output_iff
#print P2A.SpatialDetection.partner_iff
#print axioms P2A.SpatialDetection.partner_iff
#print P2A.SpatialTailBlocks.joint
#print axioms P2A.SpatialTailBlocks.joint
#print P2A.StableBudget.height_bounds
#print axioms P2A.StableBudget.height_bounds
#print P2A.StableBudget.maximum_eq
#print axioms P2A.StableBudget.maximum_eq
#print P2A.StableBudget.of_presentation
#print axioms P2A.StableBudget.of_presentation
#print P2A.StableCounts.FirstTail
#print axioms P2A.StableCounts.FirstTail
#print P2A.StableCounts.from_sequence
#print axioms P2A.StableCounts.from_sequence
#print P2A.StableCycle.adds
#print axioms P2A.StableCycle.adds
#print P2A.StableCycle.budget
#print axioms P2A.StableCycle.budget
#print P2A.StableCycle.cases_at
#print axioms P2A.StableCycle.cases_at
#print P2A.StableCycle.classification
#print axioms P2A.StableCycle.classification
#print P2A.StableCycle.collision_flat
#print axioms P2A.StableCycle.collision_flat
#print P2A.StableCycle.constant_height
#print axioms P2A.StableCycle.constant_height
#print P2A.StableCycle.cover
#print axioms P2A.StableCycle.cover
#print P2A.StableCycle.cyclic
#print axioms P2A.StableCycle.cyclic
#print P2A.StableCycle.endpoint_inputs
#print axioms P2A.StableCycle.endpoint_inputs
#print P2A.StableCycle.endpoint_translation
#print axioms P2A.StableCycle.endpoint_translation
#print P2A.StableCycle.exact_budget
#print axioms P2A.StableCycle.exact_budget
#print P2A.StableCycle.later_budget
#print axioms P2A.StableCycle.later_budget
#print P2A.StableCycle.minimum_mean
#print axioms P2A.StableCycle.minimum_mean
#print P2A.StableCycle.one_type
#print axioms P2A.StableCycle.one_type
#print P2A.StableCycle.order
#print axioms P2A.StableCycle.order
#print P2A.StableCycle.presents
#print axioms P2A.StableCycle.presents
#print P2A.StableCycle.strict
#print axioms P2A.StableCycle.strict
#print P2A.StableLinkOrder.chain_iff
#print axioms P2A.StableLinkOrder.chain_iff
#print P2A.StableLinkOrder.link_add
#print axioms P2A.StableLinkOrder.link_add
#print P2A.StableLinkOrder.recover
#print axioms P2A.StableLinkOrder.recover
#print P2A.StableLinkOrder.zero_irrefl
#print axioms P2A.StableLinkOrder.zero_irrefl
#print P2A.StableLinkOrder.zero_trans
#print axioms P2A.StableLinkOrder.zero_trans
#print P2A.StablePeriodReview.adjacent
#print axioms P2A.StablePeriodReview.adjacent
#print P2A.StablePeriodReview.adjacentShift
#print axioms P2A.StablePeriodReview.adjacentShift
#print P2A.StablePeriodReview.atDepth
#print axioms P2A.StablePeriodReview.atDepth
#print P2A.StablePeriodReview.atOne
#print axioms P2A.StablePeriodReview.atOne
#print P2A.StablePeriodReview.bounded
#print axioms P2A.StablePeriodReview.bounded
#print P2A.StablePeriodReview.ceiling
#print axioms P2A.StablePeriodReview.ceiling
#print P2A.StablePeriodReview.combined
#print axioms P2A.StablePeriodReview.combined
#print P2A.StablePeriodReview.graphLaw
#print axioms P2A.StablePeriodReview.graphLaw
#print P2A.StablePeriodReview.reduceJump
#print axioms P2A.StablePeriodReview.reduceJump
#print P2A.StableRemainder.bounds
#print axioms P2A.StableRemainder.bounds
#print P2A.StableRemainder.budget_bounds
#print axioms P2A.StableRemainder.budget_bounds
#print P2A.StableTypes.match_types
#print axioms P2A.StableTypes.match_types
#print P2A.StableTypes.of_tail
#print axioms P2A.StableTypes.of_tail
#print P2A.StableTypes.stable_types
#print axioms P2A.StableTypes.stable_types
#print P2A.SuffixMaximum.least
#print axioms P2A.SuffixMaximum.least
#print P2A.SuffixMaximum.lower
#print axioms P2A.SuffixMaximum.lower
#print P2A.SuffixMaximum.tail
#print axioms P2A.SuffixMaximum.tail
#print P2A.SuffixMaximum.term_zero
#print axioms P2A.SuffixMaximum.term_zero
#print P2A.SuffixMaximum.upper
#print axioms P2A.SuffixMaximum.upper
#print P2A.SuffixReach.suffix
#print axioms P2A.SuffixReach.suffix
#print P2A.SynchronousLabels.closed_intersection
#print axioms P2A.SynchronousLabels.closed_intersection
#print P2A.SynchronousLabels.cyclic_radius
#print axioms P2A.SynchronousLabels.cyclic_radius
#print P2A.SynchronousLabels.large_multiples
#print axioms P2A.SynchronousLabels.large_multiples
#print P2A.TailLanguage.component_eq
#print axioms P2A.TailLanguage.component_eq
#print P2A.TailThreshold.independent
#print axioms P2A.TailThreshold.independent
#print P2A.TailThreshold.links
#print axioms P2A.TailThreshold.links
#print P2A.TailThreshold.shifted
#print axioms P2A.TailThreshold.shifted
#print P2A.TailThreshold.specified
#print axioms P2A.TailThreshold.specified
#print P2A.TailThreshold.type_unique
#print axioms P2A.TailThreshold.type_unique
#print P2A.TailTranslation.budget_period
#print axioms P2A.TailTranslation.budget_period
#print P2A.TailTranslation.period
#print axioms P2A.TailTranslation.period
#print P2A.TailTranslation.stabilizes
#print axioms P2A.TailTranslation.stabilizes
#print P2A.TransitivePoint.exists_point
#print axioms P2A.TransitivePoint.exists_point
#print P2A.TransitivePoint.sofic
#print axioms P2A.TransitivePoint.sofic
#print P2A.TransitivePoint.universal
#print axioms P2A.TransitivePoint.universal
#print P2A.TypeLinks.independent
#print axioms P2A.TypeLinks.independent
#print P2A.TypeLinks.links
#print axioms P2A.TypeLinks.links
#print P2A.UniformPeriods.errors
#print axioms P2A.UniformPeriods.errors
#print P2A.UniformPeriods.first_dvd
#print axioms P2A.UniformPeriods.first_dvd
#print P2A.UniformPeriods.of_blocks
#print axioms P2A.UniformPeriods.of_blocks
#print P2A.UniformPeriods.uniform_iff
#print axioms P2A.UniformPeriods.uniform_iff
#print P2A.UniformPeriods.unique_row
#print axioms P2A.UniformPeriods.unique_row
#print P2A.WalkGrowth.height_pos
#print axioms P2A.WalkGrowth.height_pos
#print P2A.WalkGrowth.lower
#print axioms P2A.WalkGrowth.lower
#print P2A.WalkGrowth.upper
#print axioms P2A.WalkGrowth.upper
#print P2A.Walks.path_bounds
#print axioms P2A.Walks.path_bounds
#print P2A.RingTrace.collisionSeq_width
#print axioms P2A.RingTrace.collisionSeq_width
#print P2A.PeriodSupport.eventually_trace_pos_iff
#print axioms P2A.PeriodSupport.eventually_trace_pos_iff
#print P2A.NonresetGrowth.zero_radius_nonreset
#print axioms P2A.NonresetGrowth.zero_radius_nonreset
#print P2A.RingTrace.collisionSeq_zero
#print axioms P2A.RingTrace.collisionSeq_zero
#print P2A.LayerTrace.factor_level
#print axioms P2A.LayerTrace.factor_level
#print P2A.LayerTrace.P_zero
#print axioms P2A.LayerTrace.P_zero
#print P2A.LayerTrace.level_add
#print axioms P2A.LayerTrace.level_add
#print P2A.JointAssembly.joint_iff_small
#print axioms P2A.JointAssembly.joint_iff_small
#print P2A.JointAssembly.small_avoids
#print axioms P2A.JointAssembly.small_avoids
#print P2A.JointAssembly.avoid_bins
#print axioms P2A.JointAssembly.avoid_bins
#print P2A.JointAssembly.bins_joint
#print axioms P2A.JointAssembly.bins_joint
#print P2A.JointAssembly.not_avoid_iff
#print axioms P2A.JointAssembly.not_avoid_iff
#print P2A.CriticalSequence.count
#print axioms P2A.CriticalSequence.count
#print P2A.IntervalLift.first_row
#print axioms P2A.IntervalLift.first_row
#print P2A.IntervalChains.retained_iff
#print axioms P2A.IntervalChains.retained_iff
#print P2A.IntervalChains.transport
#print axioms P2A.IntervalChains.transport
#print P2A.LiftChains.attains_iff_walk
#print axioms P2A.LiftChains.attains_iff_walk
#print P2A.LiftChains.exact_maximum
#print axioms P2A.LiftChains.exact_maximum
#print P2A.JordanGap.actual
#print axioms P2A.JordanGap.actual
#print P2A.JordanGap.rate
#print axioms P2A.JordanGap.rate
#print P2A.UniformPeriods.forward
#print axioms P2A.UniformPeriods.forward
#print P2A.UniformPeriods.reverse
#print axioms P2A.UniformPeriods.reverse
#print P2A.JordanGap.diagonal_iff
#print axioms P2A.JordanGap.diagonal_iff
#print P2A.JordanGap.literal_iff
#print axioms P2A.JordanGap.literal_iff
#print P2A.JordanGap.gap_law
#print axioms P2A.JordanGap.gap_law
#print P2A.JordanGap.place
#print axioms P2A.JordanGap.place
#print P2A.JordanGap.add
#print axioms P2A.JordanGap.add
#print P2A.JordanGap.literal
#print axioms P2A.JordanGap.literal
#print P2A.JordanGap.collision_layers
#print axioms P2A.JordanGap.collision_layers
#print P2A.JordanGap.all_depths
#print axioms P2A.JordanGap.all_depths
#print P2A.PowerCClosure.sample_iff_through
#print axioms P2A.PowerCClosure.sample_iff_through
#print P2A.SpatialTailBlocks.exists_tail
#print axioms P2A.SpatialTailBlocks.exists_tail
#print P2A.SpatialTailBlocks.languages
#print axioms P2A.SpatialTailBlocks.languages
#print P2A.LanguageDecision.generations_iff
#print axioms P2A.LanguageDecision.generations_iff
#print P2A.OrbitAssembly.test_iff
#print axioms P2A.OrbitAssembly.test_iff
#print P2A.ProjectedParry.projection
#print axioms P2A.ProjectedParry.projection
#print P2A.ProjectedParry.scan_law
#print axioms P2A.ProjectedParry.scan_law
#print P2A.SourceAge.positive
#print axioms P2A.SourceAge.positive
#print P2A.SourceAge.age
#print axioms P2A.SourceAge.age
#print P2A.SourceAge.all_cuts
#print axioms P2A.SourceAge.all_cuts
#print P2A.StableCounts.bound_iff
#print axioms P2A.StableCounts.bound_iff
#print P2A.StableTypes.card_eq
#print axioms P2A.StableTypes.card_eq
#print P2A.TypeLinks.link_test
#print axioms P2A.TypeLinks.link_test
#print P2A.StableCycle.ranked
#print axioms P2A.StableCycle.ranked
#print P2A.StableCycle.cardinality
#print axioms P2A.StableCycle.cardinality
#print P2A.StableCycle.infimum
#print axioms P2A.StableCycle.infimum
#print P2A.StableCycle.gap_link
#print axioms P2A.StableCycle.gap_link
#print P2A.StableCycle.gap_cost
#print axioms P2A.StableCycle.gap_cost
#print P2A.EndpointRates.uniform_lower
#print axioms P2A.EndpointRates.uniform_lower
#print P2A.ChainPeriod.compare_cycles
#print axioms P2A.ChainPeriod.compare_cycles
#print P2A.ChainPeriod.attainment
#print axioms P2A.ChainPeriod.attainment
#print P2A.EndpointRates.finite_width
#print axioms P2A.EndpointRates.finite_width
#print P2A.ChainPeriod.from_counts
#print axioms P2A.ChainPeriod.from_counts
#print P2A.ChainPeriod.from_layers
#print axioms P2A.ChainPeriod.from_layers
#print P2A.ChainPeriod.period_at
#print axioms P2A.ChainPeriod.period_at
#print P2A.FinalAssembly.jointOrbit
#print axioms P2A.FinalAssembly.jointOrbit
#print ScanClient.first
#print axioms ScanClient.first
#print P2A.PositionWalk.free
#print axioms P2A.PositionWalk.free
#print P2A.PositionWalk.StrictZero
#print axioms P2A.PositionWalk.StrictZero
#print P2A.PositionWalk.rank
#print axioms P2A.PositionWalk.rank
#print P2A.PositionWalk.ranked
#print axioms P2A.PositionWalk.ranked
#print P2A.BudgetWalk.Ranked
#print axioms P2A.BudgetWalk.Ranked
#print P2A.CycleRemoval.Simple
#print axioms P2A.CycleRemoval.Simple
#print P2A.ChainPeriod.Optimum
#print axioms P2A.ChainPeriod.Optimum
#print P2A.EndpointRates.fastSet
#print axioms P2A.EndpointRates.fastSet
#print P2A.ProjectedParry.Process
#print axioms P2A.ProjectedParry.Process
#print P2A.SourceAge.NoReturn
#print axioms P2A.SourceAge.NoReturn
#print P2A.CriticalImage.outputs
#print axioms P2A.CriticalImage.outputs
#print P2A.CriticalUnion.family
#print axioms P2A.CriticalUnion.family
#print P2A.CriticalLift.TerminalOver
#print axioms P2A.CriticalLift.TerminalOver
#print P2A.StableCycle.Flat
#print axioms P2A.StableCycle.Flat
