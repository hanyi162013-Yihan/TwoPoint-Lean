import TwoPoint

open Lean in
run_cmd do
  let e ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for mod in e.header.moduleNames, data in e.header.moduleData do
    if (`TwoPoint).isPrefixOf mod then
      modules := modules + 1
      for info in data.constants do
        if info.isAxiom then
          throwError "Local axiom {info.name}"
        let deps ← Lean.collectAxioms info.name
        for dep in deps do
          if !([ ``propext, ``Classical.choice, ``Quot.sound ].contains dep) then
            throwError "Disallowed axiom {dep} in {info.name}"
        total := total + 1
  if total == 0 then throwError "No project declarations found"
  logInfo m!"Audited {total} declarations, including generated declarations, in {modules} modules."

#print axioms TwoPoint.from_columns
#print axioms TwoPoint.full_from_tests
#check TwoPoint.from_columns
#check TwoPoint.full_from_tests
#print axioms TwoPoint.gap_iff_consecutive
#print axioms TwoPoint.weighted_decoupling
#print axioms TwoPoint.frequency_box
#print axioms TwoPoint.random_widths
#print axioms TwoPoint.gaussian_energy
#print axioms TwoPoint.norm_bound
#print axioms TwoPoint.full_from_columns
#check TwoPoint.full_from_columns
#print axioms TwoPoint.Paper.from_columns
#print axioms TwoPoint.macro_tail
#print axioms TwoPoint.Sample.lemma92
#print axioms TwoPoint.frequency_integral_two
#print axioms TwoPoint.lemma93
#print axioms TwoPoint.lemma94_rectangular
#print axioms TwoPoint.lemma94_symmetric
#print axioms TwoPoint.stable_tail
#print axioms TwoPoint.lemma101
#print axioms TwoPoint.uniform_maps
#print axioms TwoPoint.lemma102
#check TwoPoint.lemma102
#print axioms TwoPoint.EntryLaw.common_dilation
#print axioms TwoPoint.EntryLaw.vector_decay
#print axioms TwoPoint.EntryLaw.lazy_torus
#print axioms TwoPoint.linear_ball
#print axioms TwoPoint.joint_ball
#print axioms TwoPoint.linear_laplace
#print axioms TwoPoint.restricted_decay
#print axioms TwoPoint.small_restriction
#print axioms TwoPoint.Sample.deletion_law
#print axioms TwoPoint.Sample.minorEvent_closed
#print axioms TwoPoint.Sample.row_witness
#print axioms TwoPoint.minor_bound
#print axioms TwoPoint.like_of_arithmetic
#check TwoPoint.like_of_arithmetic
#print axioms TwoPoint.Sample.span_bad_measurable
#print axioms TwoPoint.exchange_spans
#print axioms TwoPoint.EntryLaw.forcing_marginal
#print axioms TwoPoint.mask_tail
#print axioms TwoPoint.EntryLaw.forcing_upper
#print axioms TwoPoint.EntryLaw.forcing_zero
#print axioms TwoPoint.lemma32
#check TwoPoint.lemma32
#print axioms TwoPoint.column_decoupling
#print axioms TwoPoint.averaged_phase
#print axioms TwoPoint.Sample.phase_estimate
#print axioms TwoPoint.Sample.lemma33_one
#print axioms TwoPoint.Sample.lemma33_two
#check TwoPoint.Sample.lemma33_two
#print axioms TwoPoint.Sample.resolvent_opNorm
#print axioms TwoPoint.Sample.resolvent_response
#print axioms TwoPoint.Sample.deletedData_law
#print axioms TwoPoint.Sample.test_quadratic
#print axioms TwoPoint.Sample.test_linear
#print axioms TwoPoint.Sample.distance_measurable
#print axioms TwoPoint.Sample.pair_deletion
#print axioms TwoPoint.Sample.column_one
#print axioms TwoPoint.Sample.column_two
#print axioms TwoPoint.kernel_decay
#print axioms TwoPoint.kernel_axis
#print axioms TwoPoint.Sample.macro_two
#print axioms TwoPoint.Sample.boxes_one
#print axioms TwoPoint.Sample.boxes_two
#print axioms TwoPoint.Sample.bounded_one
#print axioms TwoPoint.Sample.bounded_two
#check TwoPoint.Sample.bounded_two
#print axioms TwoPoint.Sample.linear_both
#print axioms TwoPoint.fiber_residual
#print axioms TwoPoint.ColumnSetup.seed
#print axioms TwoPoint.ColumnSetup.equal
#print axioms TwoPoint.Paper.full_from_structure
#check TwoPoint.Paper.full_from_structure
#print axioms TwoPoint.diffuse_ball
#print axioms TwoPoint.diffuse_symmetric
#print axioms TwoPoint.lemma21
#print axioms TwoPoint.Paper.full_from_arithmetic
#print axioms TwoPoint.Prices.averaged
#print axioms TwoPoint.ArithmeticInput.paper
#print axioms TwoPoint.Sample.bulk_width
#check TwoPoint.lemma21
#check TwoPoint.Paper.full_from_arithmetic
#check TwoPoint.ArithmeticInput.paper
#print axioms TwoPoint.WindowCounts.starting_scale
#print axioms TwoPoint.BulkCharges.prices
#print axioms TwoPoint.BulkCharges.seed
#print axioms TwoPoint.ArithmeticInput.columns
#print axioms TwoPoint.Paper.from_structure
#print axioms TwoPoint.EntryLaw.square_mgf
#print axioms TwoPoint.RealForm.quad_mgf
#print axioms TwoPoint.RealForm.quad_upper
#check TwoPoint.Paper.from_structure
#print axioms TwoPoint.hanson_wright
#print axioms TwoPoint.Sample.trace_comparison
#print axioms TwoPoint.Sample.diag_identity
#print axioms TwoPoint.Sample.form_measurable
#print axioms TwoPoint.Sample.row_error_tail
#print axioms TwoPoint.Interior.bounds
#print axioms TwoPoint.Sample.first_failure_tail
#print axioms TwoPoint.Sample.descent
#print axioms TwoPoint.lemma41
#print axioms TwoPoint.Paper.lemma41
#print axioms TwoPoint.Paper.from_arithmetic
#print axioms TwoPoint.translated_rank
#print axioms TwoPoint.lemma111
#print axioms TwoPoint.EntryLaw.projection_budget
#check TwoPoint.Paper.lemma41
#check TwoPoint.Paper.from_arithmetic
#print axioms TwoPoint.theorem112
#print axioms TwoPoint.joint_projection_small_ball
#print axioms TwoPoint.proposition113
#print axioms TwoPoint.RectangleControl.singular
#print axioms TwoPoint.gaussian_deficit
#print axioms TwoPoint.RectangleControl.deficit_average
#check TwoPoint.proposition113
#print axioms TwoPoint.frameWeight_sq
#print axioms TwoPoint.RectangleControl.fixed_moment
#print axioms TwoPoint.lemma123
#print axioms TwoPoint.RectangleControl.proposition124
#print axioms TwoPoint.lemma121
#print axioms TwoPoint.lemma122
#print axioms TwoPoint.RectangleControl.lemma125
#print axioms TwoPoint.Sample.near_equation_bound
#print axioms TwoPoint.RectangleControl.upper_nets
#print axioms TwoPoint.grid_cover
#print axioms TwoPoint.CountingPlan.count_spans
#print axioms TwoPoint.theorem31
#print axioms TwoPoint.arithmetic_input
#print axioms TwoPoint.results
#print axioms TwoPoint.Paper.statements
#print axioms TwoPoint.shifted_singular
#print axioms TwoPoint.Paper.least_eq_infDist
#print axioms TwoPoint.Paper.atShift_eq_d
#print axioms TwoPoint.Paper.proposition11
#print axioms TwoPoint.Paper.proposition11_bounded
#print axioms TwoPoint.Paper.theorem12
#print axioms TwoPoint.Paper.corollary13
#print axioms TwoPoint.Paper.theorem14
#print axioms TwoPoint.Paper.corollary15
#print axioms TwoPoint.Paper.corollary15_full
#print axioms TwoPoint.Paper.repeated_eq
#print axioms TwoPoint.Paper.corollary15_simple
#print axioms TwoPoint.Paper.corollary16
#check TwoPoint.theorem31
#check TwoPoint.Paper.statements
#print TwoPoint.Paper.Statements
#check TwoPoint.Paper.theorem12
#check TwoPoint.Paper.corollary15_simple
#print axioms TwoPoint.measurable_sorted
#print axioms TwoPoint.Paper.measurable_singular
#print axioms TwoPoint.Paper.measurable_d
#print axioms TwoPoint.Paper.measurable_gapEvent
#print axioms TwoPoint.Paper.measurable_relation
#print axioms TwoPoint.Paper.measurable_repeated
#print axioms TwoPoint.Paper.transfer_pair
#print axioms TwoPoint.Paper.transfer_simple
#print axioms TwoPoint.upper_root
#print axioms TwoPoint.Paper.local_semicircle
#print axioms TwoPoint.Paper.lemma21
#print axioms TwoPoint.Paper.theorem31
#print axioms TwoPoint.Paper.lemma32
#print axioms TwoPoint.Paper.proposition61
#print axioms TwoPoint.Paper.proposition61_bounded
#print axioms TwoPoint.Paper.proposition62
#print axioms TwoPoint.Paper.lemma81
#print axioms TwoPoint.Paper.gapMin_eq_zero
#print axioms TwoPoint.Paper.gapMin_empty
#print axioms TwoPoint.Paper.gapMin_bulk
#print axioms TwoPoint.Paper.gapMin_full
#print axioms TwoPoint.Paper.one_interval
#print axioms TwoPoint.Paper.separated_pair
#print axioms TwoPoint.Paper.stretched_pair
#print axioms TwoPoint.Paper.moving_gap
#print axioms TwoPoint.Paper.moving_relation
#print axioms TwoPoint.Truncation.lemma71
#print axioms TwoPoint.Truncation.lemma72
#print axioms TwoPoint.Paper.draw_entry
#print axioms TwoPoint.Paper.iid_pair
#print axioms TwoPoint.Paper.bernoulli_simple
#print axioms TwoPoint.Paper.direct_full
#print axioms TwoPoint.Paper.direct_gap
#print axioms TwoPoint.Paper.direct_simple
#check TwoPoint.Paper.local_semicircle
#check TwoPoint.Paper.gapMin_full
#check TwoPoint.Paper.iid_pair
#check TwoPoint.Paper.bernoulli_simple
#check TwoPoint.Paper.direct_simple

-- Inspect the actual proof terms, independently of which modules were imported.
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``TwoPoint.Paper.direct_simple, ``TwoPoint.Paper.direct_gap]
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      if let some proof := info.value? true then
        for d in proof.getUsedConstants do
          if (`TwoPoint).isPrefixOf d || (`_private.TwoPoint).isPrefixOf d then
            todo := d :: todo
  for d in [``TwoPoint.theorem31, ``TwoPoint.lemma21] do
    unless seen.contains d do throwError "Missing dependency {d}"
  for d in [``TwoPoint.lemma41, ``TwoPoint.Paper.lemma41, ``TwoPoint.Paper.statements,
            ``TwoPoint.Paper.local_semicircle, ``TwoPoint.bootstrap] do
    if seen.contains d then throwError "Unexpected dependency {d}"
  logInfo "Direct gap and simplicity proofs use Theorem 3.1 and Lemma 2.1. No reference to Lemma 4.1, (4.2) or the bootstrap."

-- Revision of December 30. Print the hypotheses as well as the axioms.
#check TwoPoint.Uniform.proposition17
#check TwoPoint.Uniform.bulk_factorial
#check TwoPoint.Uniform.lemma22
#check TwoPoint.Uniform.lemma24_count
#check TwoPoint.Uniform.lemma24_moment
#check TwoPoint.Uniform.factorial_of_regular
#check TwoPoint.Uniform.theorem14_of_windows
#check TwoPoint.Uniform.proposition11_of_windows
#check TwoPoint.Uniform.theorem12_of_windows
#check TwoPoint.Uniform.corollary13_of_windows
#check TwoPoint.Uniform.corollary15_of_windows
#check TwoPoint.Uniform.corollary16_of_windows
#print axioms TwoPoint.Uniform.proposition17
#print axioms TwoPoint.Uniform.lemma24_moment
#print axioms TwoPoint.Uniform.factorial_of_regular
#check TwoPoint.Uniform.Plane.lemma41
#check TwoPoint.Uniform.factorial_of_decay
#print axioms TwoPoint.Uniform.Plane.lemma41
#print axioms TwoPoint.Uniform.factorial_of_decay
#check TwoPoint.Uniform.joint_identity
#check TwoPoint.Uniform.uniform_joint
#check TwoPoint.Uniform.proposition32_of_restriction
#print axioms TwoPoint.Uniform.joint_identity
#print axioms TwoPoint.Uniform.proposition32_of_restriction
#check TwoPoint.Uniform.monic_tail
#check TwoPoint.Uniform.proposition63
#print axioms TwoPoint.Uniform.monic_tail
#print axioms TwoPoint.Uniform.proposition63
#check TwoPoint.Uniform.Many.level_cover
#check TwoPoint.Uniform.Many.all_estimate
#check TwoPoint.Uniform.weighted_restriction
#check TwoPoint.Uniform.theorem21
#check TwoPoint.Uniform.proposition32
#print axioms TwoPoint.Uniform.theorem21
#print axioms TwoPoint.Uniform.proposition32
#check TwoPoint.Uniform.Fresnel.scalar_kernel
#check TwoPoint.Uniform.Fresnel.Control.iterate
#check TwoPoint.Uniform.Fresnel.family
#check TwoPoint.Uniform.Fresnel.weighted_control
#check TwoPoint.Uniform.Fresnel.lemma31
#print axioms TwoPoint.Uniform.Fresnel.Control.iterate
#print axioms TwoPoint.Uniform.Fresnel.family
#print axioms TwoPoint.Uniform.Fresnel.weighted_control
#print axioms TwoPoint.Uniform.Fresnel.lemma31

#check TwoPoint.Uniform.Fresnel.collected_bound
#print axioms TwoPoint.Uniform.Fresnel.collected_bound
#check TwoPoint.Uniform.Selection.estimate
#print axioms TwoPoint.Uniform.Selection.estimate
#check TwoPoint.Uniform.fourier_at
#print axioms TwoPoint.Uniform.fourier_at
#check TwoPoint.Uniform.fourier_input
#print axioms TwoPoint.Uniform.fourier_input
#check TwoPoint.Uniform.regular_values
#print axioms TwoPoint.Uniform.regular_values
#check TwoPoint.Uniform.disjoint_windows
#print axioms TwoPoint.Uniform.disjoint_windows
#check TwoPoint.Uniform.factorial_bound
#print axioms TwoPoint.Uniform.factorial_bound
#check TwoPoint.Uniform.proposition11
#print axioms TwoPoint.Uniform.proposition11
#check TwoPoint.Uniform.theorem12
#print axioms TwoPoint.Uniform.theorem12
#check TwoPoint.Uniform.corollary13
#print axioms TwoPoint.Uniform.corollary13
#check TwoPoint.Uniform.theorem14
#print axioms TwoPoint.Uniform.theorem14
#check TwoPoint.Uniform.corollary15
#print axioms TwoPoint.Uniform.corollary15
#check TwoPoint.Uniform.corollary15_simple
#print axioms TwoPoint.Uniform.corollary15_simple
#check TwoPoint.Uniform.corollary16
#print axioms TwoPoint.Uniform.corollary16

#check TwoPoint.Uniform.lemma23
#print axioms TwoPoint.Uniform.lemma23
#check TwoPoint.Uniform.SchurEstimates
#print TwoPoint.Uniform.SchurEstimates
#check TwoPoint.Uniform.Q_spectral
#print axioms TwoPoint.Uniform.Q_spectral
#check TwoPoint.Uniform.D_spectral
#print axioms TwoPoint.Uniform.D_spectral
#check TwoPoint.Uniform.kStar_spectral
#print axioms TwoPoint.Uniform.kStar_spectral
#check TwoPoint.Uniform.oneStar_moment
#print axioms TwoPoint.Uniform.oneStar_moment
#check TwoPoint.Uniform.Line.lemma41
#print axioms TwoPoint.Uniform.Line.lemma41
#check TwoPoint.Uniform.Fresnel.lemma31_lists
#print axioms TwoPoint.Uniform.Fresnel.lemma31_lists
#check TwoPoint.Uniform.Fresnel.equation34
#print axioms TwoPoint.Uniform.Fresnel.equation34
#check TwoPoint.Uniform.Signs.triple_probability
#print axioms TwoPoint.Uniform.Signs.triple_probability
#check TwoPoint.Uniform.Signs.three_null
#print axioms TwoPoint.Uniform.Signs.three_null
#check TwoPoint.Uniform.Signs.bernoulli_obstruction
#print axioms TwoPoint.Uniform.Signs.bernoulli_obstruction
#check TwoPoint.Uniform.transfer_factorial
#print axioms TwoPoint.Uniform.transfer_factorial
#check TwoPoint.Uniform.transfer_distinctHit
#print axioms TwoPoint.Uniform.transfer_distinctHit
#check TwoPoint.Uniform.transfer_affine
#print axioms TwoPoint.Uniform.transfer_affine
#check TwoPoint.Uniform.count_event
#print axioms TwoPoint.Uniform.count_event
#check TwoPoint.Uniform.coincident
#print axioms TwoPoint.Uniform.coincident
#print TwoPoint.Uniform.Statements
#check TwoPoint.Uniform.statements
#print axioms TwoPoint.Uniform.statements
