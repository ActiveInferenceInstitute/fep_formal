import ThresholdChecks

#print axioms InformationPrice.h
#print axioms InformationPrice.binaryH
#print axioms InformationPrice.term
#print axioms InformationPrice.kl
#print axioms InformationPrice.w
#print axioms InformationPrice.value
#print axioms InformationPrice.rowGain
#print axioms InformationPrice.term_split
#print axioms InformationPrice.term_strict
#print axioms InformationPrice.term_ge
#print axioms InformationPrice.kl_self
#print axioms InformationPrice.kl_pos
#print axioms InformationPrice.kl_nonneg
#print axioms InformationPrice.kl_zero_iff
#print axioms InformationPrice.w_bounds
#print axioms InformationPrice.w_ratio
#print axioms InformationPrice.logs
#print axioms InformationPrice.row_identity
#print axioms InformationPrice.row_bound
#print axioms InformationPrice.Channel
#print axioms InformationPrice.p
#print axioms InformationPrice.e0
#print axioms InformationPrice.e1
#print axioms InformationPrice.error
#print axioms InformationPrice.x0
#print axioms InformationPrice.x1
#print axioms InformationPrice.condH
#print axioms InformationPrice.info
#print axioms InformationPrice.condKL
#print axioms InformationPrice.mass_bounds
#print axioms InformationPrice.p_bounds
#print axioms InformationPrice.ratio_bounds
#print axioms InformationPrice.rows
#print axioms InformationPrice.cell_info
#print axioms InformationPrice.info_identity
#print axioms InformationPrice.weighted_kl
#print axioms InformationPrice.kl_half
#print axioms InformationPrice.info_nonneg
#print axioms InformationPrice.condKL_nonneg
#print axioms InformationPrice.condKL_zero_iff
#print axioms InformationPrice.channel_identity
#print axioms InformationPrice.forecast
#print axioms InformationPrice.forecast_identity
#print axioms InformationPrice.forecast_bounds
#print axioms InformationPrice.ambiguity
#print axioms InformationPrice.ambiguity_identity
#print axioms InformationPrice.cost
#print axioms InformationPrice.blind
#print axioms InformationPrice.blind_info
#print axioms InformationPrice.blind_cost
#print axioms InformationPrice.best
#print axioms InformationPrice.best_bounds
#print axioms InformationPrice.three_point
#print axioms InformationPrice.projection_bound
#print axioms InformationPrice.projection_optimal
#print axioms InformationPrice.benchmark
#print axioms InformationPrice.blind_benchmark
#print axioms InformationPrice.gap
#print axioms InformationPrice.gain
#print axioms InformationPrice.gap_bounds
#print axioms InformationPrice.sensor_identity
#print axioms InformationPrice.sensor_bound
#print axioms InformationPrice.w_lt_half
#print axioms InformationPrice.value_pos
#print axioms InformationPrice.condKL_match
#print axioms InformationPrice.best_half
#print axioms InformationPrice.sharp
#print axioms InformationPrice.symmetric
#print axioms InformationPrice.symmetric_gain
#print axioms InformationPrice.neutral_optimum
#print axioms InformationPrice.preference
#print axioms InformationPrice.preference_bounds
#print axioms InformationPrice.preference_half
#print axioms InformationPrice.priced_sensor
#print axioms SensorCutoff.term_upper
#print axioms SensorCutoff.binary_upper
#print axioms SensorCutoff.posterior
#print axioms SensorCutoff.posterior_bounds
#print axioms SensorCutoff.forecast_residual
#print axioms SensorCutoff.posterior_residual
#print axioms SensorCutoff.coefficient
#print axioms SensorCutoff.residual_sum
#print axioms SensorCutoff.step
#print axioms SensorCutoff.step_bounds
#print axioms SensorCutoff.positive_slack
#print axioms SensorCutoff.j
#print axioms SensorCutoff.start
#print axioms SensorCutoff.k
#print axioms SensorCutoff.tilt
#print axioms SensorCutoff.cut
#print axioms SensorCutoff.tilt_eq
#print axioms SensorCutoff.k_eq
#print axioms SensorCutoff.tilt_bounds
#print axioms SensorCutoff.h_bounds
#print axioms SensorCutoff.k_bounds
#print axioms SensorCutoff.cut_bounds
#print axioms SensorCutoff.high_preference
#print axioms SensorCutoff.log_odds
#print axioms SensorCutoff.high_gap
#print axioms SensorCutoff.zOf
#print axioms SensorCutoff.ambiguity_saving
#print axioms SensorCutoff.info_split
#print axioms SensorCutoff.priced_ambiguity
#print axioms SensorCutoff.reduction
#print axioms SensorCutoff.posterior_form
#print axioms SensorCutoff.upper_refined
#print axioms SensorCutoff.upper
#print axioms SensorCutoff.strictly_losing
#print axioms SensorCutoff.valid_rows
#print axioms SensorCutoff.trial
#print axioms SensorCutoff.trial_rows
#print axioms SensorCutoff.trial_lower
#print axioms SensorCutoff.positive_trial
#print axioms SensorCutoff.wins
#print axioms SensorCutoff.cutoff
#print axioms SensorCutoff.strict_cutoff
#print axioms SensorCutoff.lower_endpoint
#print axioms SensorCutoff.upper_endpoint
#print axioms SensorCutoff.extreme_tilt
#print axioms SensorCutoff.constantZero
#print axioms SensorCutoff.blind_tie
#print axioms SensorCutoff.unique_tie
#print axioms SensorCutoff.open_boundary
#print axioms SensorCutoff.unit_threshold
#print axioms SensorCutoff.unit_cutoff

#check SensorCutoff.term_upper
#check SensorCutoff.binary_upper
#check SensorCutoff.posterior_bounds
#check SensorCutoff.forecast_residual
#check SensorCutoff.posterior_residual
#check SensorCutoff.residual_sum
#check SensorCutoff.step_bounds
#check SensorCutoff.positive_slack
#check SensorCutoff.tilt_eq
#check SensorCutoff.k_eq
#check SensorCutoff.tilt_bounds
#check SensorCutoff.h_bounds
#check SensorCutoff.k_bounds
#check SensorCutoff.cut_bounds
#check SensorCutoff.high_preference
#check SensorCutoff.log_odds
#check SensorCutoff.high_gap
#check SensorCutoff.ambiguity_saving
#check SensorCutoff.info_split
#check SensorCutoff.priced_ambiguity
#check SensorCutoff.reduction
#check SensorCutoff.posterior_form
#check SensorCutoff.upper_refined
#check SensorCutoff.upper
#check SensorCutoff.strictly_losing
#check SensorCutoff.valid_rows
#check SensorCutoff.trial_rows
#check SensorCutoff.trial_lower
#check SensorCutoff.positive_trial
#check SensorCutoff.cutoff
#check SensorCutoff.strict_cutoff
#check SensorCutoff.lower_endpoint
#check SensorCutoff.upper_endpoint
#check SensorCutoff.extreme_tilt
#check SensorCutoff.blind_tie
#check SensorCutoff.unique_tie
#check SensorCutoff.open_boundary
#check SensorCutoff.unit_threshold
#check SensorCutoff.unit_cutoff
