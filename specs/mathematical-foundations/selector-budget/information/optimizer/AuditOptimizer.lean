import OptimizerChecks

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
#print axioms PricedOptimizer.z
#print axioms PricedOptimizer.logit
#print axioms PricedOptimizer.loss
#print axioms PricedOptimizer.Fits
#print axioms PricedOptimizer.Tilt
#print axioms PricedOptimizer.entropy_kl
#print axioms PricedOptimizer.collect
#print axioms PricedOptimizer.split_score
#print axioms PricedOptimizer.loss_control
#print axioms PricedOptimizer.slope
#print axioms PricedOptimizer.regret
#print axioms PricedOptimizer.recover
#print axioms PricedOptimizer.unique_optimum
#print axioms PricedOptimizer.width
#print axioms PricedOptimizer.err
#print axioms PricedOptimizer.width_bounds
#print axioms PricedOptimizer.denom
#print axioms PricedOptimizer.err_hi
#print axioms PricedOptimizer.err_strict
#print axioms PricedOptimizer.err_range
#print axioms PricedOptimizer.err_ratio
#print axioms PricedOptimizer.tilt_of_bracket
#print axioms PricedOptimizer.mass
#print axioms PricedOptimizer.balance
#print axioms PricedOptimizer.balance_cont
#print axioms PricedOptimizer.balance_ends
#print axioms PricedOptimizer.interior_root
#print axioms PricedOptimizer.Optimal
#print axioms PricedOptimizer.optimal_unique
#print axioms PricedOptimizer.active_gain
#print axioms PricedOptimizer.interior_optimal
#print axioms PricedOptimizer.unique_root
#print axioms PricedOptimizer.high_optimal
#print axioms PricedOptimizer.low_optimal
#print axioms PricedOptimizer.blind_zero
#print axioms PricedOptimizer.all_prices
#print axioms PricedOptimizer.factor
#print axioms PricedOptimizer.policy
#print axioms PricedOptimizer.posterior_formula
#print axioms PricedOptimizer.balance_factor
#print axioms PricedOptimizer.root_formula
#print axioms PricedOptimizer.unique_scalar
#print axioms PricedOptimizer.neutral_root
#print axioms PricedOptimizer.neutral_fields
#print axioms PricedOptimizer.threshold_zero
#print axioms PricedOptimizer.interior_positive

#check PricedOptimizer.entropy_kl
#check PricedOptimizer.collect
#check PricedOptimizer.split_score
#check PricedOptimizer.loss_control
#check PricedOptimizer.regret
#check PricedOptimizer.recover
#check PricedOptimizer.unique_optimum
#check PricedOptimizer.width_bounds
#check PricedOptimizer.denom
#check PricedOptimizer.err_hi
#check PricedOptimizer.err_strict
#check PricedOptimizer.err_range
#check PricedOptimizer.err_ratio
#check PricedOptimizer.tilt_of_bracket
#check PricedOptimizer.balance_cont
#check PricedOptimizer.balance_ends
#check PricedOptimizer.interior_root
#check PricedOptimizer.optimal_unique
#check PricedOptimizer.active_gain
#check PricedOptimizer.interior_optimal
#check PricedOptimizer.unique_root
#check PricedOptimizer.high_optimal
#check PricedOptimizer.low_optimal
#check PricedOptimizer.blind_zero
#check PricedOptimizer.all_prices
#check PricedOptimizer.posterior_formula
#check PricedOptimizer.balance_factor
#check PricedOptimizer.root_formula
#check PricedOptimizer.unique_scalar
#check PricedOptimizer.neutral_root
#check PricedOptimizer.neutral_fields
#check PricedOptimizer.threshold_zero
#check PricedOptimizer.interior_positive
