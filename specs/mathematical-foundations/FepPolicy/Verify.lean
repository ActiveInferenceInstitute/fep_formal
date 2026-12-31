import FepPolicy.RealGate
import FepPolicy.LogPower
import FepPolicy.ChannelGate
import FepPolicy.BinaryGibbs
import FepPolicy.LogRisk
import FepPolicy.CutKL
import FepPolicy.GridBank
import FepPolicy.RealSearch
import FepPolicy.KLRealization
import FepPolicy.WeightBank
import FepPolicy.SensorCut
import FepPolicy.SensorBand
import FepPolicy.TwoAction
import FepPolicy.Timing
import FepPolicy.Sampling
import FepPolicy.Mixture
import FepPolicy.Scoring
import FepPolicy.Observation
import FepPolicy.Comparison

/-! Public-import audit. Timing uses no probability or order library. -/

#print axioms FEP.PolicyTiming.endpoint
#print axioms FEP.PolicyTiming.terminal_tie
#print axioms FEP.PolicyTiming.no_strict_terminal_gain
#print axioms FEP.PolicyTiming.after_tie_iff
#print axioms FEP.PolicyTiming.schedules_differ
#print axioms FEP.PolicyTiming.after_append
#print axioms FEP.PolicyTiming.terminal_approx_iff
#print axioms FEP.PolicyTiming.selector_fixed
#print axioms FEP.PolicySampling.winner_count
#print axioms FEP.PolicySampling.sum_winners
#print axioms FEP.PolicySampling.normalized
#print axioms FEP.PolicySampling.winner_best
#print axioms FEP.PolicySampling.expected_regret
#print axioms FEP.PolicySampling.miss_count
#print axioms FEP.PolicySampling.counts_length
#print axioms FEP.PolicySampling.counts_spec
#print axioms FEP.PolicySampling.guaranteed_iff
#print axioms FEP.PolicyMixture.supported_score
#print axioms FEP.PolicyMixture.information_gap
#print axioms FEP.PolicyMixture.scoring_gap
#print axioms FEP.PolicyMixture.mixing_le
#print axioms FEP.PolicyMixture.equality_iff
#print axioms FEP.PolicyMixture.factorization_iff_active_rows
#print axioms FEP.PolicyMixture.no_gain_iff
#print axioms FEP.PolicyMixture.excess_risk
#print axioms FEP.PolicyMixture.optimal_reference_iff

#print axioms FEP.PolicyScoring.point_entropy
#print axioms FEP.PolicyScoring.point_risk
#print axioms FEP.PolicyScoring.risk_ambiguity
#print axioms FEP.PolicyScoring.path_refinement
#print axioms FEP.PolicyScoring.approx_iff

#print axioms FEP.BinaryMixture.grow_spec
#print axioms FEP.BinaryMixture.nearest_spec
#print axioms FEP.BinaryMixture.solve_spec
#print axioms FEP.BinaryMixture.binary_interior
#print axioms FEP.BinaryMixture.risk_nonneg
#print axioms FEP.BinaryMixture.risk_upper
#print axioms FEP.BinaryMixture.prediction_mem
#print axioms FEP.BinaryMixture.solve_risk
#print axioms FEP.BinaryMixture.finiteKL_risk
#print axioms FEP.BinaryMixture.projected_le
#print axioms FEP.BinaryMixture.binary_risk
#print axioms FEP.BinaryMixture.binary_finiteKL
#print axioms FEP.BinaryMixture.demonstration

#print axioms FEP.BinaryComparison.scaled
#print axioms FEP.BinaryComparison.within_iff

#print axioms FEP.Observation.decomposition
#print axioms FEP.Observation.expected_energy_iff
#print axioms FEP.Observation.noise_entropy
#print axioms FEP.Observation.output
#print axioms FEP.Observation.binary_score
#print axioms FEP.Observation.zero_iff
#print axioms FEP.Observation.between

#print axioms FEP.TwoAction.regret_iff
#print axioms FEP.TwoAction.safe_iff
#print axioms FEP.TwoAction.lower_bound
#print axioms FEP.TwoAction.optimal
#print axioms FEP.TwoAction.minimax_iff
#print axioms FEP.TwoAction.unique
#print axioms FEP.TwoAction.improves

#print axioms FEP.SensorBand.peak_mem
#print axioms FEP.SensorBand.unit
#print axioms FEP.SensorBand.sandwich
#print axioms FEP.SensorBand.strict_iff
#print axioms FEP.SensorBand.matched_iff
#print axioms FEP.SensorBand.extremes
#print axioms FEP.SensorBand.safe_iff
#print axioms FEP.SensorBand.three_tests
#print axioms FEP.SensorBand.bits_spec
#print axioms FEP.SensorBand.half_spec

#print axioms FEP.SensorCut.obstruction
#print axioms FEP.SensorCut.check_iff
#print axioms FEP.SensorCut.probe_spec
#print axioms FEP.SensorCut.refineCut_spec

#print axioms FEP.WeightBank.above_iff
#print axioms FEP.WeightBank.size_le
#print axioms FEP.WeightBank.size_lt
#print axioms FEP.WeightBank.key_count
#print axioms FEP.WeightBank.pack_spec
#print axioms FEP.WeightBank.lower
#print axioms FEP.WeightBank.optimal
#print axioms FEP.WeightBank.duality
#print axioms FEP.WeightBank.route_spec
#print axioms FEP.WeightBank.agree_spec
#print axioms FEP.WeightBank.positive_le
#print axioms FEP.WeightBank.reserve
#print axioms FEP.WeightBank.reserve_le
#print axioms FEP.WeightBank.reserve_min

#print axioms FEP.RealGate.refl
#print axioms FEP.RealGate.reverse
#print axioms FEP.RealGate.noLt
#print axioms FEP.RealGate.trans
#print axioms FEP.RealGate.leftLt
#print axioms FEP.RealGate.rightLt
#print axioms FEP.RealGate.thin
#print axioms FEP.RealGate.unflip
#print axioms FEP.RealGate.flip_le
#print axioms FEP.RealGate.flip_lt
#print axioms FEP.RealGate.accepted
#print axioms FEP.RealGate.high_mono
#print axioms FEP.RealGate.refine
#print axioms FEP.RealGate.excludes
#print axioms FEP.RealGate.complete
#print axioms FEP.RealGate.real_iff
#print axioms FEP.RealGate.meet_iff
#print axioms FEP.RealGate.end_ok
#print axioms FEP.RealGate.at_zero
#print axioms FEP.RealGate.shared
#print axioms FEP.RealGate.pairwise
#print axioms FEP.RealGate.fold_iff
#print axioms FEP.RealGate.finite_envelope
#print axioms FEP.LogPower.checked
#print axioms FEP.LogPower.monotone
#print axioms FEP.LogPower.amplify
#print axioms FEP.LogPower.open_failure
#print axioms FEP.ChannelGate.code
#print axioms FEP.ChannelGate.executable
#print axioms FEP.ChannelGate.refinement
#print axioms FEP.ChannelGate.blocks
#print axioms FEP.ChannelGate.continuum
#print axioms FEP.GridBank.real_test
#print axioms FEP.GridBank.contiguous
#print axioms FEP.GridBank.scanned
#print axioms FEP.GridBank.tile_iff
#print axioms FEP.GridBank.compile_iff
#print axioms FEP.GridBank.optimal_bank
#print axioms FEP.RealSearch.correct
#print axioms FEP.RealSearch.no_rejection
#print axioms FEP.RealSearch.all_scales
#print axioms FEP.KLRealization.bounds
#print axioms FEP.KLRealization.strict
#print axioms FEP.KLRealization.dense
#print axioms FEP.KLRealization.adequacy
#print axioms FEP.KLRealization.represent
#print axioms FEP.KLRealization.realizes
#print axioms FEP.RealSearch.narrow_spec
#print axioms FEP.RealSearch.interior
#print axioms FEP.RealGate.tight_iff
#print axioms FEP.RealGate.located_pairwise
#print axioms FEP.RealGate.envelope_located
#print axioms FEP.RealSearch.log_feasible
#print axioms FEP.RealSearch.log_nonrational
#print axioms FEP.RealSearch.permanent_gap
#print axioms FEP.BinaryGibbs.gibbs
#print axioms FEP.BinaryGibbs.right
#print axioms FEP.BinaryGibbs.left
#print axioms FEP.BinaryGibbs.range
#print axioms FEP.LogRisk.order
#print axioms FEP.LogRisk.rescale
#print axioms FEP.LogRisk.executable_bound
#print axioms FEP.CutKL.three
#print axioms FEP.CutKL.samples
#print axioms FEP.CutKL.adequacy
#print axioms FEP.CutKL.refinement
#print axioms FEP.CutKL.fair_safe
#print axioms FEP.CutKL.biased_blocked
