import Representations

open FEP.GnnFactorized FEP.GnnFactorized.AxisExamples FEP.GnnDenotation

-- Execute the finite test separately from the proofs.
#eval [twoFactorNaming, swapped, collision, duplicate, missingAxis].map Naming.checkFullOrder

-- Consume the stronger evidence through the old and the positional interfaces.
example : FactorizedConforms twoFactorDoc swapped twoFactorPayload := swapped_valid.base

example : VectorLaw twoFactorPayload.joint.dInitialState :=
  swapped_valid.joint.2.2.2.1

example : KernelPayload (twoFactorPayload.inOrder swapped_valid.full).bTransition :=
  swapped_valid.inOrder_lawful.2.1

example : LikelihoodPayload (twoFactorPayload.inOrder forward_valid.full).aLikelihood :=
  forward_valid.inOrder_lawful.1

example : ¬Function.Bijective (collision.read (fun _ => Bool)) := by
  intro h
  exact equal_cardinality_collision.2
    ⟨equal_cardinality_collision.1, (Naming.full_iff_lossless_bool collision).mpr h⟩

open FEP.GnnFactorized.Representation

-- Restriction succeeds exactly when the selected factors suffice.
example : ∃! b, LikelihoodPayload b ∧ expand (S := fun _ => Bool) {true} b = sensor := by
  apply (unique_restriction {true} (fun _ => false) sensor).mp
  refine ⟨sensor_law, ?_⟩
  intro s t h o
  have key : s true = t true := congrFun h ⟨true, rfl⟩
  simp only [sensor, key]

example : ¬ ∃! b, LikelihoodPayload b ∧ expand (S := fun _ => Bool) {false} b = sensor :=
  fun h => sensor_needs_axis ((unique_restriction {false} (fun _ => false) sensor).mpr h).2

example : VectorLaw (fun _ : Unit => (1 : ℝ)) := (unit_habit _).2 rfl

example : ¬ VectorLaw (fun _ : Unit => (0 : ℝ)) := by
  simp [VectorLaw]

example : VectorLaw (preferences (fun _ : Bool => -1)) := preferences_law _

example : ¬ VectorLaw (fun _ : Bool => (-1 : ℝ)) := by
  simp [VectorLaw]

example : Matches twoFactorDoc [("A_m0", "LikelihoodMatrix")] := by
  rw [matches_single]
  decide

example : ¬ Matches twoFactorDoc [("A_m0", "TransitionMatrix")] := by
  rw [matches_single]
  decide

#print axioms FEP.GnnFactorized.Naming.checkFullOrder_eq_true
#print axioms FEP.GnnFactorized.Naming.full_iff_bijective
#print axioms FEP.GnnFactorized.Naming.full_iff_unique_position
#print axioms FEP.GnnFactorized.Naming.full_iff_nodup_length
#print axioms FEP.GnnFactorized.Naming.HasFullFactorOrder.iff_perm
#print axioms FEP.GnnFactorized.Naming.HasFullFactorOrder.decode_read
#print axioms FEP.GnnFactorized.Naming.HasFullFactorOrder.read_decode
#print axioms FEP.GnnFactorized.Naming.full_iff_lossless_bool
#print axioms FEP.GnnFactorized.Naming.reorder_read
#print axioms FEP.GnnFactorized.Naming.decode_reorder
#print axioms FEP.GnnFactorized.FactorizedConforms.withFull_iff_check
#print axioms FEP.GnnFactorized.FactorizedConforms.changeOrder_iff
#print axioms FEP.GnnFactorized.FactorizedConforms.reject_stale_swap
#print axioms FEP.GnnFactorized.FactorizedConforms.WithFullFactorOrder.rank
#print axioms FEP.GnnFactorized.FactorizedConforms.WithFullFactorOrder.joint
#print axioms FEP.GnnFactorized.FactorizedConforms.WithFullFactorOrder.inOrder_lawful
#print axioms FEP.GnnFactorized.FactorizedPayload.reorder_entries
#print axioms FEP.GnnFactorized.FactorizedPayload.predict_inOrder
#print axioms FEP.GnnFactorized.AxisExamples.forward_valid
#print axioms FEP.GnnFactorized.AxisExamples.swapped_valid
#print axioms FEP.GnnFactorized.AxisExamples.duplicate_rejected
#print axioms FEP.GnnFactorized.AxisExamples.missing_rejected
#print axioms FEP.GnnFactorized.AxisExamples.equal_cardinality_collision
#print axioms FEP.GnnFactorized.AxisExamples.collision_loses_state
#print axioms FEP.GnnFactorized.AxisExamples.sensitive_lawful
#print axioms FEP.GnnFactorized.AxisExamples.same_tuple
#print axioms FEP.GnnFactorized.AxisExamples.raw_swap_changes_entries
#print axioms FEP.GnnFactorized.Representation.restrict_complete
#print axioms FEP.GnnFactorized.Representation.expand_lawful
#print axioms FEP.GnnFactorized.Representation.unique_restriction
#print axioms FEP.GnnFactorized.Representation.sensor_law
#print axioms FEP.GnnFactorized.Representation.sensor_needs_axis
#print axioms FEP.GnnFactorized.Representation.unit_habit
#print axioms FEP.GnnFactorized.Representation.preferences_law
#print axioms FEP.GnnFactorized.Representation.add_constant
#print axioms FEP.GnnFactorized.Representation.matches_single
