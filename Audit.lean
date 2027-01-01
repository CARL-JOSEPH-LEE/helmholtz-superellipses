module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Extension
public import Paper.Sampling
public import Paper.Consequences

@[expose] public section

/-! Inspect every public theorem in the four source files. -/
#print axioms SuperellipseGrad.contDiff_dir
#print axioms SuperellipseGrad.dir_comm
#print axioms SuperellipseGrad.helm.dir
#print axioms SuperellipseGrad.iteratedFDeriv_dir_apply
#print axioms SuperellipseGrad.norm_iteratedFDeriv_succ_le
#print axioms SuperellipseGrad.higher
#print axioms SuperellipsePower.holomorphic_extension
#print axioms SuperellipseSum.taylor
#print axioms SuperellipseExtend.extend
#print axioms SuperellipseCurve.rotateBoth
#print axioms SuperellipseCurve.rotate
#print axioms SuperellipseScale.continuous_D
#print axioms SuperellipseScale.positive
#print axioms SuperellipseRoot.choose
#print axioms SuperellipseMaximum.snd_nonpos
#print axioms SuperellipseMaximum.nonpos
#print axioms SuperellipseMaximum.compact
#print axioms SuperellipseMaximum.line_zero
#print axioms SuperellipseMaximum.continue_zero
#print axioms SuperellipseFinish.finish
#print axioms SuperellipseGrad.along
#print axioms SuperellipseGrad.bump_dist
#print axioms SuperellipseGrad.along_bump
#print axioms SuperellipseGrad.along_slope
#print axioms SuperellipseGrad.frame
#print axioms SuperellipseGrad.slopes
#print axioms SuperellipseGrad.grad
#print axioms SuperellipseFinish.rigidity
#print axioms Conjectures.PaperProblems.HelmholtzSuperellipse
#print axioms Superellipse.infinite_oval
#print axioms Superellipse.finite_trace
#print axioms Superellipse.vanishing
#print axioms Superellipse.quartic
#print axioms SuperellipseConsumer.phase_apply
#print axioms SuperellipseConsumer.smooth_wave
#print axioms SuperellipseConsumer.dir_wave
#print axioms SuperellipseConsumer.field_eval
#print axioms SuperellipseConsumer.field_zero
#print axioms SuperellipseConsumer.dir_field
#print axioms SuperellipseConsumer.helm_field
#print axioms SuperellipseConsumer.recover
#print axioms SuperellipseConsumer.select_samples
#print axioms SuperellipseConsumer.interpolate
#print axioms SuperellipseSamples.selection
#print axioms SuperellipseExtension.entire_solution
