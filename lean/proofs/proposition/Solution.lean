-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Analytic.SpectralZeta.PoschlTellerCoefficientVanishing

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ D5.S3.Analytic.SpectralZeta.PoschlTellerCoefficientVanishing.claim
  exact D5.S3.Analytic.SpectralZeta.PoschlTellerCoefficientVanishing.result
