-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Zeros.SimplicialPosetChowRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Zeros.SimplicialPosetChowRefutation.result
  intro P instF instEq instOrd instBot n hP
  exact (h P n hP).1
