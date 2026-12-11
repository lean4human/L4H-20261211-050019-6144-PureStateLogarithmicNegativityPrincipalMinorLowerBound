import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder Matrix

def wishpool_target_prop : Prop :=
  open Classical in
  ∀ (d : ℕ) (C : Matrix (Fin d) (Fin d) ℂ),
    0 < d →
    (∑ n, ∑ m, ‖C n m‖ ^ 2) = (1 : ℝ) →
    let approximateNegativity : ℝ :=
      (1 / 2) * ∑ n, ∑ m, if m = n then 0 else ‖C n n * C m m - C n m * C m n‖
    let partialTranspose : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      fun x y => C x.1 y.2 * star (C y.1 x.2)
    let traceNorm : ℝ := RCLike.re (CFC.sqrt (partialTransposeᴴ * partialTranspose)).trace
    Real.logb 2 (1 + 2 * approximateNegativity) ≤ Real.logb 2 traceNorm
