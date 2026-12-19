import Mathlib
import Target

private lemma complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma norm_sq_sub_complex (a b : ℂ) :
    ‖a - b‖ ^ 2 = (a * star a + b * star b - a * star b - b * star a).re := by
  rw [← complex_mul_star_re (a - b)]
  congr 1
  simp only [star_sub]
  ring

private lemma minor_sum_bound {d : ℕ} (C V W : Matrix (Fin d) (Fin d) ℂ)
    (s : Fin d → ℝ) (hs_nn : ∀ i, 0 ≤ s i)
    (hC_entry : ∀ n m : Fin d, C n m = ∑ i : Fin d, W n i * star (V m i))
    (hW_orth : ∀ i j : Fin d,
      ∑ n : Fin d, star (W n i) * W n j = if i = j then ((s i ^ 2 : ℝ) : ℂ) else 0)
    (hV_orth : ∀ i j : Fin d,
      ∑ n : Fin d, star (V n i) * V n j = if i = j then (1 : ℂ) else 0) :
    ∑ n : Fin d, ∑ m : Fin d, (if m = n then (0 : ℝ) else ‖C n n * C m m - C n m * C m n‖) ≤
      ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else s i * s j := by
  have hterm_id : ∀ n m : Fin d,
      2 * (C n n * C m m - C n m * C m n) =
        ∑ i : Fin d, ∑ j : Fin d,
          (W n i * W m j - W m i * W n j) *
            (star (V n i) * star (V m j) - star (V m i) * star (V n j)) := by
    intro n m
    have h1 : C n n * C m m - C n m * C m n =
        ∑ i : Fin d, ∑ j : Fin d,
          W n i * W m j * (star (V n i) * star (V m j) - star (V m i) * star (V n j)) := by
      rw [hC_entry n n, hC_entry m m, hC_entry n m, hC_entry m n]
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    have h2 : C n n * C m m - C n m * C m n =
        ∑ i : Fin d, ∑ j : Fin d,
          -(W m i * W n j * (star (V n i) * star (V m j) - star (V m i) * star (V n j))) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    have h3 :
        (∑ i : Fin d, ∑ j : Fin d,
          W n i * W m j * (star (V n i) * star (V m j) - star (V m i) * star (V n j))) +
        (∑ i : Fin d, ∑ j : Fin d,
          -(W m i * W n j * (star (V n i) * star (V m j) - star (V m i) * star (V n j)))) =
        ∑ i : Fin d, ∑ j : Fin d,
          (W n i * W m j - W m i * W n j) *
            (star (V n i) * star (V m j) - star (V m i) * star (V n j)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [← h3, ← h1, ← h2]
    ring
  have hpoint : ∀ n m : Fin d,
      (if m = n then (0 : ℝ) else 2 * ‖C n n * C m m - C n m * C m n‖) ≤
        ∑ i : Fin d, ∑ j : Fin d,
          ‖W n i * W m j - W m i * W n j‖ *
            ‖star (V n i) * star (V m j) - star (V m i) * star (V n j)‖ := by
    intro n m
    split_ifs
    · exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    · have hnorm2 : 2 * ‖C n n * C m m - C n m * C m n‖ =
          ‖(2 : ℂ) * (C n n * C m m - C n m * C m n)‖ := by
        rw [norm_mul]; norm_num
      rw [hnorm2, hterm_id n m]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
  let g : Fin d → Fin d → Fin d → Fin d → ℝ := fun n m i j =>
    ‖W n i * W m j - W m i * W n j‖ *
      ‖star (V n i) * star (V m j) - star (V m i) * star (V n j)‖
  have hswap4 :
      (∑ n : Fin d, ∑ m : Fin d, ∑ i : Fin d, ∑ j : Fin d, g n m i j) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, g n m i j := by
    calc
      (∑ n : Fin d, ∑ m : Fin d, ∑ i : Fin d, ∑ j : Fin d, g n m i j)
        = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, g p.1 p.2 q.1 q.2 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ q : Fin d × Fin d, ∑ p : Fin d × Fin d, g p.1 p.2 q.1 q.2 := Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, g n m i j := by
            simp only [Fintype.sum_prod_type]
  have hle1 :
      ∑ n : Fin d, ∑ m : Fin d, (if m = n then (0 : ℝ) else 2 * ‖C n n * C m m - C n m * C m n‖) ≤
        ∑ i : Fin d, ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, g n m i j := by
    rw [← hswap4]
    exact Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun m _ => hpoint n m))
  have hcs : ∀ i j : Fin d,
      ∑ n : Fin d, ∑ m : Fin d, g n m i j ≤
        if i = j then (0 : ℝ) else 2 * (s i * s j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [g, ite_true]
      have h0 : ∀ n m : Fin d, ‖W n i * W m i - W m i * W n i‖ *
          ‖star (V n i) * star (V m i) - star (V m i) * star (V n i)‖ = 0 := by
        intro n m
        rw [mul_comm (W m i) (W n i), sub_self, norm_zero, zero_mul]
      rw [Finset.sum_eq_zero (fun n _ => Finset.sum_eq_zero (fun m _ => h0 n m))]
    · simp only [g, hij, ite_false]
      have hW_sum : ∑ p : Fin d × Fin d, ‖W p.1 i * W p.2 j - W p.2 i * W p.1 j‖ ^ 2 =
          2 * (s i * s j) ^ 2 := by
        simp_rw [norm_sq_sub_complex]
        rw [← Complex.re_sum, Fintype.sum_prod_type]
        have hC :
            ∑ n : Fin d, ∑ m : Fin d,
              (W n i * W m j * star (W n i * W m j) +
                W m i * W n j * star (W m i * W n j) -
                W n i * W m j * star (W m i * W n j) -
                W m i * W n j * star (W n i * W m j)) =
            ((2 * (s i * s j) ^ 2 : ℝ) : ℂ) := by
          simp only [star_mul']
          have hA : ∑ n : Fin d, ∑ m : Fin d,
              W n i * W m j * (star (W n i) * star (W m j)) =
              ((s i ^ 2 : ℝ) : ℂ) * ((s j ^ 2 : ℝ) : ℂ) := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, W n i * W m j * (star (W n i) * star (W m j)) =
                (star (W n i) * W n i) * ∑ m : Fin d, star (W m j) * W m j := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hW_orth j j, ite_true, ← Finset.sum_mul, hW_orth i i, ite_true]
          have hB : ∑ n : Fin d, ∑ m : Fin d,
              W m i * W n j * (star (W m i) * star (W n j)) =
              ((s i ^ 2 : ℝ) : ℂ) * ((s j ^ 2 : ℝ) : ℂ) := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, W m i * W n j * (star (W m i) * star (W n j)) =
                (star (W n j) * W n j) * ∑ m : Fin d, star (W m i) * W m i := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hW_orth i i, ite_true, ← Finset.sum_mul, hW_orth j j, ite_true]
            ring
          have hD : ∑ n : Fin d, ∑ m : Fin d,
              W n i * W m j * (star (W m i) * star (W n j)) = 0 := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, W n i * W m j * (star (W m i) * star (W n j)) =
                (star (W n j) * W n i) * ∑ m : Fin d, star (W m i) * W m j := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hW_orth i j, hij, ite_false, mul_zero, Finset.sum_const_zero]
          have hE : ∑ n : Fin d, ∑ m : Fin d,
              W m i * W n j * (star (W n i) * star (W m j)) = 0 := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, W m i * W n j * (star (W n i) * star (W m j)) =
                (star (W n i) * W n j) * ∑ m : Fin d, star (W m j) * W m i := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hW_orth j i, Ne.symm hij, ite_false, mul_zero, Finset.sum_const_zero]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [hA, hB, hD, hE]
          push_cast
          ring
        rw [hC, Complex.ofReal_re]
      have hV_sum : ∑ p : Fin d × Fin d,
          ‖star (V p.1 i) * star (V p.2 j) - star (V p.2 i) * star (V p.1 j)‖ ^ 2 = 2 := by
        simp_rw [norm_sq_sub_complex]
        rw [← Complex.re_sum, Fintype.sum_prod_type]
        have hC :
            ∑ n : Fin d, ∑ m : Fin d,
              (star (V n i) * star (V m j) * star (star (V n i) * star (V m j)) +
                star (V m i) * star (V n j) * star (star (V m i) * star (V n j)) -
                star (V n i) * star (V m j) * star (star (V m i) * star (V n j)) -
                star (V m i) * star (V n j) * star (star (V n i) * star (V m j))) = (2 : ℂ) := by
          simp only [star_mul', star_star]
          have hA : ∑ n : Fin d, ∑ m : Fin d,
              star (V n i) * star (V m j) * (V n i * V m j) = 1 := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, star (V n i) * star (V m j) * (V n i * V m j) =
                (star (V n i) * V n i) * ∑ m : Fin d, star (V m j) * V m j := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hV_orth j j, ite_true, mul_one, hV_orth i i, ite_true]
          have hB : ∑ n : Fin d, ∑ m : Fin d,
              star (V m i) * star (V n j) * (V m i * V n j) = 1 := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, star (V m i) * star (V n j) * (V m i * V n j) =
                (star (V n j) * V n j) * ∑ m : Fin d, star (V m i) * V m i := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hV_orth i i, ite_true, mul_one, hV_orth j j, ite_true]
          have hD : ∑ n : Fin d, ∑ m : Fin d,
              star (V n i) * star (V m j) * (V m i * V n j) = 0 := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, star (V n i) * star (V m j) * (V m i * V n j) =
                (star (V n i) * V n j) * ∑ m : Fin d, star (V m j) * V m i := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hV_orth j i, Ne.symm hij, ite_false, mul_zero, Finset.sum_const_zero]
          have hE : ∑ n : Fin d, ∑ m : Fin d,
              star (V m i) * star (V n j) * (V n i * V m j) = 0 := by
            have h1 : ∀ n : Fin d, ∑ m : Fin d, star (V m i) * star (V n j) * (V n i * V m j) =
                (star (V n j) * V n i) * ∑ m : Fin d, star (V m i) * V m j := by
              intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
            simp_rw [h1, hV_orth i j, hij, ite_false, mul_zero, Finset.sum_const_zero]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [hA, hB, hD, hE]
          norm_num
        rw [hC]; norm_num
      have hcs' := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
        (fun p => ‖W p.1 i * W p.2 j - W p.2 i * W p.1 j‖)
        (fun p => ‖star (V p.1 i) * star (V p.2 j) - star (V p.2 i) * star (V p.1 j)‖)
      rw [Fintype.sum_prod_type] at hcs'
      rw [hW_sum, hV_sum] at hcs'
      have hrhs : √(2 * (s i * s j) ^ 2) * √2 = 2 * (s i * s j) := by
        calc
          √(2 * (s i * s j) ^ 2) * √2 = (√2 * √((s i * s j) ^ 2)) * √2 := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          _ = (√2 * √2) * (s i * s j) := by
              rw [Real.sqrt_sq (mul_nonneg (hs_nn i) (hs_nn j))]; ring
          _ = 2 * (s i * s j) := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_trans hcs' (le_of_eq hrhs)
  have hle2 :
      ∑ n : Fin d, ∑ m : Fin d, (if m = n then (0 : ℝ) else 2 * ‖C n n * C m m - C n m * C m n‖) ≤
        ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else 2 * (s i * s j) :=
    le_trans hle1 (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j)
  have hL :
      ∑ n : Fin d, ∑ m : Fin d, (if m = n then (0 : ℝ) else 2 * ‖C n n * C m m - C n m * C m n‖) =
        2 * ∑ n : Fin d, ∑ m : Fin d, (if m = n then (0 : ℝ) else ‖C n n * C m m - C n m * C m n‖) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => by split_ifs <;> ring))
  have hR :
      ∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else 2 * (s i * s j)) =
        2 * ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else s i * s j := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring))
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro d C hd hCnorm
  dsimp only
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  let _ : IsStrictOrderedRing ℂ := RCLike.toIsStrictOrderedRing
  let _ : PartialOrder (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := Matrix.instPartialOrder
  let _ : StarOrderedRing (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := Matrix.instStarOrderedRing
  let _ : NonnegSpectrumClass ℝ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := Matrix.instNonnegSpectrumClass
  let H : Matrix (Fin d) (Fin d) ℂ := C.conjTranspose * C
  have hHpsd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self C
  have hHherm : H.IsHermitian := hHpsd.isHermitian
  let V : Matrix (Fin d) (Fin d) ℂ := (hHherm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hVu : V ∈ Matrix.unitaryGroup (Fin d) ℂ := hHherm.eigenvectorUnitary.property
  have hVhV : V.conjTranspose * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVu
  have hVVh : V * V.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hVu
  let lam : Fin d → ℝ := hHherm.eigenvalues
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := hHpsd.eigenvalues_nonneg
  let s : Fin d → ℝ := fun i => Real.sqrt (lam i)
  have hs_nn : ∀ i : Fin d, 0 ≤ s i := fun i => Real.sqrt_nonneg (lam i)
  have hs_sq : ∀ i : Fin d, s i ^ 2 = lam i := fun i => Real.sq_sqrt (hlam_nn i)
  have hspec : C.conjTranspose * C = V * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * V.conjTranspose := by
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hHherm.eigenvalues) : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
      congr 1; ext i; simp [lam, hs_sq i]
    have hst := hHherm.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hst
    rw [← hdiag]
    exact hst
  let W : Matrix (Fin d) (Fin d) ℂ := C * V
  have hWhW : W.conjTranspose * W = Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
    calc
      W.conjTranspose * W = (V.conjTranspose * C.conjTranspose) * (C * V) := by
          simp [W, Matrix.conjTranspose_mul]
      _ = V.conjTranspose * (C.conjTranspose * C) * V := by simp only [Matrix.mul_assoc]
      _ = V.conjTranspose * (V * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * V.conjTranspose) * V := by
          rw [hspec]
      _ = (V.conjTranspose * V) * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * (V.conjTranspose * V) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
          rw [hVhV, Matrix.one_mul, Matrix.mul_one]
  have hW_orth : ∀ i j : Fin d,
      ∑ n : Fin d, star (W n i) * W n j = if i = j then ((s i ^ 2 : ℝ) : ℂ) else 0 := by
    intro i j
    have h := congr_fun (congr_fun hWhW i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h
  have hV_orth : ∀ i j : Fin d,
      ∑ n : Fin d, star (V n i) * V n j = if i = j then (1 : ℂ) else 0 := by
    intro i j
    have h := congr_fun (congr_fun hVhV i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hW_zero : ∀ i : Fin d, s i = 0 → ∀ n : Fin d, W n i = 0 := by
    intro i hsi
    have hsum0 : ∑ n : Fin d, ‖W n i‖ ^ 2 = 0 := by
      have h := congr_arg Complex.re (hW_orth i i)
      simp only [ite_true, hsi, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero,
        Complex.zero_re] at h
      rw [← h, Complex.re_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [mul_comm, complex_mul_star_re]
    intro n
    have hle : ‖W n i‖ ^ 2 ≤ ∑ m : Fin d, ‖W m i‖ ^ 2 :=
      Finset.single_le_sum (fun m _ => sq_nonneg ‖W m i‖) (Finset.mem_univ n)
    have hsq0 : ‖W n i‖ ^ 2 = 0 := le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hC_eq_WVh : C = W * V.conjTranspose := by
    calc
      C = C * 1 := (Matrix.mul_one C).symm
      _ = C * (V * V.conjTranspose) := by rw [hVVh]
      _ = W * V.conjTranspose := by simp [W, Matrix.mul_assoc]
  have hC_entry : ∀ n m : Fin d, C n m = ∑ i : Fin d, W n i * star (V m i) := by
    intro n m
    have h := congr_fun (congr_fun hC_eq_WVh n) m
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hsum_s_sq : ∑ i : Fin d, s i ^ 2 = 1 := by
    have htr1 : H.trace.re = ∑ n : Fin d, ∑ m : Fin d, ‖C n m‖ ^ 2 := by
      simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
      rw [mul_comm, complex_mul_star_re]
    have htr2 : H.trace = (W.conjTranspose * W).trace := by
      calc
        H.trace = (H * (V * V.conjTranspose)).trace := by rw [hVVh, Matrix.mul_one]
        _ = (H * V * V.conjTranspose).trace := by rw [← Matrix.mul_assoc]
        _ = (V.conjTranspose * H * V).trace := by rw [Matrix.trace_mul_cycle]
        _ = (W.conjTranspose * W).trace := by simp [W, H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have htr3 : (W.conjTranspose * W).trace.re = ∑ i : Fin d, s i ^ 2 := by
      rw [hWhW]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ite_true, Complex.re_sum,
        Complex.ofReal_re]
    linarith [congr_arg Complex.re htr2]
  let P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun x y => C x.1 y.2 * star (C y.1 x.2)
  have htraceNorm : RCLike.re (CFC.sqrt (P.conjTranspose * P)).trace = (∑ i : Fin d, s i) ^ 2 := by
    have hpsd_sum : ∀ (st : Finset (Fin d × Fin d)) (f : (Fin d × Fin d) → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
        (∀ k ∈ st, (f k).PosSemidef) → (∑ k ∈ st, f k).PosSemidef := by
      intro st f hf
      induction st using Finset.induction_on with
      | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).PosSemidef)
      | insert a st ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a st)).add
          (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
    let c1 : Fin d → ℝ := fun i => if s i = 0 then 0 else (s i)⁻¹
    have hc1_nn : ∀ i : Fin d, 0 ≤ c1 i := by
      intro i; dsimp only [c1]; split_ifs
      · exact le_refl 0
      · exact inv_nonneg.mpr (hs_nn i)
    let S1 : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun a b => ∑ i : Fin d, (c1 i : ℂ) * W a i * star (W b i)
    let S2 : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun a b => ∑ j : Fin d, (s j : ℂ) * V a j * star (V b j)
    have hS1_sq : S1 * S1 = C * C.conjTranspose := by
      have hWW : W * W.conjTranspose = C * C.conjTranspose := by
        calc
          W * W.conjTranspose = C * V * (V.conjTranspose * C.conjTranspose) := by
              simp [W, Matrix.conjTranspose_mul]
          _ = C * (V * V.conjTranspose) * C.conjTranspose := by simp only [Matrix.mul_assoc]
          _ = C * C.conjTranspose := by rw [hVVh, Matrix.mul_one]
      rw [← hWW]
      ext a c
      simp only [S1, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin d,
          ∑ b : Fin d, (c1 i : ℂ) * W a i * star (W b i) * ((c1 j : ℂ) * W b j * star (W c j)) =
          (c1 i : ℂ) * (c1 j : ℂ) * W a i * star (W c j) * (∑ b : Fin d, star (W b i) * W b j) := by
        intro j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      simp_rw [hinner, hW_orth]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases hsi : s i = 0
      · simp [c1, hsi, hW_zero i hsi a]
      · have hsiC : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi
        simp only [c1, hsi, ite_false, Complex.ofReal_inv, Complex.ofReal_pow]
        field_simp [hsiC]
    have hS2_sq : S2 * S2 = C.conjTranspose * C := by
      have hS2_eq : S2 = V * Matrix.diagonal (fun j => (s j : ℂ)) * V.conjTranspose := by
        ext a b
        simp [S2, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_comm]
      calc
        S2 * S2 = (V * Matrix.diagonal (fun j => (s j : ℂ)) * V.conjTranspose) *
            (V * Matrix.diagonal (fun j => (s j : ℂ)) * V.conjTranspose) := by rw [hS2_eq]
        _ = V * Matrix.diagonal (fun j => (s j : ℂ)) * (V.conjTranspose * V) *
            Matrix.diagonal (fun j => (s j : ℂ)) * V.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (fun j => (s j : ℂ)) * Matrix.diagonal (fun j => (s j : ℂ))) * V.conjTranspose := by
            rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun j => ((s j ^ 2 : ℝ) : ℂ)) * V.conjTranspose := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : Matrix.diagonal (fun j : Fin d => (s j : ℂ) * (s j : ℂ)) =
                Matrix.diagonal (fun j : Fin d => ((s j ^ 2 : ℝ) : ℂ)) := by
              congr 1; ext j; push_cast; ring
            rw [hdiag]
        _ = C.conjTranspose * C := hspec.symm
    let R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.of fun x y => S1 x.1 y.1 * S2 x.2 y.2
    have hR_psd : R.PosSemidef := by
      let u : (Fin d × Fin d) → (Fin d × Fin d) → ℂ := fun k x => W x.1 k.1 * V x.2 k.2
      have hterm : ∀ k : Fin d × Fin d,
          (Matrix.of fun x y : Fin d × Fin d =>
            ((c1 k.1 * s k.2 : ℝ) : ℂ) * u k x * star (u k y)).PosSemidef := by
        intro k
        have h1 : (Matrix.vecMulVec (u k) (star (u k))).PosSemidef :=
          Matrix.posSemidef_vecMulVec_self_star (u k)
        have h2 : ((c1 k.1 * s k.2) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef :=
          h1.smul (mul_nonneg (hc1_nn k.1) (hs_nn k.2))
        convert h2 using 1
        ext x y
        simp [Matrix.vecMulVec_apply, Matrix.smul_apply, Complex.real_smul, mul_assoc]
      have hsum := hpsd_sum Finset.univ
        (fun k => Matrix.of fun x y : Fin d × Fin d =>
          ((c1 k.1 * s k.2 : ℝ) : ℂ) * u k x * star (u k y))
        (fun k _ => hterm k)
      have hReq : R = ∑ k : Fin d × Fin d, Matrix.of fun x y : Fin d × Fin d =>
          ((c1 k.1 * s k.2 : ℝ) : ℂ) * u k x * star (u k y) := by
        ext x y
        simp only [R, S1, S2, u, Matrix.of_apply, Matrix.sum_apply, Fintype.sum_prod_type,
          Complex.ofReal_mul, star_mul']
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      exact hReq.symm ▸ hsum
    have hR_sq : R * R = P.conjTranspose * P := by
      ext x y
      have h1 : (R * R) x y = (S1 * S1) x.1 y.1 * (S2 * S2) x.2 y.2 := by
        simp only [R, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun z1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z2 _ => by ring)
      have h2 : (P.conjTranspose * P) x y = (C * C.conjTranspose) x.1 y.1 * (C.conjTranspose * C) x.2 y.2 := by
        have hP : ∀ a b : Fin d × Fin d, P a b = C a.1 b.2 * star (C b.1 a.2) := fun _ _ => rfl
        rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, hP, star_mul', star_star, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun z1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z2 _ => by ring)
      rw [h1, h2, hS1_sq, hS2_sq]
    have hPhP_nn : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ P.conjTranspose * P :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self P)
    have hR_nn : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ R :=
      Matrix.nonneg_iff_posSemidef.mpr hR_psd
    have hsqrt : CFC.sqrt (P.conjTranspose * P) = R :=
      (CFC.sqrt_eq_iff (P.conjTranspose * P) R hPhP_nn hR_nn).mpr hR_sq
    have hS1_tr : S1.trace = ∑ i : Fin d, (s i : ℂ) := by
      simp only [S1, Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h1 : ∑ a : Fin d, (c1 i : ℂ) * W a i * star (W a i) =
          (c1 i : ℂ) * ∑ a : Fin d, star (W a i) * W a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [h1, hW_orth i i, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      by_cases hsi : s i = 0
      · simp [c1, hsi]
      · have hsiC : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi
        simp only [c1, hsi, ite_false, Complex.ofReal_inv, Complex.ofReal_pow]
        field_simp [hsiC]
    have hS2_tr : S2.trace = ∑ j : Fin d, (s j : ℂ) := by
      simp only [S2, Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h1 : ∑ a : Fin d, (s j : ℂ) * V a j * star (V a j) =
          (s j : ℂ) * ∑ a : Fin d, star (V a j) * V a j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [h1, hV_orth j j, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
    rw [hsqrt]
    have hRtr : R.trace = S1.trace * S2.trace := by
      simp only [R, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
    rw [hRtr, hS1_tr, hS2_tr, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← sq]
    exact Complex.ofReal_re _
  have hminor := minor_sum_bound C V W s hs_nn hC_entry hW_orth hV_orth
  have hsq_expand :
      (∑ i : Fin d, s i) ^ 2 =
        (∑ i : Fin d, s i ^ 2) + ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else s i * s j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : ∑ j : Fin d, s i * s j =
        (∑ j : Fin d, if i = j then s i * s j else 0) +
        (∑ j : Fin d, if i = j then (0 : ℝ) else s i * s j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
    rw [h1]
    simp [sq]
  have hmain_le :
      1 + 2 * ((1 / 2 : ℝ) * ∑ n : Fin d, ∑ m : Fin d,
        if m = n then (0 : ℝ) else ‖C n n * C m m - C n m * C m n‖) ≤
      RCLike.re (CFC.sqrt (P.conjTranspose * P)).trace := by
    rw [htraceNorm, hsq_expand, hsum_s_sq]
    linarith
  have hpos : (0 : ℝ) <
      1 + 2 * ((1 / 2 : ℝ) * ∑ n : Fin d, ∑ m : Fin d,
        if m = n then (0 : ℝ) else ‖C n n * C m m - C n m * C m n‖) := by
    have hnn : 0 ≤ ∑ n : Fin d, ∑ m : Fin d,
        if m = n then (0 : ℝ) else ‖C n n * C m m - C n m * C m n‖ :=
      Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun m _ => by
        split_ifs
        · exact le_refl 0
        · exact norm_nonneg _))
    linarith
  exact Real.logb_le_logb_of_le (by norm_num) hpos hmain_le
