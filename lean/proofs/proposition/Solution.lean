-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Measurement.OrderScores.QubitJensenShannonMonotonicity

open Matrix
open scoped MatrixOrder ComplexOrder
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (densityBridge)
open D5.S3.Quantum.Measurement.OrderScores

private noncomputable def quadratic (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℂ :=
  Finset.univ.sum (fun i : Fin 2 =>
    Finset.univ.sum (fun j : Fin 2 => star (v i) * M i j * v j))

private theorem quadratic_eq_dotProduct (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    quadratic M v = dotProduct (star v) (M *ᵥ v) := by
  simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private theorem quadratic_im_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (v : Fin 2 → ℂ) : (quadratic M v).im = 0 := by
  have hEntry (i j : Fin 2) : star (M j i) = M i j :=
    congrFun (congrFun (show M.conjTranspose = M from hM) i) j
  have starIm (z : ℂ) : (star z).im = -z.im := rfl
  have starRe (z : ℂ) : (star z).re = z.re := rfl
  have diagIm (i : Fin 2) : (M i i).im = 0 := by
    have h := congrArg Complex.im (hEntry i i)
    rw [starIm] at h
    linarith
  simp only [quadratic, Fin.sum_univ_two]
  rw [← hEntry 1 0]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, starIm, starRe, diagIm]
  ring

private theorem psd_iff_quadratic_re_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ v : Fin 2 → ℂ, 0 ≤ (quadratic M v).re := by
  have hPSD : M.PosSemidef ↔ M.IsHermitian ∧
      ∀ v : Fin 2 → ℂ, 0 ≤ dotProduct (star v) (M *ᵥ v) := by
    first
    | rfl
    | exact Matrix.posSemidef_iff_dotProduct_mulVec
    | exact?
  rw [hPSD]
  constructor
  · rintro ⟨hM, hNonneg⟩
    refine ⟨hM, fun v => ?_⟩
    rw [quadratic_eq_dotProduct]
    exact (Complex.nonneg_iff.mp (hNonneg v)).1
  · rintro ⟨hM, hNonneg⟩
    refine ⟨hM, fun v => ?_⟩
    rw [← quadratic_eq_dotProduct]
    apply Complex.nonneg_iff.mpr
    exact ⟨hNonneg v, by simp only [quadratic_im_zero hM v]⟩

private theorem score_eq (t : ℝ) (native : DensityState (Fin 2))
    (rho : WuQubitOrderScore.DensityState) (hMatrix : QubitJensenShannon.nativeMatrix native = rho.val) :
    QubitJensenShannon.sourceScore t native = WuQubitOrderScore.score t rho := by
  simp only [QubitJensenShannon.sourceScore, QubitJensenShannon.orderScore, QubitJensenShannon.sOfT,
    QubitJensenShannon.jointRecord, QubitJensenShannon.projector, QubitJensenShannon.outcomeSign,
    D5.S3.Quantum.Information.QubitNormalFormState.qubitMatrix, D5.S3.Entropy.MaxEntropy.shannonEntropy,
    WuQubitOrderScore.score, WuQubitOrderScore.record, WuQubitOrderScore.projector,
    WuQubitOrderScore.entropy, hMatrix]

private theorem score_range_eq (t : ℝ) :
    Set.range (WuQubitOrderScore.score t) = Set.range (QubitJensenShannon.sourceScore t) := by
  ext score
  constructor
  · rintro ⟨rho, rfl⟩
    have hPSD := (psd_iff_quadratic_re_nonneg rho.val).2 ⟨rho.property.1, rho.property.2.1⟩
    obtain ⟨native, hMatrix⟩ := densityBridge rho.val hPSD rho.property.2.2
    exact ⟨native, score_eq t native rho hMatrix⟩
  · rintro ⟨native, rfl⟩
    have hPSD : (QubitJensenShannon.nativeMatrix native).PosSemidef :=
      (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm native.nonnegative).posSemidef
    obtain ⟨hHermitian, hNonneg⟩ := (psd_iff_quadratic_re_nonneg _).1 hPSD
    let rho : WuQubitOrderScore.DensityState :=
      ⟨QubitJensenShannon.nativeMatrix native, hHermitian, hNonneg, native.trace_eq_one⟩
    exact ⟨rho, (score_eq t native rho rfl).symm⟩

theorem wishpool_solution : wishpool_target_prop := by
  have hScore : WuQubitOrderScore.psi = QubitJensenShannon.psi := by
    funext t
    exact congrArg (sSup : Set ℝ → ℝ) (score_range_eq t)
  change StrictMonoOn WuQubitOrderScore.psi (Set.Icc (0 : ℝ) (1 / 2))
  rw [hScore]
  exact QubitJensenShannonMonotonicity.result
