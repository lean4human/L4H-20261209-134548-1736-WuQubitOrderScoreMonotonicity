import Mathlib

/-- A trace-one Hermitian qubit matrix with nonnegative quadratic form. -/
def WuQubitOrderScore.DensityState :=
  {rho : Matrix (Fin 2) (Fin 2) ℂ //
    rho.IsHermitian ∧
      (∀ v : Fin 2 → ℂ,
        0 ≤ (Finset.univ.sum (fun i : Fin 2 =>
          Finset.univ.sum (fun j : Fin 2 => star (v i) * rho i j * v j))).re) ∧
      Matrix.trace rho = 1}

/-- The signed projector for the Bloch axis (k, 0, m). The Boolean labels
represent the two signs of the outcome of this measurement. -/
noncomputable def WuQubitOrderScore.projector (m k : ℝ) (outcome : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  let sign : ℝ := if outcome then 1 else -1
  let x := sign * k
  let z := sign * m
  !![(1 + (z : ℂ)) / 2, (x : ℂ) / 2; (x : ℂ) / 2, (1 - (z : ℂ)) / 2]

/-- The Lüders record for the indicated order, indexed by its two outcome labels. -/
noncomputable def WuQubitOrderScore.record (A B : Bool → Matrix (Fin 2) (Fin 2) ℂ)
    (rho : WuQubitOrderScore.DensityState) (outcome : Bool × Bool) : ℝ :=
  (Matrix.trace
    (rho.val * (A outcome.1 * B outcome.2 * A outcome.1))).re

/-- The Shannon entropy in nats of a four-outcome record. -/
noncomputable def WuQubitOrderScore.entropy (p : Bool × Bool → ℝ) : ℝ :=
  Finset.univ.sum (fun outcome => Real.negMulLog (p outcome))

/-- The Jensen–Shannon divergence in bits of both records of the same state.
Swapping the inputs to the reverse record aligns the labels by measurement. -/
noncomputable def WuQubitOrderScore.score (t : ℝ) (rho : WuQubitOrderScore.DensityState) : ℝ :=
  let s := (1 - Real.sqrt (1 - 4 * t ^ 2)) / 2
  let m := Real.sqrt (1 - s)
  let k := Real.sqrt s
  let A := WuQubitOrderScore.projector m k
  let B := WuQubitOrderScore.projector m (-k)
  let p := WuQubitOrderScore.record A B rho
  let q := fun outcome : Bool × Bool => WuQubitOrderScore.record B A rho outcome.swap
  (WuQubitOrderScore.entropy (fun outcome => (p outcome + q outcome) / 2) -
    (WuQubitOrderScore.entropy p + WuQubitOrderScore.entropy q) / 2) / Real.log 2

/-- The optimized score. The supremum is attained on the interval of interest. -/
noncomputable def WuQubitOrderScore.psi (t : ℝ) : ℝ :=
  sSup (Set.range (WuQubitOrderScore.score t))

/-- Wu's monotonicity question in §II.C on the full closed interval. -/
def wishpool_target_prop : Prop :=
  StrictMonoOn WuQubitOrderScore.psi (Set.Icc (0 : ℝ) (1 / 2))
