import Target
import Mathlib

private theorem marginal12 (E : tt_Experiment) (s₂ : Bool) :
    (∑ s₁ : Bool, tt_p12 E s₁ s₂) - tt_p2 E s₂ = -tt_sign s₂ * tt_t E 2/2 := by
  cases s₂ <;> simp [tt_p12, tt_p1, tt_transition12, tt_p2, tt_r, tt_sign] <;> ring

private theorem marginal123 (E : tt_Experiment) (s₂ s₃ : Bool) :
    (∑ s₁ : Bool, tt_p123 E s₁ s₂ s₃) - tt_p23 E s₂ s₃ =
      (-tt_sign s₂ * tt_t E 2/2) * tt_transition23 E s₂ s₃ := by
  simp only [tt_p123, ← Finset.sum_mul, tt_p23, ← sub_mul, marginal12]

private theorem marginalB_iff (E : tt_Experiment) : tt_B E ↔ tt_t E 2 = 0 := by
  constructor
  · intro h
    have a := marginal123 E true false
    have b := marginal123 E true true
    rw [h true false, sub_self] at a
    rw [h true true, sub_self] at b
    have sum : tt_transition23 E true false + tt_transition23 E true true = 1 := by
      simp [tt_transition23, tt_sign]
      ring
    have total := congrArg₂ (· + ·) a b
    rw [zero_add, ← mul_add, sum, mul_one] at total
    simp [tt_sign] at total
    linarith
  · intro h s₂ s₃
    have gap := marginal123 E s₂ s₃
    rw [h, mul_zero, zero_div, zero_mul] at gap
    exact sub_eq_zero.mp gap

private theorem rotateInitial (E : tt_Experiment) :
    tt_rotate E (tt_initial E) = ⟨1, tt_r E⟩ := by
  simp only [tt_rotate, tt_initial, tt_Branch.mk.injEq, true_and]
  funext i
  simp only [tt_r, tt_t, tt_u]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro E _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, marginal12 E, marginalB_iff E⟩
  · intro s₁ s₂ s₃
    simp [tt_op123, tt_initial, tt_project, tt_rotate, tt_finalProbability, tt_dot3,
      tt_p123, tt_p12, tt_p1, tt_transition12, tt_transition23, tt_u]
    ring
  · intro s₁ s₃
    simp [tt_op13, tt_initial, tt_project, tt_rotate, tt_finalProbability, tt_dot3,
      tt_p13, tt_p1, tt_u]
    ring
  · intro s₂ s₃
    simp [tt_op23, tt_initial, tt_project, tt_rotate, tt_finalProbability, tt_dot3,
      tt_p23, tt_p2, tt_r, tt_t, tt_u, tt_transition23]
    ring
  · intro s₁ s₂
    simp [tt_op12, tt_initial, tt_project, tt_rotate, tt_p12, tt_p1, tt_transition12, tt_u]
    ring
  · intro s₃
    simp [tt_op3, rotateInitial, tt_finalProbability, tt_p3]
  · intro s₂
    simp [tt_op2, rotateInitial, tt_project, tt_p2]
  · intro s₁ s₃
    cases s₁ <;> cases s₃ <;>
      simp [tt_delta, tt_p123, tt_p12, tt_p13, tt_transition12, tt_transition23, tt_dot3,
        tt_transverseDot, tt_sign] <;> ring
  · intro s₃
    cases s₃ <;> simp [tt_p13, tt_p1, tt_p3, tt_dot3, tt_r, tt_sign] <;> ring
  · intro s₃
    cases s₃ <;> simp [tt_p23, tt_p2, tt_p3, tt_transition23, tt_dot3, tt_transverseDot, tt_sign] <;> ring
