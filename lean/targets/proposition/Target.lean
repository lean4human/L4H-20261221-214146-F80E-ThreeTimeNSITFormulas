import Mathlib

open scoped Matrix

abbrev tt_V3 := Fin 3 → ℝ
abbrev tt_R3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def tt_normSq (v : tt_V3) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

noncomputable def tt_dot3 (v w : tt_V3) : ℝ := v 0*w 0 + v 1*w 1 + v 2*w 2

noncomputable def tt_transverseDot (v w : tt_V3) : ℝ := v 0*w 0 + v 1*w 1

structure tt_Experiment where
  n : tt_V3
  R : tt_R3
  w : tt_V3
  a : ℝ
  b : ℝ

noncomputable def tt_Valid (E : tt_Experiment) : Prop :=
  tt_normSq E.n ≤ 1 ∧ E.R.transpose * E.R = 1 ∧ E.R.det = 1 ∧
  tt_normSq E.w = 1 ∧ 0 ≤ E.b ∧ |E.a| + E.b ≤ 1

noncomputable def tt_u (E : tt_Experiment) : tt_V3 := fun i => E.R i 2

noncomputable def tt_t (E : tt_Experiment) : tt_V3 := fun i => E.R i 0 * E.n 0 + E.R i 1 * E.n 1

noncomputable def tt_r (E : tt_Experiment) : tt_V3 := fun i => tt_t E i + E.n 2 * tt_u E i

noncomputable def tt_sign (s : Bool) : ℝ := if s then 1 else -1

noncomputable def tt_p1 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * E.n 2)/2

noncomputable def tt_p2 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * tt_r E 2)/2

noncomputable def tt_p3 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * E.a + tt_sign s * E.b * tt_dot3 E.w (tt_r E))/2

noncomputable def tt_transition12 (E : tt_Experiment) (s₁ s₂ : Bool) : ℝ := (1 + tt_sign s₁*tt_sign s₂*tt_u E 2)/2

noncomputable def tt_transition23 (E : tt_Experiment) (s₂ s₃ : Bool) : ℝ := (1 + tt_sign s₃*E.a + tt_sign s₂*tt_sign s₃*E.b*E.w 2)/2

noncomputable def tt_p12 (E : tt_Experiment) (s₁ s₂ : Bool) : ℝ := tt_p1 E s₁ * tt_transition12 E s₁ s₂

noncomputable def tt_p23 (E : tt_Experiment) (s₂ s₃ : Bool) : ℝ := tt_p2 E s₂ * tt_transition23 E s₂ s₃

noncomputable def tt_p123 (E : tt_Experiment) (s₁ s₂ s₃ : Bool) : ℝ := tt_p12 E s₁ s₂ * tt_transition23 E s₂ s₃

noncomputable def tt_p13 (E : tt_Experiment) (s₁ s₃ : Bool) : ℝ :=
  tt_p1 E s₁ * (1 + tt_sign s₃ * E.a + tt_sign s₁ * tt_sign s₃ * E.b * tt_dot3 E.w (tt_u E))/2

noncomputable def tt_A (E : tt_Experiment) : Prop := ∀ s₃ : Bool, (∑ s₂ : Bool, tt_p23 E s₂ s₃) = tt_p3 E s₃

noncomputable def tt_B (E : tt_Experiment) : Prop := ∀ s₂ s₃ : Bool, (∑ s₁ : Bool, tt_p123 E s₁ s₂ s₃) = tt_p23 E s₂ s₃

noncomputable def tt_D (E : tt_Experiment) : Prop := ∀ s₃ : Bool, (∑ s₁ : Bool, tt_p13 E s₁ s₃) = tt_p3 E s₃

noncomputable def tt_delta (E : tt_Experiment) (s₁ s₃ : Bool) : ℝ := (∑ s₂ : Bool, tt_p123 E s₁ s₂ s₃) - tt_p13 E s₁ s₃

noncomputable def tt_violation (E : tt_Experiment) : ℝ :=
  max (max |tt_delta E false false| |tt_delta E false true|) (max |tt_delta E true false| |tt_delta E true true|)

/-- Trace and unnormalized Bloch vector of a qubit branch. -/
structure tt_Branch where
  weight : ℝ
  vector : tt_V3

noncomputable def tt_initial (E : tt_Experiment) : tt_Branch := ⟨1,E.n⟩

noncomputable def tt_project (X : tt_Branch) (s : Bool) : tt_Branch :=
  let weight := (X.weight + tt_sign s * X.vector 2)/2
  ⟨weight,![0,0,tt_sign s * weight]⟩

noncomputable def tt_rotate (E : tt_Experiment) (X : tt_Branch) : tt_Branch :=
  ⟨X.weight, fun i => E.R i 0 * X.vector 0 + E.R i 1 * X.vector 1 + E.R i 2 * X.vector 2⟩

noncomputable def tt_finalProbability (E : tt_Experiment) (X : tt_Branch) (s : Bool) : ℝ :=
  ((1+tt_sign s*E.a)*X.weight+tt_sign s*E.b*tt_dot3 E.w X.vector)/2

noncomputable def tt_op123 (E : tt_Experiment) (s₁ s₂ s₃ : Bool) : ℝ :=
  tt_finalProbability E (tt_project (tt_rotate E (tt_project (tt_initial E) s₁)) s₂) s₃

noncomputable def tt_op13 (E : tt_Experiment) (s₁ s₃ : Bool) : ℝ :=
  tt_finalProbability E (tt_rotate E (tt_project (tt_initial E) s₁)) s₃

noncomputable def tt_op23 (E : tt_Experiment) (s₂ s₃ : Bool) : ℝ :=
  tt_finalProbability E (tt_project (tt_rotate E (tt_initial E)) s₂) s₃

noncomputable def tt_op12 (E : tt_Experiment) (s₁ s₂ : Bool) : ℝ :=
  (tt_project (tt_rotate E (tt_project (tt_initial E) s₁)) s₂).weight

noncomputable def tt_op3 (E : tt_Experiment) (s₃ : Bool) : ℝ := tt_finalProbability E (tt_rotate E (tt_initial E)) s₃

noncomputable def tt_op2 (E : tt_Experiment) (s₂ : Bool) : ℝ := (tt_project (tt_rotate E (tt_initial E)) s₂).weight

def wishpool_target_prop : Prop :=
∀ E : tt_Experiment, tt_Valid E →
    ( (∀ s₁ s₂ s₃, tt_op123 E s₁ s₂ s₃ = tt_p123 E s₁ s₂ s₃) ∧
      (∀ s₁ s₃, tt_op13 E s₁ s₃ = tt_p13 E s₁ s₃) ∧
      (∀ s₂ s₃, tt_op23 E s₂ s₃ = tt_p23 E s₂ s₃) ∧
      (∀ s₁ s₂, tt_op12 E s₁ s₂ = tt_p12 E s₁ s₂) ∧
      (∀ s₃, tt_op3 E s₃ = tt_p3 E s₃) ∧ (∀ s₂, tt_op2 E s₂ = tt_p2 E s₂) ) ∧
    (∀ s₁ s₃, tt_delta E s₁ s₃ = -tt_p1 E s₁ * tt_sign s₁ * tt_sign s₃ * E.b * tt_transverseDot E.w (tt_u E)/2) ∧
    (∀ s₃, (∑ s₁ : Bool, tt_p13 E s₁ s₃)-tt_p3 E s₃ = -tt_sign s₃ * E.b * tt_dot3 E.w (tt_t E)/2) ∧
    (∀ s₃, (∑ s₂ : Bool, tt_p23 E s₂ s₃)-tt_p3 E s₃ = -tt_sign s₃ * E.b * tt_transverseDot E.w (tt_r E)/2) ∧
    (∀ s₂, (∑ s₁ : Bool, tt_p12 E s₁ s₂)-tt_p2 E s₂ = -tt_sign s₂ * tt_t E 2/2) ∧
    (tt_B E ↔ tt_t E 2 = 0)
