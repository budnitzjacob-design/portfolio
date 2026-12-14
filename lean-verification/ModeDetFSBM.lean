/-
  Mode-Deterministic Finite-State Buffered Machines Are Strictly Less Expressive
  Than General Finite-State Buffered Machines

  Resolves the open conjecture of Yang Wang and Tim Hunter,
  "On regular copying languages", Journal of Language Modelling 11(1):1-66 (2023),
  Section 6.2, Definition 11 and Figure 19 (also Yang Wang, UCLA PhD Dissertation,
  2024, Section 3.6.1, Definition 11 and Figure 3.19).

  Zero external dependencies (pure core Lean 4.36.0).
-/

namespace ModeDetFSBM

/-! ### 1. Core Definitions (Wang & Hunter 2023, Definitions 1–5 & 11) -/

inductive Mode where
  | n : Mode
  | b : Mode
  deriving DecidableEq, Repr

/-- A Finite-State Buffered Machine over alphabet `α` with finite state set `Fin N`. -/
structure FSBM (α : Type) (N : Nat) where
  I : Fin N → Prop
  F : Fin N → Prop
  G : Fin N → Prop
  H : Fin N → Prop
  gh_disj : ∀ q, ¬ (G q ∧ H q)
  delta : Fin N → Option α → Fin N → Prop

/-- A configuration `(input, state, buf, mode)` of an FSBM. -/
structure Config (α : Type) (N : Nat) where
  input : List α
  state : Fin N
  buf : List α
  mode : Mode
  deriving DecidableEq

def optToList {α : Type} : Option α → List α
  | none => []
  | some a => [a]

/-- One-step transition relation `⊢_M` (Definition 3). -/
inductive Step {α : Type} {N : Nat} (M : FSBM α N) : Config α N → Config α N → Prop where
  | step_n {q₁ q₂ : Fin N} {x : Option α} {u : List α} :
      M.delta q₁ x q₂ → ¬ M.G q₁ → ¬ M.H q₂ →
      Step M ⟨optToList x ++ u, q₁, [], .n⟩ ⟨u, q₂, [], .n⟩
  | step_b {q₁ q₂ : Fin N} {x : Option α} {u v : List α} :
      M.delta q₁ x q₂ → ¬ M.H q₁ → ¬ M.G q₂ →
      Step M ⟨optToList x ++ u, q₁, v, .b⟩ ⟨u, q₂, v ++ optToList x, .b⟩
  | step_nb {q : Fin N} {u : List α} :
      M.G q →
      Step M ⟨u, q, [], .n⟩ ⟨u, q, [], .b⟩
  | step_bn {q : Fin N} {v w : List α} :
      M.H q →
      Step M ⟨v ++ w, q, v, .b⟩ ⟨w, q, [], .n⟩

/-- Reflexive-transitive closure `⊢*_M`. -/
inductive Steps {α : Type} {N : Nat} (M : FSBM α N) : Config α N → Config α N → Prop where
  | refl (c : Config α N) : Steps M c c
  | head {c₁ c₂ c₃ : Config α N} : Step M c₁ c₂ → Steps M c₂ c₃ → Steps M c₁ c₃

theorem Steps.single {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Step M c₁ c₂) : Steps M c₁ c₂ :=
  Steps.head h (Steps.refl c₂)

theorem Steps.trans {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ c₃ : Config α N}
    (h₁ : Steps M c₁ c₂) (h₂ : Steps M c₂ c₃) : Steps M c₁ c₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hs _ ih => exact Steps.head hs (ih h₂)

theorem Steps.tail {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ c₃ : Config α N}
    (h₁ : Steps M c₁ c₂) (h₂ : Step M c₂ c₃) : Steps M c₁ c₃ :=
  Steps.trans h₁ (Steps.single h₂)

/-- Acceptance of `w` from a specific initial state `q₀` (Definitions 4–5). -/
def AcceptsFrom {α : Type} {N : Nat} (M : FSBM α N) (q₀ : Fin N) (w : List α) : Prop :=
  M.I q₀ ∧ ∃ qf, M.F qf ∧ Steps M ⟨w, q₀, [], .n⟩ ⟨[], qf, [], .n⟩

/-- Language recognized by `M` (Definition 5). -/
def Accepts {α : Type} {N : Nat} (M : FSBM α N) (w : List α) : Prop :=
  ∃ q₀, AcceptsFrom M q₀ w

/-- Mode-determinism (Definition 11 of Wang & Hunter 2023). -/
def ModeDeterministic {α : Type} {N : Nat} (M : FSBM α N) : Prop :=
  ¬ ∃ (C C₁ C₂ : Config α N),
    C₁.input = [] ∧ C₂.input = [] ∧
    Steps M C C₁ ∧ Steps M C C₂ ∧
    ¬ Steps M C₁ C₂ ∧ ¬ Steps M C₂ C₁ ∧
    C₁.mode ≠ C₂.mode

/-! ### 2. Structural Invariants and Right-Invariance of `⊢_M` -/

theorem optToList_length_le {α : Type} (x : Option α) : (optToList x).length ≤ 1 := by
  cases x <;> simp [optToList]

theorem step_is_suffix {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Step M c₁ c₂) : ∃ p, c₁.input = p ++ c₂.input := by
  cases h with
  | step_n _ _ _ => exact ⟨_, rfl⟩
  | step_b _ _ _ => exact ⟨_, rfl⟩
  | step_nb _ => exact ⟨[], rfl⟩
  | step_bn _ => exact ⟨_, rfl⟩

theorem steps_is_suffix {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Steps M c₁ c₂) : ∃ p, c₁.input = p ++ c₂.input := by
  induction h with
  | refl _ => exact ⟨[], rfl⟩
  | head hs _ ih =>
    obtain ⟨p₁, hp₁⟩ := step_is_suffix hs
    obtain ⟨p₂, hp₂⟩ := ih
    exact ⟨p₁ ++ p₂, by rw [hp₁, hp₂, List.append_assoc]⟩

theorem suffix_eq_drop {α : Type} {w p u : List α} (h : w = p ++ u) :
    u = w.drop (w.length - u.length) := by
  have hlen : p.length = w.length - u.length := by
    have := congrArg List.length h
    simp [List.length_append] at this
    omega
  rw [← hlen, h, List.drop_left]

theorem step_input_length_le {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Step M c₁ c₂) : c₂.input.length ≤ c₁.input.length := by
  cases h <;> simp [List.length_append]

theorem steps_input_length_le {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Steps M c₁ c₂) : c₂.input.length ≤ c₁.input.length := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | head hs _ ih => exact Nat.le_trans ih (step_input_length_le hs)

theorem step_buf_plus_input_le {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Step M c₁ c₂) : c₂.buf.length + c₂.input.length ≤ c₁.buf.length + c₁.input.length := by
  cases h <;> simp [List.length_append] <;> omega

theorem steps_buf_plus_input_le {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Steps M c₁ c₂) : c₂.buf.length + c₂.input.length ≤ c₁.buf.length + c₁.input.length := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | head hs _ ih => exact Nat.le_trans ih (step_buf_plus_input_le hs)

/-- Forward right-invariance: appending a suffix `y` to the input preserves transitions. -/
theorem step_append_suffix {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Step M c₁ c₂) (y : List α) :
    Step M ⟨c₁.input ++ y, c₁.state, c₁.buf, c₁.mode⟩
           ⟨c₂.input ++ y, c₂.state, c₂.buf, c₂.mode⟩ := by
  cases h with
  | step_n hd hG hH =>
    rw [List.append_assoc]
    exact Step.step_n hd hG hH
  | step_b hd hH hG =>
    rw [List.append_assoc]
    exact Step.step_b hd hH hG
  | step_nb hG =>
    exact Step.step_nb hG
  | step_bn hH =>
    rw [List.append_assoc]
    exact Step.step_bn hH

theorem steps_append_suffix {α : Type} {N : Nat} {M : FSBM α N} {c₁ c₂ : Config α N}
    (h : Steps M c₁ c₂) (y : List α) :
    Steps M ⟨c₁.input ++ y, c₁.state, c₁.buf, c₁.mode⟩
            ⟨c₂.input ++ y, c₂.state, c₂.buf, c₂.mode⟩ := by
  induction h with
  | refl _ => exact Steps.refl _
  | head hs _ ih => exact Steps.head (step_append_suffix hs y) ih

/-- List helper: if `r₁ ++ y = p ++ u₂` and `y.length ≤ u₂.length`, then `u₂ = r₂ ++ y` and `r₁ = p ++ r₂`. -/
theorem list_suffix_strip {α : Type} {r₁ y p u₂ : List α}
    (heq : r₁ ++ y = p ++ u₂) (hlen : y.length ≤ u₂.length) :
    ∃ r₂, u₂ = r₂ ++ y ∧ r₁ = p ++ r₂ := by
  have htake : u₂ = u₂.take (u₂.length - y.length) ++ u₂.drop (u₂.length - y.length) :=
    (List.take_append_drop _ _).symm
  have hlen_tot : r₁.length + y.length = p.length + u₂.length := by
    have := congrArg List.length heq
    simp [List.length_append] at this
    exact this
  have hdrop : (r₁ ++ y).drop (r₁.length) = (p ++ u₂).drop (r₁.length) :=
    congrArg (List.drop r₁.length) heq
  rw [List.drop_left] at hdrop
  have hr1_ge : p.length ≤ r₁.length := by omega
  have hdrop2 : (p ++ u₂).drop r₁.length = u₂.drop (r₁.length - p.length) := by
    rw [List.drop_append]
    simp [hr1_ge]
  rw [hdrop2] at hdrop
  have hdiff : r₁.length - p.length = u₂.length - y.length := by omega
  rw [hdiff] at hdrop
  refine ⟨u₂.take (u₂.length - y.length), ?_, ?_⟩
  · conv => lhs; rw [htake]
    rw [← hdrop]
  · have h1 : r₁ ++ y = (p ++ u₂.take (u₂.length - y.length)) ++ y := by
      rw [heq, List.append_assoc]
      congr 1
      conv => lhs; rw [htake]
      rw [← hdrop]
    exact List.append_cancel_right h1

/-- Backward right-invariance for one step. -/
theorem step_strip_suffix {α : Type} {N : Nat} {M : FSBM α N}
    {r₁ y : List α} {q₁ : Fin N} {v₁ : List α} {m₁ : Mode} {c₂ : Config α N}
    (h : Step M ⟨r₁ ++ y, q₁, v₁, m₁⟩ c₂) (hlen : y.length ≤ c₂.input.length) :
    ∃ r₂, c₂.input = r₂ ++ y ∧ Step M ⟨r₁, q₁, v₁, m₁⟩ ⟨r₂, c₂.state, c₂.buf, c₂.mode⟩ := by
  generalize hc : (⟨r₁ ++ y, q₁, v₁, m₁⟩ : Config α N) = c₁ at h
  cases h with
  | @step_n q₁' q₂' x u hd hG hH =>
    injection hc with h_in h_st h_buf h_mod
    subst h_st h_buf h_mod
    obtain ⟨r₂, hu, hr₁⟩ := list_suffix_strip h_in hlen
    refine ⟨r₂, hu, ?_⟩
    rw [hr₁]
    exact Step.step_n hd hG hH
  | @step_b q₁' q₂' x u v hd hH hG =>
    injection hc with h_in h_st h_buf h_mod
    subst h_st h_buf h_mod
    obtain ⟨r₂, hu, hr₁⟩ := list_suffix_strip h_in hlen
    refine ⟨r₂, hu, ?_⟩
    rw [hr₁]
    exact Step.step_b hd hH hG
  | @step_nb q' u hG =>
    injection hc with h_in h_st h_buf h_mod
    subst h_st h_buf h_mod
    exact ⟨r₁, h_in.symm, Step.step_nb hG⟩
  | @step_bn q' v w hH =>
    injection hc with h_in h_st h_buf h_mod
    subst h_st h_buf h_mod
    obtain ⟨r₂, hw, hr₁⟩ := list_suffix_strip h_in hlen
    refine ⟨r₂, hw, ?_⟩
    rw [hr₁]
    exact Step.step_bn hH

/-- Backward right-invariance for multi-step runs. -/
theorem steps_strip_suffix {α : Type} {N : Nat} {M : FSBM α N}
    {r₁ y : List α} {q₁ : Fin N} {v₁ : List α} {m₁ : Mode}
    {q₂ : Fin N} {v₂ : List α} {m₂ : Mode}
    (h : Steps M ⟨r₁ ++ y, q₁, v₁, m₁⟩ ⟨y, q₂, v₂, m₂⟩) :
    Steps M ⟨r₁, q₁, v₁, m₁⟩ ⟨[], q₂, v₂, m₂⟩ := by
  generalize hc₁ : (⟨r₁ ++ y, q₁, v₁, m₁⟩ : Config α N) = c₁ at h
  generalize hc₂ : (⟨y, q₂, v₂, m₂⟩ : Config α N) = c₂ at h
  induction h generalizing r₁ q₁ v₁ m₁ with
  | refl _ =>
    rw [← hc₁] at hc₂
    injection hc₂ with h_in h_st h_buf h_mod
    subst h_st h_buf h_mod
    have hr : r₁ = [] := by
      have := congrArg List.length h_in
      simp [List.length_append] at this
      exact this
    subst hr
    exact Steps.refl _
  | @head c₁' c_mid c₂' hs hrest ih =>
    subst hc₁ hc₂
    have hlen : y.length ≤ c_mid.input.length := steps_input_length_le hrest
    obtain ⟨r_mid, hmid_in, hs'⟩ := step_strip_suffix hs hlen
    cases c_mid with
    | mk in_m st_m buf_m mod_m =>
      dsimp only at hmid_in hs'
      subst hmid_in
      exact Steps.head hs' (ih rfl rfl)

/-! ### 3. Mode-Determinism Obstruction Lemma -/

theorem step_empty_input_empty_buf {α : Type} {N : Nat} {M : FSBM α N}
    {q : Fin N} {m : Mode} {c : Config α N}
    (h : Step M ⟨[], q, [], m⟩ c) : c.input = [] ∧ c.buf = [] := by
  generalize hc : (⟨[], q, [], m⟩ : Config α N) = c₀ at h
  cases h with
  | @step_n q₁ q₂ x u _ _ _ =>
    injection hc with h_in _ _ _
    have hu : u = [] := (List.append_eq_nil_iff.mp h_in.symm).2
    exact ⟨hu, rfl⟩
  | @step_b q₁ q₂ x u v _ _ _ =>
    injection hc with h_in _ h_buf _
    have h1 := List.append_eq_nil_iff.mp h_in.symm
    dsimp only
    rw [h1.1, h1.2, ← h_buf]
    exact ⟨rfl, rfl⟩
  | step_nb _ =>
    injection hc with h_in _ _ _
    exact ⟨h_in.symm, rfl⟩
  | @step_bn q' v w _ =>
    injection hc with h_in _ h_buf _
    rw [← h_buf] at h_in
    simp at h_in
    exact ⟨h_in, rfl⟩

theorem steps_empty_input_empty_buf {α : Type} {N : Nat} {M : FSBM α N}
    {q : Fin N} {m : Mode} {c : Config α N}
    (h : Steps M ⟨[], q, [], m⟩ c) : c.input = [] ∧ c.buf = [] := by
  generalize hc₀ : (⟨[], q, [], m⟩ : Config α N) = c₀ at h
  induction h generalizing q m with
  | refl _ =>
    subst hc₀
    exact ⟨rfl, rfl⟩
  | @head c₁ c₂ c₃ hs hrest ih =>
    subst hc₀
    obtain ⟨h2in, h2buf⟩ := step_empty_input_empty_buf hs
    cases c₂ with
    | mk in2 st2 buf2 mod2 =>
      dsimp only at h2in h2buf
      subst h2in h2buf
      exact ih rfl

theorem step_empty_input_nonempty_buf_b {α : Type} {N : Nat} {M : FSBM α N}
    {q : Fin N} {v : List α} {c : Config α N}
    (hv : v ≠ []) (h : Step M ⟨[], q, v, .b⟩ c) :
    c.input = [] ∧ c.buf = v ∧ c.mode = .b := by
  generalize hc : (⟨[], q, v, .b⟩ : Config α N) = c₀ at h
  cases h with
  | step_n _ _ _ =>
    injection hc with _ _ _ h_mod
    exact Mode.noConfusion h_mod
  | @step_b q₁ q₂ x u v' _ _ _ =>
    injection hc with h_in _ h_buf _
    have h1 := List.append_eq_nil_iff.mp h_in.symm
    dsimp only
    rw [h1.1, h1.2, ← h_buf]
    simp
  | step_nb _ =>
    injection hc with _ _ _ h_mod
    exact Mode.noConfusion h_mod
  | @step_bn q' v' w _ =>
    injection hc with h_in _ h_buf _
    have h1 := List.append_eq_nil_iff.mp h_in.symm
    rw [← h_buf] at h1
    exact absurd h1.1 hv

theorem steps_empty_input_nonempty_buf_b {α : Type} {N : Nat} {M : FSBM α N}
    {q : Fin N} {v : List α} {c : Config α N}
    (hv : v ≠ []) (h : Steps M ⟨[], q, v, .b⟩ c) :
    c.input = [] ∧ c.buf = v ∧ c.mode = .b := by
  generalize hc₀ : (⟨[], q, v, .b⟩ : Config α N) = c₀ at h
  induction h generalizing q with
  | refl _ =>
    subst hc₀
    exact ⟨rfl, rfl, rfl⟩
  | @head c₁ c₂ c₃ hs hrest ih =>
    subst hc₀
    obtain ⟨h2in, h2buf, h2mod⟩ := step_empty_input_nonempty_buf_b hv hs
    cases c₂ with
    | mk in2 st2 buf2 mod2 =>
      dsimp only at h2in h2buf h2mod
      subst h2in h2buf h2mod
      exact ih rfl

/-- Core obstruction: a mode-deterministic FSBM cannot reach both mode `n` and
    mode `b` with a nonempty buffer on the same input `x` from the same initial state. -/
theorem mode_det_obstruction {α : Type} {N : Nat} {M : FSBM α N}
    (hmd : ModeDeterministic M) {x : List α} {q₀ q₁ q₂ : Fin N} {v₂ : List α}
    (h₁ : Steps M ⟨x, q₀, [], .n⟩ ⟨[], q₁, [], .n⟩)
    (h₂ : Steps M ⟨x, q₀, [], .n⟩ ⟨[], q₂, v₂, .b⟩) :
    v₂ = [] := by
  by_cases hv : v₂ = []
  · exact hv
  · exfalso
    apply hmd
    refine ⟨⟨x, q₀, [], .n⟩, ⟨[], q₁, [], .n⟩, ⟨[], q₂, v₂, .b⟩, rfl, rfl, h₁, h₂, ?_, ?_, ?_⟩
    · intro h12
      have hbuf := (steps_empty_input_empty_buf h12).2
      dsimp only at hbuf
      exact hv hbuf
    · intro h21
      have hmod := (steps_empty_input_nonempty_buf_b hv h21).2.2
      exact Mode.noConfusion hmod
    · exact Mode.noConfusion

/-! ### 4. Boundary-Crossing Lemma: Forced Empty-Buffer Cut -/

theorem exists_crossing_step {α : Type} {N : Nat} {M : FSBM α N}
    {c_start c_end : Config α N} (K : Nat)
    (h : Steps M c_start c_end)
    (hgt : K < c_start.input.length)
    (hle : c_end.input.length ≤ K) :
    ∃ c_prev c_next,
      Steps M c_start c_prev ∧
      Step M c_prev c_next ∧
      Steps M c_next c_end ∧
      K < c_prev.input.length ∧
      c_next.input.length ≤ K := by
  induction h with
  | refl _ => omega
  | @head c₁ c₂ c₃ hs hrest ih =>
    by_cases h2 : c₂.input.length ≤ K
    · exact ⟨c₁, c₂, Steps.refl c₁, hs, hrest, hgt, h2⟩
    · have hgt2 : K < c₂.input.length := by omega
      obtain ⟨cp, cn, h1, h2s, h3, h4, h5⟩ := ih hgt2 hle
      exact ⟨cp, cn, Steps.head hs h1, h2s, h3, h4, h5⟩

/-- If `M` is mode-deterministic and accepts both a prefix `w.take L` (with `L ≥ 1`)
    and `w` itself from the SAME initial state `q₀`, then the accepting run on `w`
    must pass through an empty-buffer configuration at some consumed length `t ∈ [L, 2L)`. -/
theorem exists_empty_buf_cut {α : Type} {N : Nat} {M : FSBM α N}
    (hmd : ModeDeterministic M) {q₀ : Fin N} {w : List α} {L : Nat}
    (hL_pos : 0 < L) (hL_le : L ≤ w.length)
    (hpref : AcceptsFrom M q₀ (w.take L))
    (hfull : AcceptsFrom M q₀ w) :
    ∃ (t : Nat) (p : Fin N) (m : Mode),
      L ≤ t ∧ t < 2 * L ∧ t ≤ w.length ∧
      Steps M ⟨w.take t, q₀, [], .n⟩ ⟨[], p, [], m⟩ ∧
      ∃ qf, M.F qf ∧ Steps M ⟨w.drop t, p, [], m⟩ ⟨[], qf, [], .n⟩ := by
  obtain ⟨_, qf_p, _, hrun_p⟩ := hpref
  obtain ⟨_, qf, hFf, hrun_f⟩ := hfull
  have hgt : w.length - L < w.length := by omega
  have hle : ([] : List α).length ≤ w.length - L := by simp
  obtain ⟨cp, cn, h1, hs, h3, hcp_gt, hcn_le⟩ :=
    exists_crossing_step (w.length - L) hrun_f hgt hle
  have h12 : Steps M ⟨w, q₀, [], .n⟩ cn := Steps.tail h1 hs
  have hcn_len_le : cn.input.length ≤ w.length := steps_input_length_le h12
  have hcp_len_le : cp.input.length ≤ w.length := steps_input_length_le h1
  obtain ⟨p_suf, hp_suf⟩ := steps_is_suffix h12
  have hcn_drop : cn.input = w.drop (w.length - cn.input.length) := suffix_eq_drop hp_suf
  cases hs with
  | @step_n q₁ q₂ x u hd hG hH =>
    dsimp only at hcp_gt hcn_le hcn_len_le hcp_len_le hcn_drop h12 h3
    have hx : (optToList x).length ≤ 1 := optToList_length_le x
    rw [List.length_append] at hcp_gt
    have hu_len : u.length = w.length - L := by omega
    have hsub : w.length - u.length = L := by omega
    rw [hsub] at hcn_drop
    rw [hcn_drop] at h12 h3
    have hsplit : w = w.take L ++ w.drop L := (List.take_append_drop L w).symm
    have h12' : Steps M ⟨w.take L ++ w.drop L, q₀, [], .n⟩ ⟨w.drop L, q₂, [], .n⟩ := by
      rw [← hsplit]; exact h12
    refine ⟨L, q₂, .n, Nat.le_refl L, by omega, hL_le,
      steps_strip_suffix h12', qf, hFf, h3⟩
  | @step_b q₁ q₂ x u v hd hH hG =>
    dsimp only at hcp_gt hcn_le hcn_len_le hcp_len_le hcn_drop h12 h3
    have hx : (optToList x).length ≤ 1 := optToList_length_le x
    rw [List.length_append] at hcp_gt
    have hu_len : u.length = w.length - L := by omega
    have hsub : w.length - u.length = L := by omega
    rw [hsub] at hcn_drop
    rw [hcn_drop] at h12 h3
    have hsplit : w = w.take L ++ w.drop L := (List.take_append_drop L w).symm
    have h12' : Steps M ⟨w.take L ++ w.drop L, q₀, [], .n⟩
        ⟨w.drop L, q₂, v ++ optToList x, .b⟩ := by
      rw [← hsplit]; exact h12
    have hstrip := steps_strip_suffix h12'
    have hbuf_empty : v ++ optToList x = [] :=
      mode_det_obstruction hmd hrun_p hstrip
    rw [hbuf_empty] at hstrip h3
    refine ⟨L, q₂, .b, Nat.le_refl L, by omega, hL_le,
      hstrip, qf, hFf, h3⟩
  | @step_nb q u hG =>
    dsimp only at hcp_gt hcn_le
    omega
  | @step_bn q v u hH =>
    dsimp only at hcp_gt hcn_le hcn_len_le hcp_len_le hcn_drop h12 h3
    have hbuf_le := steps_buf_plus_input_le h1
    dsimp only at hbuf_le
    simp only [List.length_nil, Nat.zero_add, List.length_append] at hbuf_le
    rw [List.length_append] at hcp_gt hcp_len_le
    let t := w.length - u.length
    have ht_ge : L ≤ t := by omega
    have ht_lt : t < 2 * L := by omega
    have ht_le : t ≤ w.length := Nat.sub_le _ _
    have h12_drop : Steps M ⟨w, q₀, [], .n⟩ ⟨w.drop t, q, [], .n⟩ := by
      rw [← hcn_drop]; exact h12
    have h3_drop : Steps M ⟨w.drop t, q, [], .n⟩ ⟨[], qf, [], .n⟩ := by
      rw [← hcn_drop]; exact h3
    have hsplit : w = w.take t ++ w.drop t := (List.take_append_drop t w).symm
    have h12' : Steps M ⟨w.take t ++ w.drop t, q₀, [], .n⟩ ⟨w.drop t, q, [], .n⟩ := by
      rw [← hsplit]; exact h12_drop
    refine ⟨t, q, .n, ht_ge, ht_lt, ht_le,
      steps_strip_suffix h12', qf, hFf, h3_drop⟩

/-! ### 5. Elementary Pigeonhole Principle and Growth Bound -/

/-- Pigeonhole principle on `Fin`: if `B < A`, any `f : Fin A → Fin B` has a collision. -/
theorem fin_pigeonhole : ∀ (B A : Nat) (f : Fin A → Fin B),
    B < A → ∃ (x y : Fin A), x ≠ y ∧ f x = f y := by
  intro B
  induction B with
  | zero =>
    intro A f hlt
    exact Fin.elim0 (f ⟨0, hlt⟩)
  | succ B ih =>
    intro A f hlt
    cases A with
    | zero => omega
    | succ A =>
      by_cases hex : ∃ (i : Fin A), f ⟨i.val, by omega⟩ = f ⟨A, by omega⟩
      · obtain ⟨i, hi⟩ := hex
        refine ⟨⟨i.val, by omega⟩, ⟨A, by omega⟩, ?_, hi⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      · have hne : ∀ (i : Fin A), f ⟨i.val, by omega⟩ ≠ f ⟨A, by omega⟩ := by
          intro i hi; exact hex ⟨i, hi⟩
        let lastVal := (f ⟨A, by omega⟩).val
        let g : Fin A → Fin B := fun i =>
          if hlt' : (f ⟨i.val, by omega⟩).val < lastVal then
            ⟨(f ⟨i.val, by omega⟩).val, by have := (f ⟨A, by omega⟩).isLt; omega⟩
          else
            ⟨(f ⟨i.val, by omega⟩).val - 1, by
              have hne_val : (f ⟨i.val, by omega⟩).val ≠ lastVal := by
                intro heq; exact hne i (Fin.ext heq)
              have := (f ⟨i.val, by omega⟩).isLt
              omega⟩
        obtain ⟨i, j, hij, hgeq⟩ := ih A g (by omega)
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, ?_⟩
        · intro heq
          apply hij
          exact Fin.ext (by have := congrArg Fin.val heq; exact this)
        · have hne_i : (f ⟨i.val, by omega⟩).val ≠ lastVal := fun h => hne i (Fin.ext h)
          have hne_j : (f ⟨j.val, by omega⟩).val ≠ lastVal := fun h => hne j (Fin.ext h)
          have hgval := congrArg Fin.val hgeq
          dsimp only [g] at hgval
          split at hgval <;> split at hgval <;> dsimp only at hgval <;> apply Fin.ext <;> omega

/-- `2^n` eventually beats `C * n` for any constant `C`. -/
theorem pow2_gt_linear (C : Nat) : ∃ n : Nat, 2 ≤ n ∧ C * n < 2 ^ n := by
  have h_id : ∀ k : Nat, k < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  refine ⟨C + 2 + (C + 2), by omega, ?_⟩
  have h1 : C + 2 < 2 ^ (C + 2) := h_id (C + 2)
  have hpow : 2 ^ (C + 2 + (C + 2)) = 2 ^ (C + 2) * 2 ^ (C + 2) := Nat.pow_add 2 (C + 2) (C + 2)
  rw [hpow]
  have h4 : C * (C + 2 + (C + 2)) ≤ (C + 2) * (2 * (C + 2)) := by
    have : C + 2 + (C + 2) = 2 * (C + 2) := by omega
    rw [this]
    exact Nat.mul_le_mul_right _ (by omega)
  have hge2 : 2 * (C + 2) ≤ 2 ^ (C + 2) := by
    clear h1 hpow h4
    induction C with
    | zero => decide
    | succ c ihc =>
      rw [show c + 1 + 2 = (c + 2) + 1 by omega, Nat.pow_succ]
      omega
  have h5 : (C + 2) * (2 * (C + 2)) < 2 ^ (C + 2) * 2 ^ (C + 2) := by
    calc (C + 2) * (2 * (C + 2))
        ≤ (C + 2) * 2 ^ (C + 2) := Nat.mul_le_mul_left _ hge2
      _ < 2 ^ (C + 2) * 2 ^ (C + 2) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
  omega

/-! ### 6. Binary Words and Iterated Copy Families -/

/-- `bitsOfNat n k` is the `n`-bit binary representation of `k`, of length `n`. -/
def bitsOfNat : (n : Nat) → Nat → List Bool
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: bitsOfNat n (k / 2)

theorem bitsOfNat_length (n k : Nat) : (bitsOfNat n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [bitsOfNat, ih]

theorem bitsOfNat_inj (n : Nat) {k₁ k₂ : Nat} (h₁ : k₁ < 2 ^ n) (h₂ : k₂ < 2 ^ n)
    (heq : bitsOfNat n k₁ = bitsOfNat n k₂) : k₁ = k₂ := by
  induction n generalizing k₁ k₂ with
  | zero => simp at h₁ h₂; omega
  | succ n ih =>
    simp [bitsOfNat] at heq
    obtain ⟨hmod, hdiv⟩ := heq
    have h1' : k₁ / 2 < 2 ^ n := by rw [Nat.pow_succ] at h₁; omega
    have h2' : k₂ / 2 < 2 ^ n := by rw [Nat.pow_succ] at h₂; omega
    have hq := ih h1' h2' hdiv
    have hm : k₁ % 2 = k₂ % 2 := by
      have hm1 : k₁ % 2 = 0 ∨ k₁ % 2 = 1 := by omega
      have hm2 : k₂ % 2 = 0 ∨ k₂ % 2 = 1 := by omega
      rcases hm1 with h | h <;> rcases hm2 with h' | h' <;> simp [h, h'] at hmod <;> omega
    omega

/-- Repeat a list `k` times. -/
def repeatList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, u => u ++ repeatList k u

theorem repeatList_length {α : Type} (k : Nat) (u : List α) :
    (repeatList k u).length = k * u.length := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    simp [repeatList, List.length_append, ih, Nat.succ_mul]
    omega

theorem repeatList_add {α : Type} (a b : Nat) (u : List α) :
    repeatList (a + b) u = repeatList a u ++ repeatList b u := by
  induction a with
  | zero => simp [repeatList]
  | succ a ih =>
    rw [Nat.succ_add, repeatList, repeatList, ih, List.append_assoc]

theorem repeatList_take_prefix {α : Type} {a b : Nat} (hab : a ≤ b) (u : List α) :
    (repeatList b u).take (a * u.length) = repeatList a u := by
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  conv => lhs; rw [hb, repeatList_add]
  rw [← repeatList_length a u, List.take_left]

theorem repeatList_drop_prefix {α : Type} {a b : Nat} (hab : a ≤ b) (u : List α) :
    (repeatList b u).drop (a * u.length) = repeatList (b - a) u := by
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  conv => lhs; rw [hb, repeatList_add]
  rw [← repeatList_length a u, List.drop_left]

theorem repeatList_two_mul {α : Type} (k : Nat) (u : List α) :
    repeatList (2 * k) u = repeatList k u ++ repeatList k u := by
  rw [Nat.two_mul, repeatList_add]

theorem repeatList_take_one {α : Type} {k : Nat} (hk : 1 ≤ k) (u : List α) :
    (repeatList k u).take u.length = u := by
  have := repeatList_take_prefix hk u
  simp [repeatList] at this
  exact this

/-! ### 7. Main Separation Theorem -/

/-- Packed witness of an empty-buffer cut for a binary word `u` of length `n`. -/
structure CutWitness {N : Nat} (M : FSBM Bool N) (n : Nat) (u : List Bool) where
  i : Fin (N + 1)
  j : Fin (N + 1)
  t : Nat
  p : Fin N
  m : Mode
  q₀ : Fin N
  hij : i.val < j.val
  ht_ge : 2 * 4 ^ i.val * n ≤ t
  ht_lt : t < 2 * (2 * 4 ^ i.val * n)
  ht_le : t ≤ (repeatList (2 * 4 ^ j.val) u).length
  hI : M.I q₀
  hpre : Steps M ⟨(repeatList (2 * 4 ^ j.val) u).take t, q₀, [], .n⟩ ⟨[], p, [], m⟩
  hsuf : ∃ qf, M.F qf ∧ Steps M ⟨(repeatList (2 * 4 ^ j.val) u).drop t, p, [], m⟩ ⟨[], qf, [], .n⟩

/-- Helper for unpacking base-`d` encoding `q₁ * d + r₁ = q₂ * d + r₂`. -/
theorem div_mod_unique {d q₁ q₂ r₁ r₂ : Nat}
    (hr₁ : r₁ < d) (hr₂ : r₂ < d) (heq : q₁ * d + r₁ = q₂ * d + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hr₁
  have hmod : r₁ = r₂ := by
    have h1 := congrArg (· % d) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h1
    exact h1
  have hdiv : q₁ = q₂ := by
    have h1 := congrArg (· / d) heq
    rw [Nat.mul_comm q₁ d, Nat.mul_comm q₂ d,
        Nat.mul_add_div hd, Nat.mul_add_div hd,
        Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at h1
    omega
  exact ⟨hdiv, hmod⟩

/-- Any language `L` over `Bool` that contains all iterated power-of-four squares
    `u^{2 · 4^r}` (for `|u| ≥ 2, r ≥ 0`) and is contained in `{ww | w ∈ Bool*}`
    cannot be recognized by any mode-deterministic FSBM. -/
theorem no_mode_det_fsbm_for_copy_between
    (L : List Bool → Prop)
    (h_has_powers : ∀ (u : List Bool) (r : Nat), 2 ≤ u.length → L (repeatList (2 * 4 ^ r) u))
    (h_only_squares : ∀ w, L w → ∃ v, w = v ++ v)
    (N : Nat) (M : FSBM Bool N) (hmd : ModeDeterministic M)
    (hlang : ∀ w, Accepts M w ↔ L w) : False := by
  have hN_pos : 0 < N := by
    have hacc : Accepts M (repeatList (2 * 4 ^ 0) [false, false]) :=
      (hlang _).mpr (h_has_powers [false, false] 0 (by decide))
    obtain ⟨q₀, _⟩ := hacc
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) q₀.isLt
  let K_i := N + 1
  let K_j := N + 1
  let K_off := 2 * 4 ^ N
  let C := K_i * K_j * K_off * N * 2
  obtain ⟨n, hn2, hpow_gt⟩ := pow2_gt_linear C
  let wordOf (idx : Fin (2 ^ n)) : List Bool := bitsOfNat n idx.val
  have hword_len : ∀ idx, (wordOf idx).length = n := fun idx => bitsOfNat_length n idx.val
  have h_nonempty : ∀ idx : Fin (2 ^ n), Nonempty (CutWitness M n (wordOf idx)) := by
    intro idx
    have hacc_r : ∀ r : Fin (N + 1), ∃ q₀ : Fin N,
        AcceptsFrom M q₀ (repeatList (2 * 4 ^ r.val) (wordOf idx)) := by
      intro r
      exact (hlang _).mpr (h_has_powers (wordOf idx) r.val (by rw [hword_len]; omega))
    let q0_of : Fin (N + 1) → Fin N := fun r => Classical.choose (hacc_r r)
    have hq0_spec : ∀ r, AcceptsFrom M (q0_of r) (repeatList (2 * 4 ^ r.val) (wordOf idx)) :=
      fun r => Classical.choose_spec (hacc_r r)
    obtain ⟨r₁, r₂, hr_ne, hr_eq⟩ := fin_pigeonhole N (N + 1) q0_of (Nat.lt_succ_self N)
    have hlt_or : r₁.val < r₂.val ∨ r₂.val < r₁.val := by
      have : r₁.val ≠ r₂.val := fun h => hr_ne (Fin.ext h)
      omega
    have ⟨i, j, hij, hq_eq⟩ : ∃ (i j : Fin (N + 1)), i.val < j.val ∧ q0_of i = q0_of j := by
      rcases hlt_or with h | h
      · exact ⟨r₁, r₂, h, hr_eq⟩
      · exact ⟨r₂, r₁, h, hr_eq.symm⟩
    let w := repeatList (2 * 4 ^ j.val) (wordOf idx)
    let L_len := 2 * 4 ^ i.val * n
    have h4le : 2 * 4 ^ i.val ≤ 2 * 4 ^ j.val :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
    have hL_pos : 0 < L_len := by
      have : 0 < 4 ^ i.val := Nat.pow_pos (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hw_len : w.length = 2 * 4 ^ j.val * n := by
      rw [repeatList_length, hword_len]
    have hL_le : L_len ≤ w.length := by
      rw [hw_len]
      exact Nat.mul_le_mul_right n h4le
    have htake_eq : w.take L_len = repeatList (2 * 4 ^ i.val) (wordOf idx) := by
      have h1 : L_len = (2 * 4 ^ i.val) * (wordOf idx).length := by rw [hword_len]
      rw [h1]
      exact repeatList_take_prefix h4le (wordOf idx)
    have hpref : AcceptsFrom M (q0_of j) (w.take L_len) := by
      rw [htake_eq, ← hq_eq]
      exact hq0_spec i
    have hfull : AcceptsFrom M (q0_of j) w := hq0_spec j
    obtain ⟨t, p, m, ht_ge, ht_lt, ht_le, hpre, qf, hFf, hsuf⟩ :=
      exists_empty_buf_cut hmd hL_pos hL_le hpref hfull
    exact ⟨⟨i, j, t, p, m, q0_of j, hij, ht_ge, ht_lt, ht_le, hfull.1, hpre, ⟨qf, hFf, hsuf⟩⟩⟩
  let cw (idx : Fin (2 ^ n)) : CutWitness M n (wordOf idx) := Classical.choice (h_nonempty idx)
  let modeNat : Mode → Nat | .n => 0 | .b => 1
  let B_off := K_off * n
  have hoff_lt_fn : ∀ idx, (cw idx).t - 2 * 4 ^ (cw idx).i.val * n < B_off := by
    intro idx
    have h1 := (cw idx).ht_ge
    have h2 := (cw idx).ht_lt
    have hi := (cw idx).i.isLt
    have h4 : 4 ^ (cw idx).i.val ≤ 4 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 2 * 4 ^ (cw idx).i.val * n ≤ 2 * 4 ^ N * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 h4)
    change (cw idx).t - 2 * 4 ^ (cw idx).i.val * n < 2 * 4 ^ N * n
    omega
  have hmode_lt : ∀ m : Mode, modeNat m < 2 := by
    intro m; cases m <;> decide
  let encode (idx : Fin (2 ^ n)) : Fin (C * n) :=
    let iv := (cw idx).i.val
    let jv := (cw idx).j.val
    let off := (cw idx).t - 2 * 4 ^ iv * n
    let pv := (cw idx).p.val
    let mv := modeNat (cw idx).m
    ⟨((((iv * K_j + jv) * B_off + off) * N + pv) * 2 + mv), by
      have hi_lt : iv < K_i := (cw idx).i.isLt
      have hj_lt : jv < K_j := (cw idx).j.isLt
      have hp_lt : pv < N := (cw idx).p.isLt
      have hm_lt : mv < 2 := hmode_lt (cw idx).m
      have hoff_lt : off < B_off := hoff_lt_fn idx
      have h1 : iv * K_j + jv < K_i * K_j := by
        have : (iv + 1) * K_j ≤ K_i * K_j := Nat.mul_le_mul_right K_j hi_lt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have h2 : (iv * K_j + jv) * B_off + off < K_i * K_j * B_off := by
        have : (iv * K_j + jv + 1) * B_off ≤ K_i * K_j * B_off := Nat.mul_le_mul_right B_off h1
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have h3 : ((iv * K_j + jv) * B_off + off) * N + pv < K_i * K_j * B_off * N := by
        have : ((iv * K_j + jv) * B_off + off + 1) * N ≤ K_i * K_j * B_off * N :=
          Nat.mul_le_mul_right N h2
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have h4 : (((iv * K_j + jv) * B_off + off) * N + pv) * 2 + mv < K_i * K_j * B_off * N * 2 := by
        have : (((iv * K_j + jv) * B_off + off) * N + pv + 1) * 2 ≤ K_i * K_j * B_off * N * 2 :=
          Nat.mul_le_mul_right 2 h3
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hCeq : K_i * K_j * B_off * N * 2 = C * n := by
        dsimp only [C, B_off]
        calc K_i * K_j * (K_off * n) * N * 2
            = (K_i * K_j * K_off * n) * N * 2 := by rw [Nat.mul_assoc (K_i * K_j) K_off n]
          _ = (K_i * K_j * K_off * N) * n * 2 := by rw [Nat.mul_right_comm (K_i * K_j * K_off) n N]
          _ = (K_i * K_j * K_off * N * 2) * n := by rw [Nat.mul_right_comm (K_i * K_j * K_off * N) n 2]
      omega⟩
  obtain ⟨idx₁, idx₂, hne_idx, henc_eq⟩ := fin_pigeonhole (C * n) (2 ^ n) encode hpow_gt
  have hval_eq := congrArg Fin.val henc_eq
  dsimp only [encode] at hval_eq
  obtain ⟨hdiv2, hmod2⟩ := div_mod_unique (hmode_lt (cw idx₁).m) (hmode_lt (cw idx₂).m) hval_eq
  have hm_eq : (cw idx₁).m = (cw idx₂).m := by
    cases h1 : (cw idx₁).m <;> cases h2 : (cw idx₂).m <;> simp [h1, h2, modeNat] at hmod2 ⊢
  obtain ⟨hdivN, hp_val_eq⟩ := div_mod_unique (cw idx₁).p.isLt (cw idx₂).p.isLt hdiv2
  have hp_eq : (cw idx₁).p = (cw idx₂).p := Fin.ext hp_val_eq
  obtain ⟨hdivB, hoff_eq⟩ := div_mod_unique (hoff_lt_fn idx₁) (hoff_lt_fn idx₂) hdivN
  obtain ⟨hi_val_eq, hj_val_eq⟩ := div_mod_unique (cw idx₁).j.isLt (cw idx₂).j.isLt hdivB
  have ht_eq : (cw idx₁).t = (cw idx₂).t := by
    have h1 := (cw idx₁).ht_ge
    have h2 := (cw idx₂).ht_ge
    rw [hi_val_eq] at h1 hoff_eq
    omega
  -- Cut-and-paste at position t
  let i := (cw idx₁).i.val
  let j := (cw idx₁).j.val
  let t := (cw idx₁).t
  let p := (cw idx₁).p
  let m := (cw idx₁).m
  let u₁ := wordOf idx₁
  let u₂ := wordOf idx₂
  let W₁ := repeatList (2 * 4 ^ j) u₁
  let W₂ := repeatList (2 * 4 ^ j) u₂
  let P₁ := W₁.take t
  let S₂ := W₂.drop t
  let W := P₁ ++ S₂
  have hAccW : Accepts M W := by
    have hpre := (cw idx₁).hpre
    obtain ⟨qf, hFf, hsuf⟩ := (cw idx₂).hsuf
    have hsuf' : Steps M ⟨S₂, p, [], m⟩ ⟨[], qf, [], .n⟩ := by
      simpa only [S₂, W₂, j, t, p, m, u₂, hj_val_eq, ht_eq, hp_eq, hm_eq] using hsuf
    have hpre' : Steps M ⟨P₁ ++ S₂, (cw idx₁).q₀, [], .n⟩ ⟨S₂, p, [], m⟩ := by
      have := steps_append_suffix hpre S₂
      simpa [P₁, W₁, j, t, p, m, u₁] using this
    exact ⟨(cw idx₁).q₀, (cw idx₁).hI, qf, hFf, Steps.trans hpre' hsuf'⟩
  obtain ⟨v, hv⟩ := h_only_squares W ((hlang W).mp hAccW)
  have hij : i < j := (cw idx₁).hij
  have ht_ge : 2 * 4 ^ i * n ≤ t := (cw idx₁).ht_ge
  have ht_lt : t < 2 * (2 * 4 ^ i * n) := (cw idx₁).ht_lt
  have hW1_len : W₁.length = 2 * 4 ^ j * n := by rw [repeatList_length, hword_len]
  have hW2_len : W₂.length = 2 * 4 ^ j * n := by rw [repeatList_length, hword_len]
  have hhalf_ge : 2 * (2 * 4 ^ i * n) ≤ 4 ^ j * n := by
    have h4step : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by omega) hij
    rw [Nat.pow_succ] at h4step
    have hmul : (4 * 4 ^ i) * n ≤ 4 ^ j * n := Nat.mul_le_mul_right n (by omega)
    have hassoc : 2 * (2 * 4 ^ i * n) = (4 * 4 ^ i) * n := by
      calc 2 * (2 * 4 ^ i * n) = 2 * (2 * 4 ^ i) * n := (Nat.mul_assoc 2 (2 * 4 ^ i) n).symm
        _ = (2 * 2 * 4 ^ i) * n := by rw [← Nat.mul_assoc 2 2 (4 ^ i)]
    omega
  have ht_lt_half : t < 4 ^ j * n := by omega
  have h2half : 2 * 4 ^ j * n = 2 * (4 ^ j * n) := Nat.mul_assoc 2 (4 ^ j) n
  have ht_le_W1 : t ≤ W₁.length := by omega
  have ht_le_W2 : t ≤ W₂.length := by omega
  have hP1_len : P₁.length = t := by simp [P₁, List.length_take, Nat.min_eq_left ht_le_W1]
  have hS2_len : S₂.length = 2 * 4 ^ j * n - t := by simp [S₂, List.length_drop, hW2_len]
  have hW_len : W.length = 2 * 4 ^ j * n := by
    simp [W, List.length_append, hP1_len, hS2_len]
    omega
  have hv_len : v.length = 4 ^ j * n := by
    have := congrArg List.length hv
    simp [List.length_append] at this
    omega
  have hn_le_t : n ≤ t := by
    have : 1 ≤ 4 ^ i := Nat.pow_pos (by omega)
    have : 1 * n ≤ (2 * 4 ^ i) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hv_take_1 : v.take n = u₁ := by
    have h1 : W.take n = (v ++ v).take n := congrArg (List.take n) hv
    have hn_le_v : n ≤ v.length := by omega
    rw [List.take_append_of_le_length hn_le_v] at h1
    rw [← h1]
    have h2 : W.take n = P₁.take n := by
      dsimp only [W]
      rw [List.take_append_of_le_length (by omega : n ≤ P₁.length)]
    rw [h2]
    dsimp only [P₁]
    rw [List.take_take, Nat.min_eq_left hn_le_t]
    have hpos : 1 ≤ 2 * 4 ^ j := by have := Nat.pow_pos (a := 4) (n := j) (by omega); omega
    have htake := repeatList_take_one hpos u₁
    rw [hword_len] at htake
    exact htake
  have hv_take_2 : v.take n = u₂ := by
    have h1 : W.drop (4 ^ j * n) = (v ++ v).drop (4 ^ j * n) := congrArg (List.drop (4 ^ j * n)) hv
    rw [← hv_len, List.drop_left] at h1
    rw [← h1, hv_len]
    have h2 : W.drop (4 ^ j * n) = S₂.drop (4 ^ j * n - t) := by
      dsimp only [W]
      rw [List.drop_append]
      simp [hP1_len, show t ≤ 4 ^ j * n by omega]
    rw [h2]
    dsimp only [S₂]
    rw [List.drop_drop, show t + (4 ^ j * n - t) = 4 ^ j * n by omega]
    have hdrop := repeatList_drop_prefix (a := 4 ^ j) (b := 2 * 4 ^ j) (by omega) u₂
    rw [hword_len] at hdrop
    rw [hdrop]
    have hsub : 2 * 4 ^ j - 4 ^ j = 4 ^ j := by omega
    rw [hsub]
    have hpos : 1 ≤ 4 ^ j := Nat.pow_pos (by omega)
    have htake := repeatList_take_one hpos u₂
    rw [hword_len] at htake
    exact htake
  have hu_eq : u₁ = u₂ := hv_take_1.symm.trans hv_take_2
  have hidx_val_eq : idx₁.val = idx₂.val :=
    bitsOfNat_inj n idx₁.isLt idx₂.isLt hu_eq
  exact hne_idx (Fin.ext hidx_val_eq)

/-! ### 8. Exact Formalization of Wang & Hunter (2023) Figure 19 and Main Corollaries -/

/-- The language of Figure 19 (Wang & Hunter 2023, §6.2; Wang 2024, Fig. 3.19):
    `L_{19} = {uu | u ∈ {a,b}*, |u| ≥ 2}`. -/
def L_fig19 (w : List Bool) : Prop :=
  ∃ u : List Bool, 2 ≤ u.length ∧ w = u ++ u

/-- The full total-reduplication language `L_{ww} = {ww | w ∈ {a,b}*}`. -/
def L_ww (w : List Bool) : Prop :=
  ∃ u : List Bool, w = u ++ u

/-- Exact 3-state FSBM from Wang & Hunter (2023) Figure 19:
    `q₁ = 0 ∈ I ∩ G`, `q₂ = 1`, `q₃ = 2 ∈ F ∩ H`,
    transitions `0 → 1`, `1 → 1`, `1 → 2` on both `false` (`a`) and `true` (`b`). -/
def M_fig19 : FSBM Bool 3 where
  I q := q.val = 0
  F q := q.val = 2
  G q := q.val = 0
  H q := q.val = 2
  gh_disj q h := by omega
  delta q₁ x q₂ :=
    (∃ c : Bool, x = some c) ∧
    ((q₁.val = 0 ∧ q₂.val = 1) ∨ (q₁.val = 1 ∧ q₂.val = 1) ∨ (q₁.val = 1 ∧ q₂.val = 2))

private theorem M_fig19_loop_b (s rest v : List Bool) :
    Steps M_fig19 ⟨s ++ rest, ⟨1, by decide⟩, v, .b⟩ ⟨rest, ⟨1, by decide⟩, v ++ s, .b⟩ := by
  induction s generalizing v with
  | nil => simp; exact Steps.refl _
  | cons c cs ih =>
    have hs : Step M_fig19 ⟨c :: (cs ++ rest), ⟨1, by decide⟩, v, .b⟩
        ⟨cs ++ rest, ⟨1, by decide⟩, v ++ [c], .b⟩ := by
      have h := Step.step_b (M := M_fig19) (q₁ := ⟨1, by decide⟩) (q₂ := ⟨1, by decide⟩)
        (x := some c) (u := cs ++ rest) (v := v)
        ⟨⟨c, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ (by intro h; simp [M_fig19] at h) (by intro h; simp [M_fig19] at h)
      simpa [optToList] using h
    have hrest := ih (v ++ [c])
    rw [List.append_assoc] at hrest
    exact Steps.head hs (by simpa using hrest)

/-- Soundness & completeness of `M_fig19`: `L(M_fig19) = L_fig19`. -/
theorem M_fig19_lang (w : List Bool) : Accepts M_fig19 w ↔ L_fig19 w := by
  constructor
  · rintro ⟨q₀, hI, qf, hF, hrun⟩
    have hq0 : q₀ = ⟨0, by decide⟩ := Fin.ext hI
    have hqf : qf = ⟨2, by decide⟩ := Fin.ext hF
    subst hq0 hqf
    have hstuck_2n : ∀ {u : List Bool} {c : Config Bool 3},
        Steps M_fig19 ⟨u, ⟨2, by decide⟩, [], .n⟩ c → c = ⟨u, ⟨2, by decide⟩, [], .n⟩ := by
      intro u c h
      generalize hc0 : (⟨u, ⟨2, by decide⟩, [], .n⟩ : Config Bool 3) = c0 at h
      cases h with
      | refl _ => rfl
      | head hs _ =>
        subst hc0
        cases hs with
        | step_n hd _ _ =>
          obtain ⟨_, htr⟩ := hd
          dsimp only at htr
          omega
        | step_nb hG => dsimp only [M_fig19] at hG; omega
    have hfrom_1b : ∀ {u v : List Bool},
        Steps M_fig19 ⟨u, ⟨1, by decide⟩, v, .b⟩ ⟨[], ⟨2, by decide⟩, [], .n⟩ →
        ∃ suf, 1 ≤ suf.length ∧ u = suf ++ (v ++ suf) := by
      intro u v h
      generalize hc1 : (⟨u, ⟨1, by decide⟩, v, .b⟩ : Config Bool 3) = c1 at h
      generalize hc2 : (⟨[], ⟨2, by decide⟩, [], .n⟩ : Config Bool 3) = c2 at h
      induction h generalizing u v with
      | refl _ => rw [← hc1] at hc2; cases hc2
      | @head c_a c_b c_c hs hrest ih =>
        subst hc1 hc2
        cases hs with
        | @step_b q₁ q₂ x u' v' hd hH hG =>
          obtain ⟨⟨c, rfl⟩, htr⟩ := hd
          dsimp only [optToList] at htr hrest ⊢
          rcases htr with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
          · omega
          · have hq2 : q₂ = ⟨1, by decide⟩ := Fin.ext h1
            subst hq2
            obtain ⟨suf, hsuf_len, hu'⟩ := ih rfl rfl
            refine ⟨c :: suf, by simp, ?_⟩
            rw [hu']
            simp [optToList, List.append_assoc]
          · have hq2 : q₂ = ⟨2, by decide⟩ := Fin.ext h2
            subst hq2
            generalize hmid : (⟨u', ⟨2, by decide⟩, v ++ [c], .b⟩ : Config Bool 3) = cmid at hrest
            cases hrest with
            | refl _ =>
              injection hmid with _ _ _ hm
              exact Mode.noConfusion hm
            | head hs2 hrest2 =>
              cases hs2 with
              | step_n _ _ _ =>
                injection hmid with _ _ _ hm
                exact Mode.noConfusion hm
              | step_b _ hH2 _ =>
                injection hmid with _ hst _ _
                rw [← hst] at hH2
                exact absurd rfl hH2
              | step_nb _ =>
                injection hmid with _ _ _ hm
                exact Mode.noConfusion hm
              | @step_bn q2' v2 w2 hH2 =>
                injection hmid with hin hst hbuf _
                subst hst
                have hst2 := hstuck_2n hrest2
                injection hst2 with hw2 _ _ _
                have hw2' : w2 = [] := hw2.symm
                subst hw2'
                rw [← hbuf] at hin
                refine ⟨[c], by simp, ?_⟩
                rw [hin]
                simp
        | step_bn hH => dsimp only [M_fig19] at hH; omega
    cases hrun with
    | head hs1 hrest1 =>
      cases hs1 with
      | step_n _ hG _ => exact absurd rfl hG
      | step_nb _ =>
        cases hrest1 with
        | head hs2 hrest2 =>
          cases hs2 with
          | @step_b q₁ q₂ x u' v' hd hH hG =>
            obtain ⟨⟨c, rfl⟩, htr⟩ := hd
            dsimp only [optToList] at htr hrest2 ⊢
            rcases htr with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
            · have hq2 : q₂ = ⟨1, by decide⟩ := Fin.ext h1
              subst hq2
              obtain ⟨suf, hsuf_len, hu'⟩ := hfrom_1b hrest2
              refine ⟨c :: suf, by simp; omega, ?_⟩
              rw [hu']
              simp
            · omega
            · omega
          | step_bn hH => dsimp only [M_fig19] at hH; omega
  · rintro ⟨u, hu_len, rfl⟩
    cases u with
    | nil => simp at hu_len
    | cons c₁ rest =>
      have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hu_len
      have hsplit : ∀ (l : List Bool), l ≠ [] → ∃ mid last, l = mid ++ [last] := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          intro _
          cases xs with
          | nil => exact ⟨[], x, rfl⟩
          | cons y ys =>
            obtain ⟨m', l', hm'⟩ := ih (by simp)
            exact ⟨x :: m', l', by simp [hm']⟩
      obtain ⟨mid, last, rfl⟩ := hsplit rest hrest_ne
      refine ⟨⟨0, by decide⟩, rfl, ⟨2, by decide⟩, rfl, ?_⟩
      let u := c₁ :: (mid ++ [last])
      have s1 : Step M_fig19 ⟨u ++ u, ⟨0, by decide⟩, [], .n⟩ ⟨u ++ u, ⟨0, by decide⟩, [], .b⟩ :=
        Step.step_nb rfl
      have s2 : Step M_fig19 ⟨u ++ u, ⟨0, by decide⟩, [], .b⟩
          ⟨mid ++ ([last] ++ u), ⟨1, by decide⟩, [c₁], .b⟩ := by
        have h := Step.step_b (M := M_fig19) (q₁ := ⟨0, by decide⟩) (q₂ := ⟨1, by decide⟩)
          (x := some c₁) (u := mid ++ ([last] ++ u)) (v := [])
          ⟨⟨c₁, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ (by intro h; simp [M_fig19] at h) (by intro h; simp [M_fig19] at h)
        simpa [u, optToList, List.append_assoc] using h
      have s3 := M_fig19_loop_b mid ([last] ++ u) [c₁]
      have s4 : Step M_fig19 ⟨[last] ++ u, ⟨1, by decide⟩, [c₁] ++ mid, .b⟩
          ⟨u, ⟨2, by decide⟩, u, .b⟩ := by
        have h := Step.step_b (M := M_fig19) (q₁ := ⟨1, by decide⟩) (q₂ := ⟨2, by decide⟩)
          (x := some last) (u := u) (v := [c₁] ++ mid)
          ⟨⟨last, rfl⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ (by intro h; simp [M_fig19] at h) (by intro h; simp [M_fig19] at h)
        simpa [u, optToList, List.append_assoc] using h
      have s5 : Step M_fig19 ⟨u, ⟨2, by decide⟩, u, .b⟩ ⟨[], ⟨2, by decide⟩, [], .n⟩ := by
        have h := Step.step_bn (M := M_fig19) (q := ⟨2, by decide⟩) (v := u) (w := []) rfl
        simpa using h
      exact Steps.head s1 (Steps.head s2 (Steps.trans s3 (Steps.head s4 (Steps.single s5))))

/-- Wang & Hunter (2023) observation (35): `M_fig19` is NOT mode-deterministic. -/
theorem M_fig19_not_mode_det : ¬ ModeDeterministic M_fig19 := by
  intro hmd
  have h1 : Steps M_fig19 ⟨[false, false, false, false], ⟨0, by decide⟩, [], .n⟩
      ⟨[], ⟨2, by decide⟩, [], .n⟩ := by
    have hacc : Accepts M_fig19 ([false, false] ++ [false, false]) :=
      (M_fig19_lang _).mpr ⟨[false, false], by decide, rfl⟩
    obtain ⟨q₀, hI, qf, hF, hrun⟩ := hacc
    have hq0 : q₀ = ⟨0, by decide⟩ := Fin.ext hI
    have hqf : qf = ⟨2, by decide⟩ := Fin.ext hF
    subst hq0 hqf
    exact hrun
  have h2 : Steps M_fig19 ⟨[false, false, false, false], ⟨0, by decide⟩, [], .n⟩
      ⟨[], ⟨1, by decide⟩, [false, false, false, false], .b⟩ := by
    have s1 : Step M_fig19 ⟨[false, false, false, false], ⟨0, by decide⟩, [], .n⟩
        ⟨[false, false, false, false], ⟨0, by decide⟩, [], .b⟩ := Step.step_nb rfl
    have s2 : Step M_fig19 ⟨[false, false, false, false], ⟨0, by decide⟩, [], .b⟩
        ⟨[false, false, false] ++ [], ⟨1, by decide⟩, [false], .b⟩ := by
      have h := Step.step_b (M := M_fig19) (q₁ := ⟨0, by decide⟩) (q₂ := ⟨1, by decide⟩)
        (x := some false) (u := [false, false, false]) (v := [])
        ⟨⟨false, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ (by intro h; simp [M_fig19] at h) (by intro h; simp [M_fig19] at h)
      simpa [optToList] using h
    have s3 := M_fig19_loop_b [false, false, false] [] [false]
    exact Steps.head s1 (Steps.head s2 (by simpa using s3))
  have hbuf := mode_det_obstruction hmd h1 h2
  simp at hbuf

/-- **Main Theorem 1 (Wang & Hunter 2023 Conjecture, §6.2 / Fig. 19)**:
    No mode-deterministic FSBM recognizes the language of Figure 19 (`{uu | u ∈ {a,b}*, |u| ≥ 2}`). -/
theorem no_mode_det_fsbm_for_L_fig19 (N : Nat) (M : FSBM Bool N)
    (hmd : ModeDeterministic M) :
    ¬ (∀ w, Accepts M w ↔ L_fig19 w) := by
  intro hlang
  apply no_mode_det_fsbm_for_copy_between L_fig19 _ _ N M hmd hlang
  · intro u r hu
    refine ⟨repeatList (4 ^ r) u, ?_, repeatList_two_mul (4 ^ r) u⟩
    rw [repeatList_length]
    have h4 : 1 ≤ 4 ^ r := Nat.pow_pos (by omega)
    have : 1 * 2 ≤ 4 ^ r * u.length := Nat.mul_le_mul h4 hu
    omega
  · rintro w ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩

/-- **Main Theorem 2**:
    No mode-deterministic FSBM recognizes total reduplication `L_{ww} = {ww | w ∈ {a,b}*}`. -/
theorem no_mode_det_fsbm_for_L_ww (N : Nat) (M : FSBM Bool N)
    (hmd : ModeDeterministic M) :
    ¬ (∀ w, Accepts M w ↔ L_ww w) := by
  intro hlang
  apply no_mode_det_fsbm_for_copy_between L_ww _ _ N M hmd hlang
  · intro u r _
    exact ⟨repeatList (4 ^ r) u, repeatList_two_mul (4 ^ r) u⟩
  · intro w h
    exact h

/-- **Main Theorem 3 (Strict Expressive Separation)**:
    Mode-deterministic FSBMs are strictly less expressive than general FSBMs. -/
theorem mode_det_strictly_weaker_than_FSBM :
    ∃ (L : List Bool → Prop),
      (∃ (N : Nat) (M : FSBM Bool N), ∀ w, Accepts M w ↔ L w) ∧
      (∀ (N : Nat) (M : FSBM Bool N), ModeDeterministic M → ¬ (∀ w, Accepts M w ↔ L w)) :=
  ⟨L_fig19, ⟨3, M_fig19, M_fig19_lang⟩, no_mode_det_fsbm_for_L_fig19⟩

end ModeDetFSBM

#print axioms ModeDetFSBM.no_mode_det_fsbm_for_copy_between
#print axioms ModeDetFSBM.M_fig19_lang
#print axioms ModeDetFSBM.M_fig19_not_mode_det
#print axioms ModeDetFSBM.no_mode_det_fsbm_for_L_fig19
#print axioms ModeDetFSBM.no_mode_det_fsbm_for_L_ww
#print axioms ModeDetFSBM.mode_det_strictly_weaker_than_FSBM
#check ModeDetFSBM.no_mode_det_fsbm_for_copy_between
#check ModeDetFSBM.M_fig19_lang
#check ModeDetFSBM.M_fig19_not_mode_det
#check ModeDetFSBM.no_mode_det_fsbm_for_L_fig19
#check ModeDetFSBM.no_mode_det_fsbm_for_L_ww
#check ModeDetFSBM.mode_det_strictly_weaker_than_FSBM
