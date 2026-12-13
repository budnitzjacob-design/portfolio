import Mathlib

/- Scope and written reductions are detailed in the accompanying paper. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace M3SeventhExcludedMinor

/-! ### 1. Exact Definition of `ℳ₃` and `ℳ̃₃` for Graphic Regular Matroids -/

/-- A connected loopless multigraph on `Fin n` with `m` oriented edges and
Albanese step vectors `b : Fin m → (Fin c → ZMod 3)`. -/
structure GraphicMatroidData (n m c : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  b   : Fin m → (Fin c → ZMod 3)

/-- Vertex-edge cut incidence coefficient `c_G(v, e) ∈ {0, 1, -1} ⊆ ZMod 3`. -/
def cutCoeff {n m c : ℕ} (G : GraphicMatroidData n m c) (v : Fin n) (e : Fin m) : ZMod 3 :=
  (if G.src e = v then (1 : ZMod 3) else 0) - (if G.dst e = v then (1 : ZMod 3) else 0)

/-- A primal 1-chain `f : Fin m → (Fin c → ZMod 3) → ZMod 3` with color profile `lam`. -/
def IsPrimalChain {n m c : ℕ} (G : GraphicMatroidData n m c)
    (lam : Fin m → ZMod 3) (f : Fin m → (Fin c → ZMod 3) → ZMod 3) : Prop :=
  (∀ e : Fin m, ∑ x : Fin c → ZMod 3, f e x = lam e) ∧
  (∀ (v : Fin n) (x : Fin c → ZMod 3),
    ∑ e : Fin m, cutCoeff G v e * (f e (x - G.b e) - f e x) = 0)

/-- Membership in `ℳ₃`: existence of a primal 1-chain with constant color profile `1`. -/
def InM3 {n m c : ℕ} (G : GraphicMatroidData n m c) : Prop :=
  ∃ f, IsPrimalChain G (fun _ => 1) f

/-- Membership in `ℳ̃₃`: existence of a primal 1-chain with an everywhere-nonzero color profile. -/
def InM3Tilde {n m c : ℕ} (G : GraphicMatroidData n m c) : Prop :=
  ∃ (lam : Fin m → ZMod 3), (∀ e, lam e ≠ 0) ∧ ∃ f, IsPrimalChain G lam f

theorem inM3_imp_inM3Tilde {n m c : ℕ} {G : GraphicMatroidData n m c} (h : InM3 G) :
    InM3Tilde G := by
  have h1 : (1 : ZMod 3) ≠ 0 := by decide
  exact ⟨fun _ => 1, fun _ => h1, h⟩

/-! ### 2. Universal Dual Obstruction Theorem -/

private lemma sum_cutCoeff_mul {n m c : ℕ} (G : GraphicMatroidData n m c)
    (h : Fin n → (Fin c → ZMod 3) → ZMod 3) (e : Fin m) (x : Fin c → ZMod 3) :
    (∑ v : Fin n, h v x * cutCoeff G v e) = h (G.src e) x - h (G.dst e) x := by
  simp only [cutCoeff, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- If a vertex potential `h : Fin n → (Fin c → ZMod 3) → ZMod 3` has constant edge
differences `δ_{e, e₀}` across all `x ∈ (ZMod 3)^c`, then `G ∉ ℳ̃₃` (and hence `G ∉ ℳ₃`). -/
theorem not_inM3Tilde_of_dual_witness {n m c : ℕ} (G : GraphicMatroidData n m c)
    (e₀ : Fin m) (h : Fin n → (Fin c → ZMod 3) → ZMod 3)
    (hdiff : ∀ (e : Fin m) (x : Fin c → ZMod 3),
      (h (G.src e) (x + G.b e) - h (G.dst e) (x + G.b e)) -
      (h (G.src e) x - h (G.dst e) x) = if e = e₀ then 1 else 0) :
    ¬ InM3Tilde G := by
  rintro ⟨lam, hlam, f, hcol, hbdry⟩
  have hS0 : (∑ x : Fin c → ZMod 3, ∑ v : Fin n,
      h v x * ∑ e : Fin m, cutCoeff G v e * (f e (x - G.b e) - f e x)) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro v _
    rw [hbdry v x, mul_zero]
  have hS1 : (∑ x : Fin c → ZMod 3, ∑ v : Fin n,
      h v x * ∑ e : Fin m, cutCoeff G v e * (f e (x - G.b e) - f e x)) =
      ∑ e : Fin m, ∑ x : Fin c → ZMod 3,
        (h (G.src e) x - h (G.dst e) x) * (f e (x - G.b e) - f e x) := by
    calc ∑ x : Fin c → ZMod 3, ∑ v : Fin n,
            h v x * ∑ e : Fin m, cutCoeff G v e * (f e (x - G.b e) - f e x)
        = ∑ x : Fin c → ZMod 3, ∑ v : Fin n, ∑ e : Fin m,
            (h v x * cutCoeff G v e) * (f e (x - G.b e) - f e x) := by
          congr 1; ext x; congr 1; ext v; rw [Finset.mul_sum]
          congr 1; ext e; ring
      _ = ∑ x : Fin c → ZMod 3, ∑ e : Fin m, ∑ v : Fin n,
            (h v x * cutCoeff G v e) * (f e (x - G.b e) - f e x) := by
          congr 1; ext x; rw [Finset.sum_comm]
      _ = ∑ x : Fin c → ZMod 3, ∑ e : Fin m,
            (h (G.src e) x - h (G.dst e) x) * (f e (x - G.b e) - f e x) := by
          congr 1; ext x; congr 1; ext e
          rw [← Finset.sum_mul, sum_cutCoeff_mul]
      _ = ∑ e : Fin m, ∑ x : Fin c → ZMod 3,
            (h (G.src e) x - h (G.dst e) x) * (f e (x - G.b e) - f e x) := by
          rw [Finset.sum_comm]
  have hS2 : (∑ e : Fin m, ∑ x : Fin c → ZMod 3,
      (h (G.src e) x - h (G.dst e) x) * (f e (x - G.b e) - f e x)) = lam e₀ := by
    have hedge : ∀ e : Fin m,
        (∑ x : Fin c → ZMod 3, (h (G.src e) x - h (G.dst e) x) * (f e (x - G.b e) - f e x)) =
        (if e = e₀ then 1 else 0) * lam e := by
      intro e
      set g : (Fin c → ZMod 3) → ZMod 3 := fun x => h (G.src e) x - h (G.dst e) x
      have hshift : (∑ x : Fin c → ZMod 3, g x * f e (x - G.b e)) =
          ∑ y : Fin c → ZMod 3, g (y + G.b e) * f e y := by
        refine Fintype.sum_equiv (Equiv.subRight (G.b e)) _ _ ?_
        intro x; simp [Equiv.subRight_apply]
      calc ∑ x : Fin c → ZMod 3, g x * (f e (x - G.b e) - f e x)
          = (∑ x : Fin c → ZMod 3, g x * f e (x - G.b e)) -
            (∑ x : Fin c → ZMod 3, g x * f e x) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
        _ = (∑ y : Fin c → ZMod 3, g (y + G.b e) * f e y) -
            (∑ y : Fin c → ZMod 3, g y * f e y) := by rw [hshift]
        _ = ∑ y : Fin c → ZMod 3, (g (y + G.b e) - g y) * f e y := by
            rw [← Finset.sum_sub_distrib]; congr 1; ext y; ring
        _ = ∑ y : Fin c → ZMod 3, (if e = e₀ then 1 else 0) * f e y := by
            congr 1; ext y; rw [hdiff e y]
        _ = (if e = e₀ then 1 else 0) * ∑ y : Fin c → ZMod 3, f e y := by
            rw [← Finset.mul_sum]
        _ = (if e = e₀ then 1 else 0) * lam e := by rw [hcol e]
    simp_rw [hedge]
    simp [Finset.sum_ite_eq']
  exact hlam e₀ (by rw [← hS2, ← hS1, hS0])

/-! ### 3. Graph `K_{1,2,2,2}` and Symbolic 139-Term Dual Witness -/

def G_K1222 : GraphicMatroidData 7 18 12 where
  src e := match e.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨0, by omega⟩
    | 2 => ⟨0, by omega⟩
    | 3 => ⟨0, by omega⟩
    | 4 => ⟨0, by omega⟩
    | 5 => ⟨0, by omega⟩
    | 6 => ⟨1, by omega⟩
    | 7 => ⟨1, by omega⟩
    | 8 => ⟨1, by omega⟩
    | 9 => ⟨1, by omega⟩
    | 10 => ⟨2, by omega⟩
    | 11 => ⟨2, by omega⟩
    | 12 => ⟨2, by omega⟩
    | 13 => ⟨2, by omega⟩
    | 14 => ⟨3, by omega⟩
    | 15 => ⟨3, by omega⟩
    | 16 => ⟨4, by omega⟩
    | _ => ⟨4, by omega⟩
  dst e := match e.val with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨3, by omega⟩
    | 3 => ⟨4, by omega⟩
    | 4 => ⟨5, by omega⟩
    | 5 => ⟨6, by omega⟩
    | 6 => ⟨3, by omega⟩
    | 7 => ⟨4, by omega⟩
    | 8 => ⟨5, by omega⟩
    | 9 => ⟨6, by omega⟩
    | 10 => ⟨3, by omega⟩
    | 11 => ⟨4, by omega⟩
    | 12 => ⟨5, by omega⟩
    | 13 => ⟨6, by omega⟩
    | 14 => ⟨5, by omega⟩
    | 15 => ⟨6, by omega⟩
    | 16 => ⟨5, by omega⟩
    | _ => ⟨6, by omega⟩
  b e j := match e.val, j.val with
    | 0, 0 => (1 : ZMod 3)
    | 0, 1 => (1 : ZMod 3)
    | 0, 2 => (1 : ZMod 3)
    | 0, 3 => (1 : ZMod 3)
    | 1, 4 => (1 : ZMod 3)
    | 1, 5 => (1 : ZMod 3)
    | 1, 6 => (1 : ZMod 3)
    | 1, 7 => (1 : ZMod 3)
    | 2, 0 => (2 : ZMod 3)
    | 2, 4 => (2 : ZMod 3)
    | 2, 8 => (1 : ZMod 3)
    | 2, 9 => (1 : ZMod 3)
    | 3, 1 => (2 : ZMod 3)
    | 3, 5 => (2 : ZMod 3)
    | 3, 10 => (1 : ZMod 3)
    | 3, 11 => (1 : ZMod 3)
    | 4, 2 => (2 : ZMod 3)
    | 4, 6 => (2 : ZMod 3)
    | 4, 8 => (2 : ZMod 3)
    | 4, 10 => (2 : ZMod 3)
    | 5, 3 => (2 : ZMod 3)
    | 5, 7 => (2 : ZMod 3)
    | 5, 9 => (2 : ZMod 3)
    | 5, 11 => (2 : ZMod 3)
    | 6, 0 => (1 : ZMod 3)
    | 7, 1 => (1 : ZMod 3)
    | 8, 2 => (1 : ZMod 3)
    | 9, 3 => (1 : ZMod 3)
    | 10, 4 => (1 : ZMod 3)
    | 11, 5 => (1 : ZMod 3)
    | 12, 6 => (1 : ZMod 3)
    | 13, 7 => (1 : ZMod 3)
    | 14, 8 => (1 : ZMod 3)
    | 15, 9 => (1 : ZMod 3)
    | 16, 10 => (1 : ZMod 3)
    | 17, 11 => (1 : ZMod 3)
    | _, _ => 0

/-- Explicit degree-3 polynomial dual witness `h_v : (Fin 12 → ZMod 3) → ZMod 3` (139 terms). -/
def dualH (v : Fin 7) (x : Fin 12 → ZMod 3) : ZMod 3 :=
  match v.val with
  | 0 => (2 : ZMod 3) * x 3 + (2 : ZMod 3) * x 0 * x 0 * x 1 + (2 : ZMod 3) * x 0 * x 0 * x 2 + (2 : ZMod 3) * x 0 * x 0 * x 3 + x 0 * x 0 * x 5 + x 0 * x 0 * x 6 + x 0 * x 0 * x 7 + (2 : ZMod 3) * x 0 * x 1 * x 1 + (2 : ZMod 3) * x 1 * x 1 * x 2 + (2 : ZMod 3) * x 1 * x 1 * x 3 + x 1 * x 1 * x 6 + x 1 * x 1 * x 7 + (2 : ZMod 3) * x 0 * x 5 * x 5 + (2 : ZMod 3) * x 0 * x 1 * x 2 + (2 : ZMod 3) * x 0 * x 1 * x 3 + (2 : ZMod 3) * x 0 * x 1 * x 4 + (2 : ZMod 3) * x 0 * x 1 * x 5 + x 0 * x 1 * x 6 + x 0 * x 1 * x 7 + (2 : ZMod 3) * x 0 * x 2 * x 4 + (2 : ZMod 3) * x 0 * x 2 * x 5 + (2 : ZMod 3) * x 0 * x 3 * x 4 + (2 : ZMod 3) * x 0 * x 3 * x 5 + x 0 * x 4 * x 10 + x 0 * x 4 * x 11 + x 0 * x 5 * x 6 + x 0 * x 5 * x 7 + (2 : ZMod 3) * x 0 * x 6 * x 7 + x 0 * x 6 * x 11 + (2 : ZMod 3) * x 1 * x 2 * x 4 + (2 : ZMod 3) * x 1 * x 2 * x 5 + (2 : ZMod 3) * x 1 * x 3 * x 4 + (2 : ZMod 3) * x 1 * x 3 * x 5 + x 1 * x 4 * x 6 + x 1 * x 4 * x 7 + x 1 * x 5 * x 8 + x 1 * x 5 * x 9 + (2 : ZMod 3) * x 1 * x 6 * x 7 + x 1 * x 6 * x 9 + (2 : ZMod 3) * x 2 * x 3 * x 4 + (2 : ZMod 3) * x 2 * x 3 * x 5 + x 2 * x 4 * x 11 + x 2 * x 5 * x 9
  | 1 => x 0 * x 0 * x 5 + x 0 * x 0 * x 6 + x 0 * x 0 * x 7 + x 1 * x 1 * x 6 + x 1 * x 1 * x 7 + (2 : ZMod 3) * x 0 * x 5 * x 5 + x 0 * x 1 * x 6 + x 0 * x 1 * x 7 + x 0 * x 4 * x 10 + x 0 * x 4 * x 11 + x 0 * x 5 * x 6 + x 0 * x 5 * x 7 + (2 : ZMod 3) * x 0 * x 6 * x 7 + x 0 * x 6 * x 11 + x 1 * x 4 * x 6 + x 1 * x 4 * x 7 + x 1 * x 5 * x 8 + x 1 * x 5 * x 9 + (2 : ZMod 3) * x 1 * x 6 * x 7 + x 1 * x 6 * x 9 + x 2 * x 4 * x 11 + x 2 * x 5 * x 9
  | 2 => (2 : ZMod 3) * x 1 * x 1 * x 4 + x 1 * x 4 * x 4 + x 2 * x 4 * x 4 + x 3 * x 4 * x 4 + x 2 * x 5 * x 5 + x 3 * x 5 * x 5 + x 0 * x 2 * x 5 + x 0 * x 3 * x 5 + x 0 * x 4 * x 10 + x 0 * x 4 * x 11 + x 0 * x 6 * x 11 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + x 1 * x 5 * x 8 + x 1 * x 5 * x 9 + x 1 * x 6 * x 9 + (2 : ZMod 3) * x 2 * x 3 * x 4 + (2 : ZMod 3) * x 2 * x 3 * x 5 + x 2 * x 4 * x 5 + x 2 * x 4 * x 11 + x 2 * x 5 * x 9 + x 3 * x 4 * x 5
  | 3 => x 0 * x 0 * x 5 + x 0 * x 0 * x 6 + x 0 * x 0 * x 7 + (2 : ZMod 3) * x 1 * x 1 * x 4 + x 1 * x 4 * x 4 + x 2 * x 4 * x 4 + x 3 * x 4 * x 4 + (2 : ZMod 3) * x 0 * x 5 * x 5 + x 0 * x 1 * x 6 + x 0 * x 1 * x 7 + x 0 * x 4 * x 10 + x 0 * x 4 * x 11 + x 0 * x 5 * x 6 + x 0 * x 5 * x 7 + (2 : ZMod 3) * x 0 * x 6 * x 7 + x 0 * x 6 * x 11 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + (2 : ZMod 3) * x 1 * x 7 * x 8 + (2 : ZMod 3) * x 2 * x 3 * x 4 + x 2 * x 4 * x 5 + x 2 * x 4 * x 11 + x 3 * x 4 * x 5 + (2 : ZMod 3) * x 3 * x 5 * x 8
  | 4 => x 1 * x 1 * x 6 + x 1 * x 1 * x 7 + x 2 * x 5 * x 5 + x 3 * x 5 * x 5 + x 0 * x 1 * x 6 + x 0 * x 1 * x 7 + x 0 * x 2 * x 5 + x 0 * x 3 * x 5 + (2 : ZMod 3) * x 0 * x 7 * x 10 + x 1 * x 4 * x 6 + x 1 * x 4 * x 7 + x 1 * x 5 * x 8 + x 1 * x 5 * x 9 + (2 : ZMod 3) * x 1 * x 6 * x 7 + x 1 * x 6 * x 9 + (2 : ZMod 3) * x 2 * x 3 * x 5 + x 2 * x 4 * x 5 + x 2 * x 5 * x 9 + x 3 * x 4 * x 5 + (2 : ZMod 3) * x 3 * x 4 * x 10
  | 5 => x 0 * x 6 * x 11 + (2 : ZMod 3) * x 0 * x 7 * x 10 + x 1 * x 6 * x 9 + (2 : ZMod 3) * x 1 * x 7 * x 8 + x 2 * x 4 * x 11 + x 2 * x 5 * x 9 + (2 : ZMod 3) * x 3 * x 4 * x 10 + (2 : ZMod 3) * x 3 * x 5 * x 8
  | _ => 0

/-- **Theorem 1 (`M(K_{1,2,2,2}) ∉ ℳ̃₃`, hence `∉ ℳ₃`).**
Verified symbolically over `ZMod 3` by polynomial ring identities on all 18 edges. -/
theorem k1222_not_in_M3Tilde : ¬ InM3Tilde G_K1222 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h6 : (6 : ZMod 3) = 0 := by decide
  have h12 : (12 : ZMod 3) = 0 := by decide
  have h18 : (18 : ZMod 3) = 0 := by decide
  have h24 : (24 : ZMod 3) = 0 := by decide
  refine not_inM3Tilde_of_dual_witness G_K1222 ⟨5, by omega⟩ dualH ?_
  intro e x
  fin_cases e
  all_goals (dsimp only [G_K1222, dualH, Pi.add_apply]; norm_num)
  all_goals ring_nf
  all_goals simp only [h3, h4, h6, h12, h18, h24, mul_zero, add_zero, sub_zero, neg_zero]

theorem k1222_not_in_M3 : ¬ InM3 G_K1222 :=
  fun h => k1222_not_in_M3Tilde (inM3_imp_inM3Tilde h)

/-! ### 4. Orbit Classification of All 36 Single-Element Minors of `K_{1,2,2,2}` -/

/-- `K_{1,2,2,2}` adjacency predicate on `Fin 7` (missing matching `{1,2}, {3,4}, {5,6}`). -/
def k1222Adj (u v : Fin 7) : Bool :=
  u != v &&
  !((u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 3 && v == 4) || (u == 4 && v == 3) ||
    (u == 5 && v == 6) || (u == 6 && v == 5))

/-- A vertex bijection `σ : Equiv.Perm (Fin 7)` is a graph automorphism of `K_{1,2,2,2}`. -/
def IsK1222Aut (σ : Equiv.Perm (Fin 7)) : Prop :=
  ∀ u v : Fin 7, k1222Adj (σ u) (σ v) = k1222Adj u v

/-- Explicit list of all 48 signed-pair permutations in `Aut(K_{1,2,2,2}) ≅ B₃`. -/
def k1222AutMaps : List (Fin 7 → Fin 7) := [
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (1 : Fin 7) | 2 => (2 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (2 : Fin 7) | 2 => (1 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (5 : Fin 7) | _ => (6 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (6 : Fin 7) | _ => (5 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (5 : Fin 7) | 4 => (6 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (3 : Fin 7) | 2 => (4 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (4 : Fin 7) | 2 => (3 : Fin 7) | 3 => (6 : Fin 7) | 4 => (5 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (3 : Fin 7) | _ => (4 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (1 : Fin 7) | 4 => (2 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (2 : Fin 7) | 4 => (1 : Fin 7) | 5 => (4 : Fin 7) | _ => (3 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (1 : Fin 7) | _ => (2 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (3 : Fin 7) | 4 => (4 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (5 : Fin 7) | 2 => (6 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7),
  fun (i : Fin 7) => match i.val with | 0 => (0 : Fin 7) | 1 => (6 : Fin 7) | 2 => (5 : Fin 7) | 3 => (4 : Fin 7) | 4 => (3 : Fin 7) | 5 => (2 : Fin 7) | _ => (1 : Fin 7)
]

lemma k1222AutMaps_bijective :
    ∀ f ∈ k1222AutMaps, Function.Bijective f ∧ ∀ u v : Fin 7, k1222Adj (f u) (f v) = k1222Adj u v := by
  have hall : k1222AutMaps.all (fun g =>
      (List.finRange 7).all (fun a => (List.finRange 7).all (fun b => !(g a == g b) || (a == b))) &&
      (List.finRange 7).all (fun u => (List.finRange 7).all (fun v => k1222Adj (g u) (g v) == k1222Adj u v))) = true := by
    decide
  intro f hf
  have h1 := List.all_eq_true.mp hall f hf
  simp only [Bool.and_eq_true] at h1
  refine ⟨Finite.injective_iff_bijective.mp ?_, ?_⟩
  · intro a b hab
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1.1 a (List.mem_finRange a)) b (List.mem_finRange b)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h2
    exact h2.resolve_left (not_not.mpr hab)
  · intro u v
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1.2 u (List.mem_finRange u)) v (List.mem_finRange v)
    exact beq_iff_eq.mp h2

/-- Every edge `{u, v}` of `K_{1,2,2,2}` is mapped by a graph automorphism of `K_{1,2,2,2}`
onto either the apex edge `{0, 1}` or the octahedron edge `{1, 3}`.
Consequently, the 36 single-element minors of `M(K_{1,2,2,2})` fall into at most 4 isomorphism classes. -/
theorem k1222_edges_two_orbits :
    ∀ u v : Fin 7, k1222Adj u v = true →
      ∃ σ : Equiv.Perm (Fin 7), IsK1222Aut σ ∧
        (({σ u, σ v} : Finset (Fin 7)) = {0, 1} ∨ ({σ u, σ v} : Finset (Fin 7)) = {1, 3}) := by
  have hcov : (List.finRange 7).all (fun u => (List.finRange 7).all (fun v =>
      !k1222Adj u v || k1222AutMaps.any (fun f =>
        (f u == 0 && f v == 1) || (f u == 1 && f v == 0) ||
        (f u == 1 && f v == 3) || (f u == 3 && f v == 1)))) = true := by
    decide
  intro u v huv
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov u (List.mem_finRange u)) v (List.mem_finRange v)
  simp only [huv, Bool.not_true, Bool.false_or, List.any_eq_true] at h1
  obtain ⟨f, hfmem, hfedge⟩ := h1
  obtain ⟨hbij, haut⟩ := k1222AutMaps_bijective f hfmem
  refine ⟨Equiv.ofBijective f hbij, haut, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfedge
  rcases hfedge with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · left; simp [h1, h2]
  · left; simp [h1, h2, Finset.pair_comm]
  · right; simp [h1, h2]
  · right; simp [h1, h2, Finset.pair_comm]

/-! ### 5. Verified Ternary Trie Engine for Kernel Primal 1-Chain Certification -/

/-- Three-valued trit representing `ZMod 3` with pure constructor reduction. -/
inductive Trit : Type
  | z0 | z1 | z2
  deriving DecidableEq

def Trit.toZMod : Trit → ZMod 3
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2

def Trit.ofZMod (a : ZMod 3) : Trit :=
  match a.val with
  | 0 => .z0
  | 1 => .z1
  | _ => .z2

def Trit.add : Trit → Trit → Trit
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def Trit.neg : Trit → Trit
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

lemma Trit.toZMod_ofZMod (a : ZMod 3) : (Trit.ofZMod a).toZMod = a := by
  fin_cases a <;> rfl

lemma Trit.ofZMod_toZMod (t : Trit) : Trit.ofZMod t.toZMod = t := by
  cases t <;> rfl

lemma Trit.toZMod_add (a b : Trit) : (a.add b).toZMod = a.toZMod + b.toZMod := by
  cases a <;> cases b <;> decide

lemma Trit.toZMod_neg (a : Trit) : a.neg.toZMod = -a.toZMod := by
  cases a <;> decide

/-- Coordinate-wise addition of two trit lists of equal length. -/
def tritListAdd : List Trit → List Trit → List Trit
  | [], [] => []
  | a :: as, b :: bs => a.add b :: tritListAdd as bs
  | _, _ => []

lemma tritListAdd_length : ∀ (p q : List Trit), p.length = q.length →
    (tritListAdd p q).length = p.length
  | [], [], _ => rfl
  | _ :: ps, _ :: qs, h => by
    simp only [tritListAdd, List.length_cons] at h ⊢
    exact congrArg Nat.succ (tritListAdd_length ps qs (Nat.succ.inj h))

/-- Encode `x : Fin c → ZMod 3` as a length-`c` list of trits. -/
def vecToTrits {c : ℕ} (x : Fin c → ZMod 3) : List Trit :=
  List.ofFn (fun i => Trit.ofZMod (x i))

lemma vecToTrits_length {c : ℕ} (x : Fin c → ZMod 3) : (vecToTrits x).length = c :=
  List.length_ofFn

lemma vecToTrits_injective {c : ℕ} : Function.Injective (@vecToTrits c) := by
  intro x y h
  ext i
  have hi : (vecToTrits x)[i.val]'(by rw [vecToTrits_length]; exact i.isLt) =
      (vecToTrits y)[i.val]'(by rw [vecToTrits_length]; exact i.isLt) := by
    simp [h]
  simp only [vecToTrits, List.getElem_ofFn, Fin.eta] at hi
  have := congrArg Trit.toZMod hi
  simpa only [Trit.toZMod_ofZMod] using this

lemma vecToTrits_surjective {c : ℕ} (p : List Trit) (hp : p.length = c) :
    ∃ x : Fin c → ZMod 3, vecToTrits x = p := by
  refine ⟨fun i => (p[i.val]'(by omega)).toZMod, ?_⟩
  apply List.ext_getElem (by simp [vecToTrits_length, hp])
  intro i h1 h2
  simp [vecToTrits, Trit.ofZMod_toZMod]

lemma vecToTrits_add {c : ℕ} (x y : Fin c → ZMod 3) :
    vecToTrits (x + y) = tritListAdd (vecToTrits x) (vecToTrits y) := by
  have hlen : (tritListAdd (vecToTrits x) (vecToTrits y)).length = c := by
    rw [tritListAdd_length _ _ (by simp [vecToTrits_length]), vecToTrits_length]
  apply List.ext_getElem (by simp [vecToTrits_length, hlen])
  intro i h1 h2
  have haux : ∀ (as bs : List Trit) (hab : as.length = bs.length) (j : ℕ)
      (hj : j < (tritListAdd as bs).length),
      (tritListAdd as bs)[j]'hj =
      (as[j]'(by rw [tritListAdd_length as bs hab] at hj; exact hj)).add
      (bs[j]'(by rw [tritListAdd_length as bs hab, hab] at hj; exact hj)) := by
    intro as
    induction as with
    | nil =>
      intro bs hab j hj
      cases bs with
      | nil => simp [tritListAdd] at hj
      | cons _ _ => simp at hab
    | cons a as ih =>
      intro bs hab j hj
      cases bs with
      | nil => simp at hab
      | cons b bs =>
        cases j with
        | zero => rfl
        | succ j =>
          exact ih bs (Nat.succ.inj hab) j (by simpa [tritListAdd] using hj)
  rw [haux _ _ (by simp [vecToTrits_length]) i h2]
  simp only [vecToTrits, List.getElem_ofFn, Pi.add_apply]
  have hi : i < c := by simpa [vecToTrits_length] using h1
  have := Trit.toZMod_add (Trit.ofZMod (x ⟨i, hi⟩)) (Trit.ofZMod (y ⟨i, hi⟩))
  rw [Trit.toZMod_ofZMod, Trit.toZMod_ofZMod] at this
  rw [← this, Trit.ofZMod_toZMod]

/-- Pruned ternary trie mapping length-`c` trit paths to `ZMod 3`. -/
inductive Trie : Type
  | empty : Trie
  | leaf (v : Trit) : Trie
  | node (t0 t1 t2 : Trie) : Trie
  deriving DecidableEq

def Trie.mkNode (t0 t1 t2 : Trie) : Trie :=
  match t0, t1, t2 with
  | .empty, .empty, .empty => .empty
  | _, _, _ => .node t0 t1 t2

def Trie.add : Trie → List Trit → Trit → Trie
  | .empty, [], d => match d with | .z0 => .empty | _ => .leaf d
  | .leaf v, [], d => match v.add d with | .z0 => .empty | v' => .leaf v'
  | .empty, h :: ps, d =>
    match h with
    | .z0 => Trie.mkNode (Trie.add .empty ps d) .empty .empty
    | .z1 => Trie.mkNode .empty (Trie.add .empty ps d) .empty
    | .z2 => Trie.mkNode .empty .empty (Trie.add .empty ps d)
  | .node t0 t1 t2, h :: ps, d =>
    match h with
    | .z0 => Trie.mkNode (Trie.add t0 ps d) t1 t2
    | .z1 => Trie.mkNode t0 (Trie.add t1 ps d) t2
    | .z2 => Trie.mkNode t0 t1 (Trie.add t2 ps d)
  | t, _, _ => t

def Trie.eval : Trie → List Trit → ZMod 3
  | .empty, _ => 0
  | .leaf v, [] => v.toZMod
  | .node t0 t1 t2, h :: qs =>
    match h with
    | .z0 => Trie.eval t0 qs
    | .z1 => Trie.eval t1 qs
    | .z2 => Trie.eval t2 qs
  | _, _ => 0

/-- Depth invariant for well-formed tries of depth `k`. -/
def Trie.WF : ℕ → Trie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | k + 1, .node t0 t1 t2 => Trie.WF k t0 ∧ Trie.WF k t1 ∧ Trie.WF k t2
  | _, _ => False

lemma Trie.wf_empty (k : ℕ) : Trie.WF k .empty := by
  cases k <;> trivial

lemma Trie.wf_mkNode {k : ℕ} {t0 t1 t2 : Trie}
    (h0 : Trie.WF k t0) (h1 : Trie.WF k t1) (h2 : Trie.WF k t2) :
    Trie.WF (k + 1) (Trie.mkNode t0 t1 t2) := by
  cases t0 <;> cases t1 <;> cases t2 <;>
    first | exact Trie.wf_empty (k + 1) | exact ⟨h0, h1, h2⟩

lemma Trie.eval_mkNode (t0 t1 t2 : Trie) (h : Trit) (qs : List Trit) :
    Trie.eval (Trie.mkNode t0 t1 t2) (h :: qs) =
    match h with
    | .z0 => Trie.eval t0 qs
    | .z1 => Trie.eval t1 qs
    | .z2 => Trie.eval t2 qs := by
  cases t0 <;> cases t1 <;> cases t2 <;> cases h <;> rfl

lemma Trie.wf_add : ∀ {k : ℕ} {t : Trie} {p : List Trit} (d : Trit),
    Trie.WF k t → p.length = k → Trie.WF k (Trie.add t p d)
  | 0, .empty, [], d, _, _ => by cases d <;> simp [Trie.add, Trie.WF]
  | 0, .leaf v, [], d, _, _ => by cases v <;> cases d <;> simp [Trie.add, Trit.add, Trie.WF]
  | k + 1, .empty, h :: ps, d, _, hp => by
    have hps : ps.length = k := Nat.succ.inj hp
    cases h
    · exact Trie.wf_mkNode (Trie.wf_add d (Trie.wf_empty k) hps) (Trie.wf_empty k) (Trie.wf_empty k)
    · exact Trie.wf_mkNode (Trie.wf_empty k) (Trie.wf_add d (Trie.wf_empty k) hps) (Trie.wf_empty k)
    · exact Trie.wf_mkNode (Trie.wf_empty k) (Trie.wf_empty k) (Trie.wf_add d (Trie.wf_empty k) hps)
  | k + 1, .node t0 t1 t2, h :: ps, d, ⟨h0, h1, h2⟩, hp => by
    have hps : ps.length = k := Nat.succ.inj hp
    cases h
    · exact Trie.wf_mkNode (Trie.wf_add d h0 hps) h1 h2
    · exact Trie.wf_mkNode h0 (Trie.wf_add d h1 hps) h2
    · exact Trie.wf_mkNode h0 h1 (Trie.wf_add d h2 hps)
  | 0, .node _ _ _, _, _, hwf, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, hwf, _ => False.elim hwf
  | 0, _, _ :: _, _, _, hp => by simp at hp
  | _ + 1, _, [], _, _, hp => by simp at hp

lemma Trie.eval_add : ∀ {k : ℕ} {t : Trie} {p q : List Trit} (d : Trit),
    Trie.WF k t → p.length = k → q.length = k →
    Trie.eval (Trie.add t p d) q = Trie.eval t q + (if p = q then d.toZMod else 0)
  | 0, .empty, [], [], d, _, _, _ => by cases d <;> decide
  | 0, .leaf v, [], [], d, _, _, _ => by cases v <;> cases d <;> decide
  | k + 1, .empty, h :: ps, g :: qs, d, _, hp, hq => by
    have hps : ps.length = k := Nat.succ.inj hp
    have hqs : qs.length = k := Nat.succ.inj hq
    have ih := Trie.eval_add d (Trie.wf_empty k) hps hqs
    cases h <;> cases g <;> simp [Trie.add, Trie.eval_mkNode, Trie.eval, ih]
  | k + 1, .node t0 t1 t2, h :: ps, g :: qs, d, ⟨h0, h1, h2⟩, hp, hq => by
    have hps : ps.length = k := Nat.succ.inj hp
    have hqs : qs.length = k := Nat.succ.inj hq
    cases h
    · have ih := Trie.eval_add d h0 hps hqs
      cases g <;> simp [Trie.add, Trie.eval_mkNode, Trie.eval, ih]
    · have ih := Trie.eval_add d h1 hps hqs
      cases g <;> simp [Trie.add, Trie.eval_mkNode, Trie.eval, ih]
    · have ih := Trie.eval_add d h2 hps hqs
      cases g <;> simp [Trie.add, Trie.eval_mkNode, Trie.eval, ih]
  | 0, .node _ _ _, _, _, _, hwf, _, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, _, hwf, _, _ => False.elim hwf
  | 0, _, _ :: _, _, _, _, hp, _ => by simp at hp
  | 0, _, _, _ :: _, _, _, _, hq => by simp at hq
  | _ + 1, _, [], _, _, _, hp, _ => by simp at hp
  | _ + 1, _, _, [], _, _, _, hq => by simp at hq

/-! ### 6. Direct-Fold Sparse Primal Certificate Checker (Zero `native_decide`) -/

/-- Evaluate a sparse 1-chain `L : List (ℕ × List Trit × Trit)` at `(e, x)`. -/
def sparseChain {m c : ℕ} (L : List (ℕ × List Trit × Trit)) (e : Fin m)
    (x : Fin c → ZMod 3) : ZMod 3 :=
  (L.map (fun t => if t.1 = e.val ∧ t.2.1 = vecToTrits x then t.2.2.toZMod else 0)).sum

/-- Sum of coefficients for edge `e` in `L`. -/
def colorSumEdge (L : List (ℕ × List Trit × Trit)) (e : ℕ) : Trit :=
  L.foldl (fun acc t => if t.1 = e then acc.add t.2.2 else acc) .z0

lemma colorSumEdge_toZMod (L : List (ℕ × List Trit × Trit)) (e : ℕ) :
    (colorSumEdge L e).toZMod =
    (L.map (fun t => if t.1 = e then t.2.2.toZMod else 0)).sum := by
  have haux : ∀ (L : List (ℕ × List Trit × Trit)) (acc : Trit),
      (L.foldl (fun a t => if t.1 = e then a.add t.2.2 else a) acc).toZMod =
      acc.toZMod + (L.map (fun t => if t.1 = e then t.2.2.toZMod else 0)).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons t rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs with h
      · rw [Trit.toZMod_add, add_assoc]
      · simp
  simpa [colorSumEdge, Trit.toZMod] using haux L .z0

/-- Single-step trie update for vertex `v` from one sparse chain entry `(ei, p, val)`,
using precomputed trit vectors `bTrits` (pure constructor reduction, zero `ZMod` overhead). -/
def stepBdry {n m : ℕ} (src dst : Fin m → Fin n) (bTrits : Fin m → List Trit)
    (v : Fin n) (acc : Trie) (t : ℕ × List Trit × Trit) : Trie :=
  if h : t.1 < m then
    let e : Fin m := ⟨t.1, h⟩
    let s := src e == v
    let d := dst e == v
    if s && !d then
      Trie.add (Trie.add acc (tritListAdd t.2.1 (bTrits e)) t.2.2) t.2.1 t.2.2.neg
    else if d && !s then
      Trie.add (Trie.add acc (tritListAdd t.2.1 (bTrits e)) t.2.2.neg) t.2.1 t.2.2
    else acc
  else acc

/-- Fold all boundary contributions at vertex `v` directly into a ternary trie. -/
def foldBdry {n m : ℕ} (src dst : Fin m → Fin n) (bTrits : Fin m → List Trit)
    (L : List (ℕ × List Trit × Trit)) (v : Fin n) : Trie :=
  L.foldl (stepBdry src dst bTrits v) .empty

/-- Check that every entry in `L` has valid edge index `< m` and trit path length `= c`. -/
def validEntries (m c : ℕ) (L : List (ℕ × List Trit × Trit)) : Bool :=
  L.all fun (ei, p, _) => ei < m && p.length == c

/-- Check that all `m` edges have color sum `1 ∈ ZMod 3`. -/
def checkColors (m : ℕ) (L : List (ℕ × List Trit × Trit)) : Bool :=
  (List.finRange m).all fun e => colorSumEdge L e.val == .z1

private lemma eval_foldBdry_aux {n m c : ℕ} (G : GraphicMatroidData n m c)
    (bTrits : Fin m → List Trit) (hb : ∀ e, bTrits e = vecToTrits (G.b e))
    (v : Fin n) (x : Fin c → ZMod 3) :
    ∀ (M : List (ℕ × List Trit × Trit)) (acc : Trie),
      Trie.WF c acc →
      (∀ t ∈ M, t.1 < m ∧ t.2.1.length = c) →
      Trie.eval (M.foldl (stepBdry G.src G.dst bTrits v) acc) (vecToTrits x) =
      Trie.eval acc (vecToTrits x) +
        ∑ e : Fin m, cutCoeff G v e *
          ((M.map (fun t => if t.1 = e.val ∧ t.2.1 = vecToTrits (x - G.b e) then t.2.2.toZMod else 0)).sum -
           (M.map (fun t => if t.1 = e.val ∧ t.2.1 = vecToTrits x then t.2.2.toZMod else 0)).sum)
  | [], acc, _, _ => by simp
  | (ei, p, val) :: rest, acc, hwf, hM => by
    have hlt : ei < m := (hM (ei, p, val) (List.mem_cons_self ..)).1
    have hplen : p.length = c := (hM (ei, p, val) (List.mem_cons_self ..)).2
    have hrest := fun u hu => hM u (List.mem_cons_of_mem _ hu)
    let e₀ : Fin m := ⟨ei, hlt⟩
    have hb0 : bTrits e₀ = vecToTrits (G.b e₀) := hb e₀
    have hadd_len : (tritListAdd p (bTrits e₀)).length = c := by
      rw [hb0, tritListAdd_length _ _ (by rw [hplen, vecToTrits_length]), hplen]
    have hstep_wf : Trie.WF c (stepBdry G.src G.dst bTrits v acc (ei, p, val)) := by
      unfold stepBdry
      simp only [hlt, ↓reduceDIte]
      split_ifs
      · exact Trie.wf_add _ (Trie.wf_add _ hwf hadd_len) hplen
      · exact Trie.wf_add _ (Trie.wf_add _ hwf hadd_len) hplen
      · exact hwf
    have hshift_iff : p = vecToTrits (x - G.b e₀) ↔
        tritListAdd p (bTrits e₀) = vecToTrits x := by
      rw [hb0]
      obtain ⟨y, rfl⟩ := vecToTrits_surjective p hplen
      rw [← vecToTrits_add]
      constructor
      · intro h; rw [vecToTrits_injective h, sub_add_cancel]
      · intro h; rw [eq_sub_of_add_eq (vecToTrits_injective h)]
    have hstep_eval :
        Trie.eval (stepBdry G.src G.dst bTrits v acc (ei, p, val)) (vecToTrits x) =
        Trie.eval acc (vecToTrits x) +
          cutCoeff G v e₀ *
            ((if p = vecToTrits (x - G.b e₀) then val.toZMod else 0) -
             (if p = vecToTrits x then val.toZMod else 0)) := by
      unfold stepBdry
      simp only [hlt, ↓reduceDIte]
      by_cases hs : G.src e₀ = v <;> by_cases hd : G.dst e₀ = v
      · simp [e₀, cutCoeff, hs, hd]
      · have hd' : (G.dst e₀ == v) = false := beq_eq_false_iff_ne.mpr hd
        simp only [e₀, cutCoeff, hs, hd, hd', beq_self_eq_true, ↓reduceIte, sub_zero, one_mul,
          Bool.not_false, Bool.and_true]
        rw [Trie.eval_add _ (Trie.wf_add _ hwf hadd_len) hplen (vecToTrits_length x),
            Trie.eval_add _ hwf hadd_len (vecToTrits_length x), add_assoc]
        have hiff : (p = vecToTrits (x - G.b ⟨ei, hlt⟩)) ↔ (tritListAdd p (bTrits ⟨ei, hlt⟩) = vecToTrits x) := hshift_iff
        simp only [hiff]
        congr 1
        simp only [e₀, Trit.toZMod_neg]; split_ifs <;> ring
      · have hs' : (G.src e₀ == v) = false := beq_eq_false_iff_ne.mpr hs
        simp only [e₀, cutCoeff, hs, hd, hs', beq_self_eq_true, ↓reduceIte, zero_sub,
          Bool.false_and, Bool.false_eq_true, Bool.not_false, Bool.and_true]
        rw [Trie.eval_add _ (Trie.wf_add _ hwf hadd_len) hplen (vecToTrits_length x),
            Trie.eval_add _ hwf hadd_len (vecToTrits_length x), add_assoc]
        have hiff : (p = vecToTrits (x - G.b ⟨ei, hlt⟩)) ↔ (tritListAdd p (bTrits ⟨ei, hlt⟩) = vecToTrits x) := hshift_iff
        simp only [hiff]
        congr 1
        simp only [e₀, Trit.toZMod_neg]; split_ifs <;> ring
      · have hs' : (G.src e₀ == v) = false := beq_eq_false_iff_ne.mpr hs
        have hd' : (G.dst e₀ == v) = false := beq_eq_false_iff_ne.mpr hd
        simp [e₀, cutCoeff, hs, hd, hs', hd']
    have hsingle : (∑ e : Fin m, cutCoeff G v e *
        ((if ei = e.val ∧ p = vecToTrits (x - G.b e) then val.toZMod else 0) -
         (if ei = e.val ∧ p = vecToTrits x then val.toZMod else 0))) =
        cutCoeff G v e₀ *
          ((if p = vecToTrits (x - G.b e₀) then val.toZMod else 0) -
           (if p = vecToTrits x then val.toZMod else 0)) := by
      rw [Finset.sum_eq_single e₀]
      · simp [e₀]
      · intro e _ hne
        have hne' : ei ≠ e.val := fun heq => hne (Fin.ext heq.symm)
        simp [hne']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [eval_foldBdry_aux G bTrits hb v x rest _ hstep_wf hrest, hstep_eval, ← hsingle, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    congr 1; ext e; ring

/-- **Master Primal Soundness Theorem**: if `validEntries`, `checkColors`, and per-vertex
`foldBdry` all pass, then `sparseChain L` is a valid primal 1-chain certifying `InM3 G`. -/
theorem inM3_of_sparse_cert {n m c : ℕ} (G : GraphicMatroidData n m c)
    (bTrits : Fin m → List Trit) (hb : ∀ e, bTrits e = vecToTrits (G.b e))
    (L : List (ℕ × List Trit × Trit))
    (hvalid : validEntries m c L = true)
    (hcol : checkColors m L = true)
    (hbdry : ∀ v : Fin n, foldBdry G.src G.dst bTrits L v = .empty) :
    InM3 G := by
  have hL_valid : ∀ t ∈ L, t.1 < m ∧ t.2.1.length = c := by
    intro t ht
    have h1 := List.all_eq_true.mp hvalid t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact h1
  refine ⟨sparseChain L, ?_, ?_⟩
  · intro e
    have he_ok := List.all_eq_true.mp hcol e (List.mem_finRange e)
    simp only [beq_iff_eq] at he_ok
    have hcs : (L.map (fun t => if t.1 = e.val then t.2.2.toZMod else 0)).sum = 1 := by
      rw [← colorSumEdge_toZMod, he_ok]; rfl
    rw [← hcs]
    have hswap : ∀ (M : List (ℕ × List Trit × Trit)),
        (∀ t ∈ M, t.2.1.length = c) →
        (∑ x : Fin c → ZMod 3,
          (M.map (fun t => if t.1 = e.val ∧ t.2.1 = vecToTrits x then t.2.2.toZMod else 0)).sum) =
        (M.map (fun t => if t.1 = e.val then t.2.2.toZMod else 0)).sum := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons t rest ih =>
        intro hM
        have htlen : t.2.1.length = c := hM t (List.mem_cons_self ..)
        have hrest : ∀ u ∈ rest, u.2.1.length = c := fun u hu => hM u (List.mem_cons_of_mem _ hu)
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih hrest]
        congr 1
        obtain ⟨x₀, hx₀⟩ := vecToTrits_surjective t.2.1 htlen
        by_cases heq : t.1 = e.val
        · simp only [heq, true_and, ↓reduceIte]
          have hcond : ∀ x : Fin c → ZMod 3,
              (if t.2.1 = vecToTrits x then t.2.2.toZMod else 0) =
              (if x = x₀ then t.2.2.toZMod else 0) := by
            intro x
            by_cases hx : x = x₀
            · subst hx; simp [hx₀]
            · have hne : t.2.1 ≠ vecToTrits x := by
                intro he; apply hx; exact (vecToTrits_injective (hx₀.trans he)).symm
              simp [hx, hne]
          simp_rw [hcond]
          simp
        · simp [heq]
    exact hswap L (fun t ht => (hL_valid t ht).2)
  · intro v x
    have h1 := eval_foldBdry_aux G bTrits hb v x L Trie.empty (Trie.wf_empty c) hL_valid
    have hv : L.foldl (stepBdry G.src G.dst bTrits v) .empty = .empty := hbdry v
    rw [hv] at h1
    simp only [Trie.eval, zero_add] at h1
    exact h1.symm

/-! ### Primal Orbit Certificate: `con_apex` (M(K_{1,2,2,2}) / apex (contract edge (0,1); n=6, m=17, c=12, support=460)) -/
def G_con_apex : GraphicMatroidData 6 17 12 where
  src e := match e.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨0, by omega⟩
    | 2 => ⟨0, by omega⟩
    | 3 => ⟨0, by omega⟩
    | 4 => ⟨0, by omega⟩
    | 5 => ⟨0, by omega⟩
    | 6 => ⟨0, by omega⟩
    | 7 => ⟨0, by omega⟩
    | 8 => ⟨0, by omega⟩
    | 9 => ⟨1, by omega⟩
    | 10 => ⟨1, by omega⟩
    | 11 => ⟨1, by omega⟩
    | 12 => ⟨1, by omega⟩
    | 13 => ⟨2, by omega⟩
    | 14 => ⟨2, by omega⟩
    | 15 => ⟨3, by omega⟩
    | _ => ⟨3, by omega⟩
  dst e := match e.val with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨3, by omega⟩
    | 3 => ⟨4, by omega⟩
    | 4 => ⟨5, by omega⟩
    | 5 => ⟨2, by omega⟩
    | 6 => ⟨3, by omega⟩
    | 7 => ⟨4, by omega⟩
    | 8 => ⟨5, by omega⟩
    | 9 => ⟨2, by omega⟩
    | 10 => ⟨3, by omega⟩
    | 11 => ⟨4, by omega⟩
    | 12 => ⟨5, by omega⟩
    | 13 => ⟨4, by omega⟩
    | 14 => ⟨5, by omega⟩
    | 15 => ⟨4, by omega⟩
    | _ => ⟨5, by omega⟩
  b e j := match e.val, j.val with
    | 0, 4 => (1 : ZMod 3)
    | 0, 5 => (1 : ZMod 3)
    | 0, 6 => (1 : ZMod 3)
    | 0, 7 => (1 : ZMod 3)
    | 1, 0 => (2 : ZMod 3)
    | 1, 4 => (2 : ZMod 3)
    | 1, 8 => (1 : ZMod 3)
    | 1, 9 => (1 : ZMod 3)
    | 2, 1 => (2 : ZMod 3)
    | 2, 5 => (2 : ZMod 3)
    | 2, 10 => (1 : ZMod 3)
    | 2, 11 => (1 : ZMod 3)
    | 3, 2 => (2 : ZMod 3)
    | 3, 6 => (2 : ZMod 3)
    | 3, 8 => (2 : ZMod 3)
    | 3, 10 => (2 : ZMod 3)
    | 4, 3 => (2 : ZMod 3)
    | 4, 7 => (2 : ZMod 3)
    | 4, 9 => (2 : ZMod 3)
    | 4, 11 => (2 : ZMod 3)
    | 5, 0 => (1 : ZMod 3)
    | 6, 1 => (1 : ZMod 3)
    | 7, 2 => (1 : ZMod 3)
    | 8, 3 => (1 : ZMod 3)
    | 9, 4 => (1 : ZMod 3)
    | 10, 5 => (1 : ZMod 3)
    | 11, 6 => (1 : ZMod 3)
    | 12, 7 => (1 : ZMod 3)
    | 13, 8 => (1 : ZMod 3)
    | 14, 9 => (1 : ZMod 3)
    | 15, 10 => (1 : ZMod 3)
    | 16, 11 => (1 : ZMod 3)
    | _, _ => 0

def bTrits_con_apex (e : Fin 17) : List Trit :=
  match e.val with
    | 0 => [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0]
    | 1 => [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0]
    | 2 => [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1]
    | 3 => [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0]
    | 4 => [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2]
    | 5 => [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 6 => [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 7 => [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 8 => [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 9 => [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 10 => [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0]
    | 11 => [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0]
    | 12 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0]
    | 13 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0]
    | 14 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0]
    | 15 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0]
    | _ => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1]

def cert_con_apex : List (ℕ × List Trit × Trit) := [
  (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z1),
  (1, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (4, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (6, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (6, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z1), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z1),
  (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z1),
  (3, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z2),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z2),
  (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1),
  (13, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2], .z1),
  (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (1, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (8, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (8, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (10, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0], .z2),
  (13, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z1),
  (2, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (1, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z2),
  (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z2),
  (3, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (8, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (3, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (8, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z1), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z1), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z1),
  (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1),
  (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1),
  (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z1),
  (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1),
  (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z2),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z2),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z2),
  (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z2),
  (5, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (1, [.z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (1, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (6, [.z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (7, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (8, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (4, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (1, [.z2, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z1), (5, [.z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z1), (5, [.z1, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (2, [.z0, .z2, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z1, .z1], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z0, .z2, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0], .z1), (7, [.z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z1), (7, [.z0, .z0, .z1, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z2, .z0, .z2], .z1), (8, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (1, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z2, .z1, .z0, .z0], .z1), (5, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (1, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z1, .z2, .z0, .z0], .z1), (5, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (2, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z2, .z1], .z1), (6, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (2, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2], .z1), (6, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z1, .z0, .z2, .z0], .z1), (7, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z1, .z0], .z1), (7, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z1),
  (4, [.z0, .z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0, .z1, .z0, .z2], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z1], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z1),
  (5, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (1, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (5, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (1, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (6, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (2, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (6, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (2, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (7, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z2),
  (8, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z2),
  (5, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (1, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (5, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (1, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2),
  (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z2),
  (7, [.z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (8, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z2, .z0, .z0], .z1), (5, [.z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z2, .z1, .z0, .z0], .z1), (5, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z1),
  (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z2], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z2, .z1], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z1),
  (3, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z1, .z0], .z1), (7, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (3, [.z0, .z0, .z2, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z2, .z0], .z1), (7, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z1], .z1), (8, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (4, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z1, .z0, .z2], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z2], .z1), (5, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z2, .z2, .z0], .z1), (5, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1),
  (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z1], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z1, .z2], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z1),
  (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z2, .z1], .z1), (7, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z1, .z0], .z1), (7, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1),
  (4, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z2], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (4, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z1], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1),
  (5, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (1, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z2), (5, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (1, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z2),
  (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z2), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z2),
  (7, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z2), (7, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0], .z2),
  (8, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z2), (8, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1], .z2),
  (1, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2),
  (9, [.z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z2], .z2),
  (1, [.z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2], .z2),
  (3, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (4, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z1], .z2),
  (1, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2),
  (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z2),
  (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2),
  (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z2], .z1),
  (3, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z2),
  (3, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z2),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z2)
]

theorem con_apex_in_M3 : InM3 G_con_apex :=
  inM3_of_sparse_cert G_con_apex bTrits_con_apex (by decide) cert_con_apex
    (by decide) (by decide) (by intro v; fin_cases v <;> decide)

/-! ### Primal Orbit Certificate: `con_oct` (M(K_{1,2,2,2}) / oct (contract edge (1,3); n=6, m=17, c=12, support=256)) -/
def G_con_oct : GraphicMatroidData 6 17 12 where
  src e := match e.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨0, by omega⟩
    | 2 => ⟨0, by omega⟩
    | 3 => ⟨0, by omega⟩
    | 4 => ⟨0, by omega⟩
    | 5 => ⟨0, by omega⟩
    | 6 => ⟨1, by omega⟩
    | 7 => ⟨1, by omega⟩
    | 8 => ⟨1, by omega⟩
    | 9 => ⟨1, by omega⟩
    | 10 => ⟨2, by omega⟩
    | 11 => ⟨2, by omega⟩
    | 12 => ⟨2, by omega⟩
    | 13 => ⟨1, by omega⟩
    | 14 => ⟨1, by omega⟩
    | 15 => ⟨3, by omega⟩
    | _ => ⟨3, by omega⟩
  dst e := match e.val with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨1, by omega⟩
    | 3 => ⟨3, by omega⟩
    | 4 => ⟨4, by omega⟩
    | 5 => ⟨5, by omega⟩
    | 6 => ⟨3, by omega⟩
    | 7 => ⟨4, by omega⟩
    | 8 => ⟨5, by omega⟩
    | 9 => ⟨2, by omega⟩
    | 10 => ⟨3, by omega⟩
    | 11 => ⟨4, by omega⟩
    | 12 => ⟨5, by omega⟩
    | 13 => ⟨4, by omega⟩
    | 14 => ⟨5, by omega⟩
    | 15 => ⟨4, by omega⟩
    | _ => ⟨5, by omega⟩
  b e j := match e.val, j.val with
    | 0, 0 => (2 : ZMod 3)
    | 0, 1 => (1 : ZMod 3)
    | 0, 2 => (1 : ZMod 3)
    | 0, 3 => (1 : ZMod 3)
    | 0, 4 => (1 : ZMod 3)
    | 0, 8 => (1 : ZMod 3)
    | 0, 9 => (1 : ZMod 3)
    | 1, 4 => (2 : ZMod 3)
    | 1, 5 => (1 : ZMod 3)
    | 1, 6 => (1 : ZMod 3)
    | 1, 7 => (1 : ZMod 3)
    | 2, 0 => (1 : ZMod 3)
    | 3, 1 => (2 : ZMod 3)
    | 3, 5 => (2 : ZMod 3)
    | 3, 10 => (1 : ZMod 3)
    | 3, 11 => (1 : ZMod 3)
    | 4, 2 => (2 : ZMod 3)
    | 4, 6 => (2 : ZMod 3)
    | 4, 8 => (2 : ZMod 3)
    | 4, 10 => (2 : ZMod 3)
    | 5, 3 => (2 : ZMod 3)
    | 5, 7 => (2 : ZMod 3)
    | 5, 9 => (2 : ZMod 3)
    | 5, 11 => (2 : ZMod 3)
    | 6, 1 => (1 : ZMod 3)
    | 7, 2 => (1 : ZMod 3)
    | 8, 3 => (1 : ZMod 3)
    | 9, 4 => (1 : ZMod 3)
    | 10, 5 => (1 : ZMod 3)
    | 11, 6 => (1 : ZMod 3)
    | 12, 7 => (1 : ZMod 3)
    | 13, 8 => (1 : ZMod 3)
    | 14, 9 => (1 : ZMod 3)
    | 15, 10 => (1 : ZMod 3)
    | 16, 11 => (1 : ZMod 3)
    | _, _ => 0

def bTrits_con_oct (e : Fin 17) : List Trit :=
  match e.val with
    | 0 => [.z2, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0]
    | 1 => [.z0, .z0, .z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z0, .z0]
    | 2 => [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 3 => [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1]
    | 4 => [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0]
    | 5 => [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2]
    | 6 => [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 7 => [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 8 => [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 9 => [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 10 => [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0]
    | 11 => [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0]
    | 12 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0]
    | 13 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0]
    | 14 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0]
    | 15 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0]
    | _ => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1]

def cert_con_oct : List (ℕ × List Trit × Trit) := [
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (2, [.z2, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z2, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (0, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (2, [.z2, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z2), (0, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (2, [.z2, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z2), (0, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (0, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (0, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1),
  (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0], .z2), (5, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2], .z2), (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z0], .z2), (5, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1], .z2),
  (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z2, .z0], .z2), (5, [.z0, .z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2], .z2), (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1], .z2), (5, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2], .z2),
  (0, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z1), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z1), (2, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z1),
  (0, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1),
  (5, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z2), (5, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z2),
  (7, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z1), (13, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z1), (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z1),
  (7, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z1), (13, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z1), (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z1),
  (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z2), (14, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z2), (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z2),
  (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (14, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z2), (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z2),
  (13, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2),
  (13, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1),
  (2, [.z2, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (0, [.z1, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (2, [.z2, .z1, .z1, .z1, .z0, .z1, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z1, .z0, .z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (2, [.z2, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z0, .z1], .z2), (0, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (2, [.z2, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0], .z2), (0, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2),
  (3, [.z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (3, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (1, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (1, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z1),
  (7, [.z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (13, [.z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (8, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (14, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1),
  (7, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (13, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (8, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z1), (14, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z1),
  (10, [.z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (10, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (10, [.z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0], .z2), (10, [.z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z0, .z1], .z2),
  (11, [.z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (12, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (15, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (16, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z1),
  (1, [.z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z2), (1, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z2), (3, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z2, .z0], .z2), (3, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z2], .z2),
  (4, [.z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z1), (5, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z1), (4, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z2, .z0], .z1), (5, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z2], .z1),
  (2, [.z2, .z1, .z2, .z1, .z1, .z0, .z0, .z0, .z2, .z1, .z1, .z0], .z1), (0, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z1), (2, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z0, .z1, .z2, .z0, .z1], .z1), (0, [.z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z1),
  (2, [.z2, .z1, .z2, .z1, .z1, .z0, .z1, .z0, .z2, .z1, .z0, .z0], .z1), (0, [.z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (2, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z1, .z2, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1),
  (2, [.z2, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z2, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (2, [.z2, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (0, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (2, [.z2, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z0, .z1], .z1), (0, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (2, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2),
  (0, [.z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (2, [.z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (0, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (2, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2),
  (9, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z1), (6, [.z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z1), (6, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z1),
  (4, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z2, .z1, .z2, .z1], .z2), (5, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z1, .z2, .z1, .z2], .z2), (4, [.z0, .z0, .z2, .z1, .z0, .z0, .z2, .z1, .z2, .z1, .z0, .z1], .z2), (5, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z2, .z1, .z2, .z1, .z0], .z2),
  (11, [.z0, .z0, .z1, .z1, .z0, .z0, .z2, .z1, .z1, .z1, .z1, .z1], .z2), (12, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z2, .z1, .z1, .z1, .z1], .z2), (15, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z1], .z2), (16, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z2], .z2),
  (9, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1], .z1), (9, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z1, .z1, .z1], .z1), (6, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1], .z1), (6, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0], .z1),
  (7, [.z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z1), (13, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z2, .z0, .z1, .z0], .z1), (8, [.z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z1), (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z2, .z0, .z1], .z1),
  (7, [.z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z1), (13, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z1, .z1], .z1), (8, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z1), (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z2, .z1, .z1], .z1),
  (14, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z2), (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0], .z2), (13, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z2), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1], .z2),
  (14, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1, .z1], .z2), (13, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z2), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1], .z2),
  (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2),
  (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2),
  (9, [.z0, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (9, [.z0, .z1, .z1, .z1, .z0, .z1, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (6, [.z0, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z0, .z1], .z2), (6, [.z0, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0], .z2),
  (3, [.z0, .z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0], .z1), (3, [.z0, .z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1], .z1), (1, [.z0, .z0, .z1, .z1, .z1, .z2, .z1, .z0, .z1, .z1, .z1, .z1], .z1), (1, [.z0, .z0, .z1, .z1, .z1, .z2, .z0, .z1, .z1, .z1, .z1, .z1], .z1),
  (2, [.z2, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0], .z2), (0, [.z1, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (2, [.z2, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1], .z2), (0, [.z1, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2),
  (2, [.z2, .z0, .z1, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z1, .z1], .z2), (0, [.z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (2, [.z2, .z0, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1], .z2), (0, [.z1, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z2),
  (10, [.z0, .z0, .z1, .z1, .z1, .z2, .z1, .z0, .z1, .z1, .z1, .z1], .z1), (10, [.z0, .z0, .z1, .z1, .z1, .z2, .z0, .z1, .z1, .z1, .z1, .z1], .z1), (10, [.z0, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0], .z1), (10, [.z0, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1], .z1),
  (4, [.z0, .z1, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z1, .z2, .z0], .z1), (5, [.z0, .z1, .z1, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z2], .z1), (4, [.z0, .z1, .z0, .z1, .z1, .z0, .z2, .z0, .z0, .z1, .z1, .z0], .z1), (5, [.z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0, .z0, .z1], .z1),
  (13, [.z0, .z1, .z2, .z1, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (7, [.z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z2, .z1, .z0, .z0], .z1), (14, [.z0, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (8, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1, .z2, .z0, .z0], .z1),
  (13, [.z0, .z1, .z2, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (7, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2, .z1, .z1, .z0], .z1), (14, [.z0, .z1, .z1, .z2, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z1), (8, [.z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1, .z2, .z0, .z1], .z1),
  (3, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (3, [.z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (1, [.z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0], .z2), (1, [.z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z0, .z1], .z2)
]

theorem con_oct_in_M3 : InM3 G_con_oct :=
  inM3_of_sparse_cert G_con_oct bTrits_con_oct (by decide) cert_con_oct
    (by decide) (by decide) (by intro v; fin_cases v <;> decide)

/-! ### Primal Orbit Certificate: `del_oct` (M(K_{1,2,2,2}) \ oct (delete edge (1,3); n=7, m=17, c=11, support=376)) -/
def G_del_oct : GraphicMatroidData 7 17 11 where
  src e := match e.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨0, by omega⟩
    | 2 => ⟨0, by omega⟩
    | 3 => ⟨0, by omega⟩
    | 4 => ⟨0, by omega⟩
    | 5 => ⟨0, by omega⟩
    | 6 => ⟨1, by omega⟩
    | 7 => ⟨1, by omega⟩
    | 8 => ⟨1, by omega⟩
    | 9 => ⟨2, by omega⟩
    | 10 => ⟨2, by omega⟩
    | 11 => ⟨2, by omega⟩
    | 12 => ⟨2, by omega⟩
    | 13 => ⟨3, by omega⟩
    | 14 => ⟨3, by omega⟩
    | 15 => ⟨4, by omega⟩
    | _ => ⟨4, by omega⟩
  dst e := match e.val with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨3, by omega⟩
    | 3 => ⟨4, by omega⟩
    | 4 => ⟨5, by omega⟩
    | 5 => ⟨6, by omega⟩
    | 6 => ⟨4, by omega⟩
    | 7 => ⟨5, by omega⟩
    | 8 => ⟨6, by omega⟩
    | 9 => ⟨3, by omega⟩
    | 10 => ⟨4, by omega⟩
    | 11 => ⟨5, by omega⟩
    | 12 => ⟨6, by omega⟩
    | 13 => ⟨5, by omega⟩
    | 14 => ⟨6, by omega⟩
    | 15 => ⟨5, by omega⟩
    | _ => ⟨6, by omega⟩
  b e j := match e.val, j.val with
    | 0, 0 => (1 : ZMod 3)
    | 0, 1 => (1 : ZMod 3)
    | 0, 2 => (1 : ZMod 3)
    | 1, 3 => (1 : ZMod 3)
    | 1, 4 => (1 : ZMod 3)
    | 1, 5 => (1 : ZMod 3)
    | 1, 6 => (1 : ZMod 3)
    | 2, 3 => (2 : ZMod 3)
    | 2, 7 => (1 : ZMod 3)
    | 2, 8 => (1 : ZMod 3)
    | 3, 0 => (2 : ZMod 3)
    | 3, 4 => (2 : ZMod 3)
    | 3, 9 => (1 : ZMod 3)
    | 3, 10 => (1 : ZMod 3)
    | 4, 1 => (2 : ZMod 3)
    | 4, 5 => (2 : ZMod 3)
    | 4, 7 => (2 : ZMod 3)
    | 4, 9 => (2 : ZMod 3)
    | 5, 2 => (2 : ZMod 3)
    | 5, 6 => (2 : ZMod 3)
    | 5, 8 => (2 : ZMod 3)
    | 5, 10 => (2 : ZMod 3)
    | 6, 0 => (1 : ZMod 3)
    | 7, 1 => (1 : ZMod 3)
    | 8, 2 => (1 : ZMod 3)
    | 9, 3 => (1 : ZMod 3)
    | 10, 4 => (1 : ZMod 3)
    | 11, 5 => (1 : ZMod 3)
    | 12, 6 => (1 : ZMod 3)
    | 13, 7 => (1 : ZMod 3)
    | 14, 8 => (1 : ZMod 3)
    | 15, 9 => (1 : ZMod 3)
    | 16, 10 => (1 : ZMod 3)
    | _, _ => 0

def bTrits_del_oct (e : Fin 17) : List Trit :=
  match e.val with
    | 0 => [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 1 => [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0]
    | 2 => [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0]
    | 3 => [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1]
    | 4 => [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0]
    | 5 => [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2]
    | 6 => [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 7 => [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 8 => [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 9 => [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 10 => [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0]
    | 11 => [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0]
    | 12 => [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0]
    | 13 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0]
    | 14 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0]
    | 15 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0]
    | _ => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1]

def cert_del_oct : List (ℕ × List Trit × Trit) := [
  (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1),
  (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (3, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (7, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (13, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (11, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (15, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (16, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (4, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (5, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2),
  (15, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (4, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (13, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (4, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (5, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (4, [.z2, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (5, [.z2, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (15, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (16, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (11, [.z2, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (12, [.z2, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (4, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (5, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (4, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (5, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (7, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (8, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (13, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (14, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (4, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (5, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (4, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z2), (7, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (8, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (13, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z1), (8, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z2), (13, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z2), (15, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (11, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z2), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z2), (16, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z1), (11, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z1), (11, [.z0, .z0, .z0, .z1, .z1, .z2, .z1, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0], .z1),
  (15, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z1], .z1), (16, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z2], .z1), (13, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (7, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (8, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1),
  (2, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (2, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (4, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z2),
  (4, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (5, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (7, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (8, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1),
  (13, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (14, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (0, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1),
  (2, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z1], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z1], .z1), (4, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z2), (5, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z2),
  (4, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z1], .z2), (5, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z1], .z2), (7, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (8, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1),
  (13, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z1], .z1), (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z1], .z1), (4, [.z0, .z2, .z0, .z2, .z2, .z1, .z2, .z2, .z0, .z2, .z0], .z1), (5, [.z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2], .z1),
  (4, [.z1, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z1, .z2], .z1), (5, [.z1, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z2, .z1], .z1), (7, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z1), (8, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z1),
  (13, [.z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z1), (14, [.z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (6, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (13, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (8, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (9, [.z2, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (6, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (6, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (6, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (1, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1),
  (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (11, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (12, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1),
  (4, [.z0, .z2, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0], .z1), (5, [.z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2], .z1), (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z0], .z1), (5, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1], .z1),
  (3, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0], .z1), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1], .z1), (1, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1),
  (0, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (2, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (1, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (3, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (11, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (15, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (1, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (1, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2),
  (3, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1),
  (7, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0], .z2),
  (0, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (0, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1),
  (1, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2),
  (13, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (11, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (7, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (8, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (10, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (10, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (2, [.z1, .z0, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (2, [.z1, .z1, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (0, [.z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2), (0, [.z2, .z0, .z2, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2),
  (13, [.z1, .z0, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (14, [.z1, .z1, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (7, [.z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2), (8, [.z2, .z0, .z2, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2),
  (15, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (11, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2),
  (4, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (5, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1), (4, [.z2, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (5, [.z2, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1),
  (7, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (8, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (13, [.z2, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (14, [.z2, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2),
  (15, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z1), (16, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z1), (11, [.z2, .z0, .z0, .z2, .z2, .z1, .z0, .z1, .z1, .z1, .z1], .z1), (12, [.z2, .z0, .z0, .z2, .z2, .z0, .z1, .z1, .z1, .z1, .z1], .z1),
  (4, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (5, [.z1, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (4, [.z2, .z0, .z0, .z2, .z2, .z2, .z0, .z1, .z1, .z1, .z1], .z1), (5, [.z2, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z1, .z1, .z1], .z1),
  (1, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (1, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (3, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z2), (3, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z2),
  (11, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (12, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (15, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z2), (16, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z2),
  (4, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z0], .z2), (5, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1], .z2), (4, [.z0, .z2, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0], .z2), (5, [.z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z2], .z2),
  (1, [.z1, .z2, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (1, [.z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (3, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z1, .z0], .z2), (3, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z2, .z0, .z1], .z2),
  (1, [.z1, .z2, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (1, [.z1, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (3, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0], .z1), (3, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z2, .z0, .z0], .z1),
  (11, [.z1, .z2, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (12, [.z1, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (15, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0], .z1), (16, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z2, .z0, .z0], .z1),
  (7, [.z1, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (8, [.z1, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z1, .z2, .z0, .z0], .z1),
  (3, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (3, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (1, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z1),
  (10, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (10, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z0, .z0], .z2),
  (11, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (15, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z2), (16, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z2),
  (4, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z1, .z0], .z2), (5, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z1], .z2), (4, [.z2, .z2, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z1], .z2), (5, [.z2, .z0, .z2, .z0, .z2, .z0, .z1, .z0, .z2, .z1, .z0], .z2),
  (0, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (2, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z2), (2, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z2),
  (11, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1), (15, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z1), (16, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z1),
  (4, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (5, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (4, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (5, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z1], .z2),
  (7, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (8, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (13, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z1, .z1], .z1), (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z1, .z1], .z1),
  (16, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z1), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z1, .z1], .z1), (11, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z1, .z1, .z1], .z1),
  (6, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z2), (9, [.z2, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z1], .z2), (9, [.z2, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z1], .z2),
  (8, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (7, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0, .z1, .z1], .z1), (13, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1], .z1),
  (0, [.z0, .z2, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z2, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z2), (2, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z1, .z1], .z2), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z1], .z2),
  (1, [.z0, .z0, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z2, .z0, .z1, .z0, .z0], .z1), (3, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z1], .z1), (3, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z2], .z1),
  (13, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z1, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (7, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (8, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1),
  (2, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (0, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2),
  (7, [.z0, .z2, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z1), (8, [.z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z1), (13, [.z1, .z1, .z0, .z0, .z1, .z1, .z0, .z2, .z0, .z0, .z2], .z1), (14, [.z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z2, .z2, .z0], .z1),
  (15, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (11, [.z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (12, [.z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (9, [.z2, .z0, .z0, .z2, .z2, .z2, .z0, .z1, .z1, .z1, .z1], .z1), (9, [.z2, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z1, .z1, .z1], .z1), (6, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (6, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1),
  (10, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (10, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z1], .z2), (10, [.z0, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z1, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2),
  (9, [.z1, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (9, [.z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (6, [.z2, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2), (6, [.z2, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2),
  (7, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (8, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z0, .z0], .z1),
  (1, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (1, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (3, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z1),
  (4, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (5, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (4, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z2),
  (0, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (2, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2),
  (4, [.z1, .z0, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z1, .z0], .z1), (5, [.z1, .z1, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z1], .z1), (4, [.z2, .z2, .z0, .z2, .z2, .z1, .z0, .z0, .z1, .z0, .z1], .z1), (5, [.z2, .z0, .z2, .z2, .z2, .z0, .z1, .z1, .z0, .z1, .z0], .z1),
  (15, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (16, [.z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (11, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z1, .z1, .z1], .z2), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z1, .z1, .z1], .z2),
  (11, [.z1, .z2, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (12, [.z1, .z1, .z2, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (15, [.z2, .z1, .z0, .z2, .z2, .z0, .z0, .z2, .z1, .z1, .z1], .z2), (16, [.z2, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z2, .z1, .z1], .z2),
  (3, [.z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z2), (3, [.z1, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z2), (1, [.z2, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z1], .z2), (1, [.z2, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z1], .z2)
]

theorem del_oct_in_M3 : InM3 G_del_oct :=
  inM3_of_sparse_cert G_del_oct bTrits_del_oct (by decide) cert_del_oct
    (by decide) (by decide) (by intro v; fin_cases v <;> decide)

/-! ### Primal Orbit Certificate: `del_apex` (M(K_{1,2,2,2}) \ apex (delete edge (0,1); n=7, m=17, c=11, support=3182)) -/
def G_del_apex : GraphicMatroidData 7 17 11 where
  src e := match e.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨0, by omega⟩
    | 2 => ⟨0, by omega⟩
    | 3 => ⟨0, by omega⟩
    | 4 => ⟨0, by omega⟩
    | 5 => ⟨1, by omega⟩
    | 6 => ⟨1, by omega⟩
    | 7 => ⟨1, by omega⟩
    | 8 => ⟨1, by omega⟩
    | 9 => ⟨2, by omega⟩
    | 10 => ⟨2, by omega⟩
    | 11 => ⟨2, by omega⟩
    | 12 => ⟨2, by omega⟩
    | 13 => ⟨3, by omega⟩
    | 14 => ⟨3, by omega⟩
    | 15 => ⟨4, by omega⟩
    | _ => ⟨4, by omega⟩
  dst e := match e.val with
    | 0 => ⟨2, by omega⟩
    | 1 => ⟨3, by omega⟩
    | 2 => ⟨4, by omega⟩
    | 3 => ⟨5, by omega⟩
    | 4 => ⟨6, by omega⟩
    | 5 => ⟨3, by omega⟩
    | 6 => ⟨4, by omega⟩
    | 7 => ⟨5, by omega⟩
    | 8 => ⟨6, by omega⟩
    | 9 => ⟨3, by omega⟩
    | 10 => ⟨4, by omega⟩
    | 11 => ⟨5, by omega⟩
    | 12 => ⟨6, by omega⟩
    | 13 => ⟨5, by omega⟩
    | 14 => ⟨6, by omega⟩
    | 15 => ⟨5, by omega⟩
    | _ => ⟨6, by omega⟩
  b e j := match e.val, j.val with
    | 0, 3 => (1 : ZMod 3)
    | 0, 4 => (1 : ZMod 3)
    | 0, 5 => (1 : ZMod 3)
    | 0, 6 => (1 : ZMod 3)
    | 1, 0 => (1 : ZMod 3)
    | 1, 1 => (1 : ZMod 3)
    | 1, 2 => (1 : ZMod 3)
    | 1, 3 => (2 : ZMod 3)
    | 1, 7 => (1 : ZMod 3)
    | 1, 8 => (1 : ZMod 3)
    | 2, 0 => (2 : ZMod 3)
    | 2, 4 => (2 : ZMod 3)
    | 2, 9 => (1 : ZMod 3)
    | 2, 10 => (1 : ZMod 3)
    | 3, 1 => (2 : ZMod 3)
    | 3, 5 => (2 : ZMod 3)
    | 3, 7 => (2 : ZMod 3)
    | 3, 9 => (2 : ZMod 3)
    | 4, 2 => (2 : ZMod 3)
    | 4, 6 => (2 : ZMod 3)
    | 4, 8 => (2 : ZMod 3)
    | 4, 10 => (2 : ZMod 3)
    | 5, 0 => (2 : ZMod 3)
    | 5, 1 => (2 : ZMod 3)
    | 5, 2 => (2 : ZMod 3)
    | 6, 0 => (1 : ZMod 3)
    | 7, 1 => (1 : ZMod 3)
    | 8, 2 => (1 : ZMod 3)
    | 9, 3 => (1 : ZMod 3)
    | 10, 4 => (1 : ZMod 3)
    | 11, 5 => (1 : ZMod 3)
    | 12, 6 => (1 : ZMod 3)
    | 13, 7 => (1 : ZMod 3)
    | 14, 8 => (1 : ZMod 3)
    | 15, 9 => (1 : ZMod 3)
    | 16, 10 => (1 : ZMod 3)
    | _, _ => 0

def bTrits_del_apex (e : Fin 17) : List Trit :=
  match e.val with
    | 0 => [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0]
    | 1 => [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0]
    | 2 => [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1]
    | 3 => [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0]
    | 4 => [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2]
    | 5 => [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 6 => [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 7 => [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 8 => [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 9 => [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0]
    | 10 => [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0]
    | 11 => [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0]
    | 12 => [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0]
    | 13 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0]
    | 14 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0]
    | 15 => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0]
    | _ => [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1]

def cert_del_apex : List (ℕ × List Trit × Trit) := [
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z1), (2, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1),
  (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (3, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (4, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (3, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (4, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (1, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (2, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (11, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (6, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (5, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (8, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (7, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (6, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (8, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (7, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (8, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (7, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (8, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (5, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (5, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (6, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (9, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (10, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1),
  (11, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (12, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (1, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (11, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (12, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (11, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (9, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (10, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (10, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (3, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (15, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (16, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (13, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (14, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z0], .z1), (16, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z2], .z1),
  (13, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2], .z1), (15, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2], .z1), (15, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z1),
  (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z1), (3, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (4, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1),
  (3, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (1, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (2, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1),
  (1, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (11, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (5, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (6, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1),
  (7, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (5, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (7, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (6, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2), (5, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2),
  (8, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (7, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (6, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (8, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (11, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2), (12, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2),
  (11, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (12, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (9, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (10, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2),
  (9, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (10, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (3, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (14, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1),
  (15, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (16, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (13, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (15, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (14, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (16, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1),
  (16, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (15, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (15, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z2, .z0], .z1), (13, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z1, .z1], .z1),
  (16, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z2], .z1), (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z1], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (13, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (14, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1),
  (15, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (16, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (13, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0], .z1), (15, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z2], .z1),
  (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z1, .z0, .z0], .z1), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z1], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (13, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2),
  (16, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (15, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (15, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0], .z2), (13, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z2], .z2),
  (16, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z2], .z2), (14, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z2], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (16, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z2),
  (16, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (14, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (1, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (11, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (3, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (3, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (1, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (11, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (9, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (5, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (0, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (0, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z2), (0, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z2),
  (0, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z2),
  (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (1, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (2, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1),
  (3, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (4, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (9, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (9, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1),
  (12, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (11, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (2, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (12, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1),
  (11, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (12, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (9, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (10, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (10, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (3, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (1, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (16, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1),
  (13, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (14, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (14, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z2, .z2, .z0], .z1), (16, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z2], .z1),
  (13, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2], .z1), (15, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z2, .z2], .z1), (15, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (13, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z2], .z1),
  (13, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (3, [.z2, .z2, .z2, .z2, .z1, .z1, .z1, .z2, .z2, .z0, .z0], .z2), (4, [.z2, .z2, .z2, .z2, .z1, .z1, .z1, .z2, .z2, .z0, .z0], .z2),
  (3, [.z1, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z2, .z2], .z2), (4, [.z1, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z2, .z2], .z2), (1, [.z0, .z1, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z1, .z0], .z2), (2, [.z0, .z1, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z1, .z0], .z2),
  (1, [.z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z1, .z0, .z1], .z2), (2, [.z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z1, .z0, .z1], .z2), (11, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z0, .z0, .z0, .z0], .z2),
  (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z0, .z0, .z0], .z2), (13, [.z2, .z2, .z2, .z2, .z1, .z1, .z1, .z2, .z2, .z0, .z0], .z1), (14, [.z2, .z2, .z2, .z2, .z1, .z1, .z1, .z2, .z2, .z0, .z0], .z1),
  (15, [.z1, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z2, .z2], .z1), (16, [.z1, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z2, .z2], .z1), (13, [.z0, .z1, .z0, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z1, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0, .z0], .z1),
  (14, [.z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z1, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (13, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2),
  (16, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (15, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (15, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z0], .z2), (13, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z2, .z0, .z1, .z1], .z2),
  (16, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z2], .z2), (14, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z2, .z1, .z1], .z2), (14, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (16, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z2), (13, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z2),
  (16, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (14, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z1, .z1, .z2, .z1, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0], .z2), (1, [.z1, .z1, .z1, .z1, .z2, .z2, .z2, .z1, .z1, .z0, .z0], .z2), (2, [.z2, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z1], .z2),
  (3, [.z0, .z2, .z0, .z2, .z2, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (4, [.z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2], .z2), (2, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (1, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z1), (9, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z1),
  (12, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z1), (11, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z1), (3, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z2), (12, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z2),
  (11, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z2), (12, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z2), (9, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2), (10, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2),
  (9, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2), (10, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2), (13, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z1), (14, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z1),
  (15, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z1), (16, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z1), (13, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z0, .z0], .z1),
  (14, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z2], .z2), (13, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2), (14, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2),
  (15, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z2), (16, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z2), (13, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z1, .z2, .z0, .z0], .z2), (15, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z1, .z2], .z2),
  (14, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0], .z2), (16, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z1], .z2), (4, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z2),
  (4, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (3, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z2),
  (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z2), (12, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z2),
  (12, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z2), (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z2),
  (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (11, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z1), (9, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (3, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z1), (4, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z1), (1, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z1),
  (1, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z2, .z0], .z1),
  (16, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0], .z1),
  (16, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z2], .z1), (3, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (4, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1),
  (1, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z1), (2, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z1), (11, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (2, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1),
  (1, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1), (1, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (4, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (4, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1),
  (3, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1), (3, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (15, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (16, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1),
  (13, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1), (14, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (14, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (16, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z1),
  (13, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (15, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (13, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z1),
  (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z1), (1, [.z1, .z2, .z1, .z2, .z0, .z1, .z0, .z2, .z1, .z1, .z0], .z1), (1, [.z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z2, .z0, .z1], .z1),
  (2, [.z2, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z2, .z1], .z1), (2, [.z2, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z2], .z1), (3, [.z2, .z1, .z2, .z1, .z0, .z2, .z0, .z1, .z2, .z2, .z0], .z1), (3, [.z1, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z1, .z2], .z1),
  (4, [.z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z1, .z0, .z2], .z1), (4, [.z1, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z2, .z1], .z1), (9, [.z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (10, [.z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (12, [.z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (4, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (11, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (0, [.z2, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (0, [.z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (0, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (0, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (0, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z2, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (2, [.z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1),
  (3, [.z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (4, [.z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (9, [.z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (5, [.z2, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (6, [.z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (7, [.z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (8, [.z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (5, [.z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (10, [.z2, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (9, [.z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (12, [.z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (11, [.z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (2, [.z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (4, [.z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (3, [.z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (0, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (0, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (0, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (0, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (0, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (0, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (0, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (0, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (0, [.z0, .z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (0, [.z0, .z1, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z1, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (0, [.z2, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (1, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (2, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (2, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (3, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (3, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (4, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (4, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (9, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (10, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (12, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (12, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (2, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (1, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (1, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (4, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (4, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (3, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (3, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (10, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (9, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (11, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (11, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (3, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (4, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (3, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (4, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (1, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (2, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (1, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (2, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (11, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (5, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (5, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (6, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (6, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (7, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (7, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (8, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (8, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (5, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (6, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (7, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (7, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (8, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (8, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (6, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (6, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (5, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (5, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (8, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (8, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (7, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (7, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (6, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (5, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (7, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (7, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (11, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (12, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (11, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (12, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (9, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (10, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (9, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (10, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (3, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (1, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (5, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (5, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (6, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (6, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (7, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (7, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (8, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (8, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (5, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (6, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (8, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (3, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (4, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (3, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (4, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (1, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (2, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2),
  (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (2, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (11, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (12, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (11, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (12, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (9, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (10, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2),
  (9, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (10, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2),
  (2, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (3, [.z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (3, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (4, [.z0, .z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (4, [.z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (9, [.z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (9, [.z0, .z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2),
  (10, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (11, [.z1, .z1, .z1, .z2, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (11, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z1], .z2),
  (12, [.z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (3, [.z1, .z1, .z1, .z2, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (4, [.z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2),
  (3, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (4, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (1, [.z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (2, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (1, [.z0, .z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (2, [.z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (11, [.z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2),
  (11, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (9, [.z1, .z1, .z1, .z2, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (10, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z1], .z2),
  (9, [.z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2), (10, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (0, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z1), (0, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z1),
  (0, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z1], .z1), (0, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z1], .z1), (0, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (0, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (0, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (0, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (0, [.z0, .z1, .z0, .z0, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z1), (0, [.z0, .z0, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z1),
  (0, [.z0, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z1, .z0], .z1), (0, [.z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z1], .z1), (0, [.z2, .z2, .z2, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z1),
  (0, [.z2, .z2, .z2, .z0, .z2, .z2, .z0, .z2, .z2, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z1),
  (2, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z1], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z1], .z1), (3, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (3, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (4, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (4, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (9, [.z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (9, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1),
  (10, [.z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (10, [.z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (11, [.z2, .z2, .z2, .z1, .z0, .z1, .z0, .z2, .z2, .z0, .z0], .z1), (11, [.z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z2], .z1),
  (12, [.z2, .z2, .z2, .z1, .z0, .z0, .z1, .z2, .z2, .z0, .z0], .z1), (12, [.z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z2], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z2, .z0, .z0], .z2),
  (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z1], .z2), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z2], .z2), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0], .z2), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1, .z0], .z2),
  (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z2], .z2), (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z1], .z2), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (2, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (2, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (7, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (8, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (7, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (8, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (5, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (5, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (6, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (7, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (8, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (8, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (7, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1),
  (8, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (7, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (5, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1),
  (6, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (5, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (8, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (7, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1),
  (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (9, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (9, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (10, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (10, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (11, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (11, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (12, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (12, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (2, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (11, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (12, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1),
  (11, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (9, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (10, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (10, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (1, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1),
  (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (3, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (4, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z1),
  (3, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z1), (4, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z1), (1, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z0], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z2], .z1),
  (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2], .z1), (2, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2], .z1), (11, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z1), (4, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z2), (3, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z2),
  (4, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z2), (3, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z2), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z0], .z2), (1, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z2], .z2),
  (2, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2], .z2), (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2], .z2), (12, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (11, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (12, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z2),
  (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (16, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z1, .z0], .z1), (15, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z1], .z1),
  (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z1), (13, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z1), (16, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z2], .z1), (14, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z2], .z1),
  (15, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2], .z1), (13, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2], .z1), (16, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2], .z1),
  (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z2, .z0], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z2], .z2),
  (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z1, .z1], .z2), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z1], .z2), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2, .z0], .z2), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1], .z2),
  (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z2], .z2), (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2], .z2), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z2), (2, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z2, .z0], .z1), (2, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z2], .z1),
  (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z1, .z1], .z1), (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z1], .z1), (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2, .z0], .z1), (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1], .z1),
  (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z2], .z1), (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2], .z1), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1), (13, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2], .z1), (14, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2], .z1),
  (15, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2], .z1), (16, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2], .z1), (13, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z1, .z1], .z1), (15, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z1], .z1),
  (14, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z1], .z1), (16, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z2], .z1), (2, [.z2, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0], .z1), (2, [.z2, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z1], .z1),
  (1, [.z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z1), (1, [.z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z1), (4, [.z2, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0], .z1), (4, [.z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z1),
  (3, [.z2, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z1], .z1), (3, [.z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (14, [.z2, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0], .z2), (13, [.z2, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z1], .z2),
  (16, [.z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z2), (15, [.z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z2), (15, [.z2, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (13, [.z1, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z2),
  (16, [.z2, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (14, [.z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (14, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (16, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (16, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (14, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (5, [.z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (6, [.z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1),
  (7, [.z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (8, [.z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (5, [.z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (7, [.z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (7, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2), (8, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2),
  (7, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (8, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (5, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2),
  (5, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (6, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (7, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (5, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1),
  (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (13, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (15, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (3, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (4, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1),
  (3, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (4, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (1, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (2, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1),
  (1, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (2, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (11, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (7, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (8, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1),
  (7, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (8, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (5, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (6, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1),
  (5, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (6, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (7, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (7, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (5, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2), (9, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2),
  (12, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (11, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (2, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (4, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (3, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (14, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1),
  (15, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (16, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (13, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1),
  (14, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (13, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (15, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (3, [.z2, .z0, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (4, [.z2, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1),
  (3, [.z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (4, [.z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (1, [.z2, .z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (2, [.z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1),
  (1, [.z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (2, [.z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (11, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z2, .z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (13, [.z2, .z0, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2), (14, [.z2, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2),
  (15, [.z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (16, [.z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (13, [.z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (15, [.z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (14, [.z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (16, [.z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (13, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z2, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (16, [.z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (13, [.z2, .z2, .z2, .z1, .z0, .z1, .z0, .z2, .z2, .z0, .z0], .z1), (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z1, .z2, .z2, .z0, .z0], .z1),
  (15, [.z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z2], .z1), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z2], .z1), (13, [.z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z1),
  (14, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (13, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (14, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1),
  (15, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (16, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (13, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (15, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z1),
  (14, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z1), (16, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z1), (3, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z1), (4, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z1),
  (3, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z2], .z1), (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z2, .z2], .z1), (1, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (2, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z1, .z0], .z1),
  (1, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (2, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (11, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z1),
  (11, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1], .z1), (9, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z2], .z1),
  (9, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z2, .z2], .z1), (13, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z2), (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z2),
  (15, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z2], .z2), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z2, .z2], .z2), (13, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (15, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (14, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (16, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (13, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (14, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2),
  (15, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (16, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (13, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z1, .z2, .z0, .z0], .z2), (15, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z2], .z2),
  (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z1, .z0, .z0], .z2), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z2, .z1], .z2), (0, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (0, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (0, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (0, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (0, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (0, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1),
  (0, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (0, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z1),
  (0, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z0], .z1), (0, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0, .z1], .z1), (0, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z2, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z0], .z1),
  (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z2, .z0, .z0], .z1), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2], .z1), (12, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (11, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2),
  (12, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (11, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (10, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (9, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (10, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (9, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (4, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (4, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (2, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (13, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (15, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (15, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (16, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (3, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0], .z2), (4, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z1, .z0, .z0], .z2),
  (3, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1, .z2], .z2), (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z1], .z2), (1, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0], .z2), (2, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z2, .z0], .z2),
  (1, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z1], .z2), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z2], .z2), (11, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (9, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1], .z2), (2, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0], .z2), (2, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z2], .z2),
  (1, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z2], .z2), (1, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z2], .z2), (4, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1, .z0], .z2), (4, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z2),
  (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z2), (10, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (9, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z2),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (13, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (14, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2),
  (15, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (16, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (13, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z2), (15, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z1], .z2),
  (14, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z2), (16, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (13, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (14, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2),
  (15, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (16, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (13, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (15, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2),
  (14, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (16, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (13, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (15, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (14, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (13, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1),
  (16, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (15, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (15, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z2, .z0], .z1), (13, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z1, .z1], .z1),
  (16, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z2], .z1), (14, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z1], .z1), (14, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (16, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (13, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (16, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (14, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (15, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (16, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2),
  (13, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (14, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (14, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (16, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2),
  (13, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (15, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (15, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (13, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2),
  (13, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (13, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (14, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1),
  (15, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (16, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (13, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1), (15, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1),
  (14, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (16, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (14, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1),
  (16, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (15, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (13, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z1),
  (16, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (14, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1),
  (16, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (13, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2, .z0], .z1), (14, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z2], .z1),
  (15, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1], .z1), (16, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2], .z1), (13, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (15, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z1),
  (14, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (16, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (16, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (13, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z1], .z1), (14, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z1], .z1),
  (15, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z1], .z1), (16, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z1], .z1), (13, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z1, .z2, .z2, .z2], .z1), (15, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z1, .z2], .z1),
  (14, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z1, .z2, .z2], .z1), (16, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z1], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (14, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1, .z0], .z2), (14, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1], .z2),
  (15, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (16, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z1], .z2), (13, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z1, .z2, .z2, .z0], .z2), (15, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z1, .z2], .z2),
  (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z1, .z0, .z2], .z2), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z1], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2),
  (15, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1], .z2), (16, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (13, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (16, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (1, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (2, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (3, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (3, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (4, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (10, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (12, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (1, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (3, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (3, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (5, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (15, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (16, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (13, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (14, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (16, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (13, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (15, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (0, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (0, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z1), (0, [.z0, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z1),
  (0, [.z0, .z1, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z1), (0, [.z0, .z1, .z1, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z1), (0, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (0, [.z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (0, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (0, [.z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (0, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2),
  (0, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z2, .z2, .z2, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (0, [.z2, .z2, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z2),
  (0, [.z1, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z2), (0, [.z1, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (0, [.z0, .z1, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z1, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z2),
  (0, [.z0, .z0, .z1, .z2, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z1, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z2), (3, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (4, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (3, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (4, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (1, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (2, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (11, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (12, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (11, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (12, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (9, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (10, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (4, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (3, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (4, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (3, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (1, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (2, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (12, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (11, [.z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (12, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (11, [.z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (10, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (9, [.z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1),
  (10, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (9, [.z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (0, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (0, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (0, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z2),
  (0, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (0, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z0], .z2), (0, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z1, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z1], .z2),
  (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z2], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z2),
  (11, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (1, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (2, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z2), (12, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z2), (9, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2),
  (9, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (10, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (3, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2),
  (3, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (1, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (1, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (3, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (4, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1),
  (3, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (4, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (1, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (2, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1),
  (1, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (2, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (11, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (12, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (11, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (12, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (9, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1),
  (12, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (11, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (2, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (1, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (3, [.z1, .z2, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (4, [.z1, .z1, .z2, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1),
  (3, [.z2, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (4, [.z2, .z0, .z1, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (1, [.z2, .z1, .z2, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (2, [.z1, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1),
  (1, [.z2, .z2, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (2, [.z1, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (11, [.z0, .z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z1),
  (11, [.z0, .z1, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z1), (9, [.z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (9, [.z2, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z1, .z2, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z2), (12, [.z1, .z1, .z2, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z2),
  (11, [.z2, .z1, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z2), (12, [.z2, .z0, .z1, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z2), (9, [.z2, .z1, .z2, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (10, [.z1, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2),
  (9, [.z2, .z2, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (10, [.z1, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (3, [.z0, .z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z1, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0], .z2), (1, [.z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (2, [.z1, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (1, [.z2, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z1, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z1, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (9, [.z2, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1),
  (12, [.z0, .z2, .z0, .z1, .z1, .z0, .z2, .z2, .z0, .z2, .z0], .z1), (11, [.z0, .z0, .z2, .z1, .z1, .z2, .z0, .z0, .z2, .z0, .z2], .z1), (2, [.z2, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1], .z1), (1, [.z1, .z1, .z1, .z1, .z0, .z2, .z2, .z1, .z1, .z0, .z0], .z1),
  (4, [.z0, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z1), (3, [.z0, .z2, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z1), (2, [.z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (1, [.z2, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z1),
  (4, [.z0, .z2, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (3, [.z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (10, [.z1, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z1), (9, [.z2, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0], .z1),
  (12, [.z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z1), (11, [.z0, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z1), (11, [.z1, .z1, .z1, .z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0], .z1), (12, [.z1, .z1, .z1, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0], .z1),
  (11, [.z2, .z0, .z0, .z1, .z0, .z2, .z1, .z0, .z0, .z1, .z1], .z1), (12, [.z2, .z0, .z0, .z1, .z0, .z1, .z2, .z0, .z0, .z1, .z1], .z1), (9, [.z0, .z2, .z0, .z2, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (10, [.z0, .z2, .z0, .z1, .z2, .z0, .z1, .z2, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (10, [.z0, .z0, .z2, .z1, .z2, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (3, [.z0, .z2, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z2, .z0], .z1), (4, [.z0, .z0, .z2, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2], .z1),
  (3, [.z0, .z2, .z0, .z2, .z0, .z1, .z2, .z2, .z0, .z2, .z0], .z1), (4, [.z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z2, .z0, .z2], .z1), (1, [.z1, .z1, .z1, .z1, .z2, .z0, .z2, .z1, .z1, .z0, .z0], .z1), (2, [.z2, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z1, .z1], .z1),
  (1, [.z1, .z1, .z1, .z1, .z2, .z2, .z0, .z1, .z1, .z0, .z0], .z1), (2, [.z2, .z0, .z0, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1], .z1), (2, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0], .z2), (2, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1], .z2),
  (1, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z1, .z0, .z1, .z1], .z2), (1, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z1, .z1, .z1], .z2), (4, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z2, .z2, .z0], .z2), (4, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z2], .z2),
  (3, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2], .z2), (3, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z2, .z2], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z2),
  (9, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z1, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z2], .z2),
  (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (3, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0], .z1), (4, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1], .z1),
  (3, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z1, .z0, .z1, .z1], .z1), (4, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z1, .z1, .z1], .z1), (1, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z2, .z2, .z0], .z1), (2, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z2], .z1),
  (1, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2], .z1), (2, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z2, .z2], .z1), (11, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z1),
  (11, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z1, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z2], .z1),
  (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (2, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z0], .z2), (2, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z2], .z2),
  (1, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z2, .z0, .z1, .z1], .z2), (1, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z2, .z1, .z1], .z2), (4, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z1, .z2, .z0], .z2), (4, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z1], .z2),
  (3, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2], .z2), (3, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z1, .z2], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z2),
  (9, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z1], .z2),
  (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0], .z2), (13, [.z2, .z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z2, .z0], .z2), (14, [.z2, .z2, .z1, .z2, .z1, .z1, .z0, .z2, .z1, .z0, .z2], .z2),
  (15, [.z1, .z2, .z0, .z1, .z2, .z0, .z1, .z2, .z0, .z1, .z2], .z2), (16, [.z1, .z0, .z2, .z1, .z2, .z1, .z0, .z0, .z2, .z2, .z1], .z2), (13, [.z1, .z2, .z1, .z0, .z1, .z2, .z1, .z1, .z1, .z1, .z0], .z2), (15, [.z2, .z1, .z0, .z1, .z0, .z2, .z1, .z1, .z0, .z1, .z1], .z2),
  (14, [.z1, .z1, .z2, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z1], .z2), (16, [.z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z1, .z1, .z1], .z2), (13, [.z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z2, .z1, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z2, .z0, .z1, .z2, .z0, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0, .z0, .z0, .z2], .z2), (3, [.z2, .z2, .z2, .z2, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z1), (4, [.z2, .z2, .z2, .z2, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z1),
  (3, [.z1, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (4, [.z1, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (1, [.z0, .z1, .z0, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z0], .z1), (2, [.z0, .z1, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0, .z0], .z1),
  (1, [.z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1], .z1), (2, [.z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z1, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0, .z1], .z1), (9, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z2, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2], .z1), (13, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (14, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2),
  (15, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (16, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (13, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2),
  (14, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (13, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (15, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z0], .z2),
  (14, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (16, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (14, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1),
  (16, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (15, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (15, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z0], .z1), (13, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z0, .z1, .z1], .z1),
  (16, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z2], .z1), (14, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z0, .z2, .z1, .z1], .z1), (14, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (16, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (15, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z1), (13, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z1),
  (16, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z1), (14, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z1), (13, [.z0, .z2, .z0, .z0, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (14, [.z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2),
  (15, [.z0, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (16, [.z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (13, [.z1, .z1, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (15, [.z2, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2),
  (14, [.z1, .z1, .z1, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (16, [.z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (13, [.z2, .z2, .z2, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z0], .z2), (14, [.z2, .z2, .z2, .z0, .z2, .z2, .z0, .z2, .z2, .z0, .z0], .z2),
  (15, [.z1, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z2), (16, [.z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z2), (13, [.z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (15, [.z0, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2),
  (14, [.z0, .z0, .z1, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2), (16, [.z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (13, [.z0, .z2, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (14, [.z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z2),
  (15, [.z0, .z2, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (16, [.z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (13, [.z1, .z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (15, [.z2, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2),
  (14, [.z1, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (16, [.z2, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (13, [.z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (14, [.z0, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2),
  (15, [.z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (16, [.z0, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (13, [.z1, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z2], .z2), (15, [.z2, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0], .z2),
  (14, [.z1, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z2, .z2], .z2), (16, [.z2, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2], .z2), (13, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z1, .z2, .z0], .z2), (14, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2], .z2),
  (15, [.z0, .z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z1], .z2), (16, [.z0, .z0, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z1, .z2], .z2), (13, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z0, .z1, .z2, .z0], .z2), (15, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z2, .z0, .z0, .z1], .z2),
  (14, [.z1, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2], .z2), (16, [.z2, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z2, .z1, .z0], .z2), (13, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0], .z2),
  (15, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z1], .z2), (16, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0], .z2), (15, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z2], .z2), (16, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z2], .z2), (1, [.z2, .z2, .z2, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0], .z1),
  (3, [.z0, .z1, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z1), (10, [.z0, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z0], .z1),
  (11, [.z0, .z1, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1], .z1), (12, [.z0, .z1, .z1, .z2, .z2, .z0, .z2, .z1, .z0, .z1, .z0], .z1), (1, [.z2, .z2, .z2, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z2), (1, [.z2, .z2, .z2, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z2),
  (2, [.z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z2), (2, [.z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z2), (3, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (3, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z2),
  (4, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (9, [.z2, .z2, .z2, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (9, [.z2, .z2, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z2),
  (10, [.z1, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z2), (10, [.z1, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z2), (11, [.z0, .z1, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z1, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z2),
  (12, [.z0, .z0, .z1, .z2, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z1, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z2), (9, [.z2, .z2, .z2, .z1, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z1), (9, [.z2, .z2, .z2, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z1),
  (10, [.z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (10, [.z1, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (11, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (11, [.z0, .z1, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z0], .z1),
  (12, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z0, .z0, .z1], .z1), (1, [.z2, .z2, .z2, .z2, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z1), (1, [.z2, .z2, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z1),
  (2, [.z1, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z1), (2, [.z1, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z1), (3, [.z0, .z1, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (3, [.z0, .z1, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z0], .z1),
  (4, [.z0, .z0, .z1, .z2, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z1), (4, [.z0, .z0, .z1, .z2, .z2, .z2, .z2, .z0, .z0, .z0, .z1], .z1), (9, [.z0, .z0, .z0, .z2, .z1, .z1, .z1, .z2, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z1, .z1, .z1, .z0, .z2, .z0, .z0], .z1),
  (10, [.z0, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z2, .z1, .z1, .z0, .z0, .z0, .z2], .z1), (11, [.z0, .z0, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z0], .z1),
  (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z2, .z0, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1], .z1), (1, [.z1, .z1, .z1, .z1, .z2, .z2, .z2, .z0, .z1, .z0, .z0], .z1), (1, [.z1, .z1, .z1, .z1, .z2, .z2, .z2, .z1, .z0, .z0, .z0], .z1),
  (2, [.z2, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0, .z1], .z1), (2, [.z2, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z0], .z1), (3, [.z0, .z2, .z0, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z0], .z1), (3, [.z0, .z2, .z0, .z2, .z2, .z1, .z2, .z2, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2], .z1), (4, [.z0, .z0, .z2, .z2, .z2, .z2, .z1, .z0, .z2, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z1), (4, [.z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z1), (1, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z1),
  (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z1), (11, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z0], .z1), (12, [.z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z0], .z1),
  (11, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z2], .z1), (12, [.z1, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z0, .z2, .z0], .z1), (9, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z1), (10, [.z0, .z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z1), (10, [.z0, .z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (3, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1), (4, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z1, .z0, .z0], .z1),
  (3, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (4, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z0, .z1, .z1], .z1), (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z2, .z0], .z1), (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z0, .z2, .z0], .z1),
  (1, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z2], .z1), (2, [.z0, .z0, .z0, .z1, .z1, .z1, .z1, .z0, .z2, .z0, .z2], .z1), (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z1, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z1, .z1, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z1], .z1), (12, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0, .z1, .z1], .z1), (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0, .z2, .z0], .z1),
  (9, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z2], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0, .z2], .z1), (3, [.z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (4, [.z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1),
  (1, [.z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z1), (2, [.z1, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z1), (11, [.z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z2, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (5, [.z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2),
  (6, [.z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (6, [.z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (7, [.z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (7, [.z1, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2),
  (8, [.z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (8, [.z1, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (5, [.z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (6, [.z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z2, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (7, [.z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (8, [.z2, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (7, [.z0, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (8, [.z0, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2),
  (5, [.z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (6, [.z1, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (7, [.z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (5, [.z2, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (6, [.z1, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (1, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z2, .z1, .z2, .z2], .z1), (1, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z2, .z2, .z2], .z1),
  (2, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z2, .z2, .z1], .z1), (2, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z2, .z1, .z2], .z1), (3, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z1, .z1, .z2, .z1], .z1), (3, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z2, .z1, .z1, .z1], .z1),
  (4, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z1, .z1, .z1, .z2], .z1), (4, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z1, .z2, .z1, .z1], .z1), (9, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (10, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z2, .z0], .z1),
  (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z2], .z1), (14, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z2, .z1, .z2, .z2], .z1), (13, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z2, .z2, .z2], .z1),
  (16, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z2, .z2, .z1], .z1), (15, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z2, .z1, .z2], .z1), (15, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z1, .z1, .z1, .z1], .z1), (13, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z1, .z1, .z1, .z1], .z1),
  (16, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z1, .z1, .z1, .z1], .z1), (14, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z1, .z1, .z1, .z1], .z1), (14, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0], .z1),
  (16, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z2], .z1), (1, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z0, .z1, .z2, .z2], .z2), (1, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z0, .z2, .z2], .z2),
  (2, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z2, .z0, .z1], .z2), (2, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z2, .z2, .z1, .z0], .z2), (3, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z2, .z1], .z2), (3, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z2, .z1, .z0, .z1], .z2),
  (4, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z1, .z0, .z1, .z2], .z2), (4, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z1, .z2, .z1, .z0], .z2), (9, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (10, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1], .z2), (0, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (0, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1),
  (0, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1), (0, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (0, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (0, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1),
  (0, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1), (0, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (0, [.z2, .z2, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1),
  (0, [.z1, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (0, [.z0, .z0, .z1, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (0, [.z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (4, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1),
  (3, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1), (4, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1),
  (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (11, [.z2, .z2, .z2, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z2, .z2, .z2, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (11, [.z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (9, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1),
  (10, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1), (10, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (11, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (11, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1], .z1),
  (12, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (1, [.z2, .z2, .z2, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (1, [.z2, .z2, .z2, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1),
  (2, [.z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (2, [.z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (3, [.z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (4, [.z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (4, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (3, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1),
  (4, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1], .z1), (3, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (2, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (1, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z1),
  (2, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1), (1, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (12, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (11, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1),
  (12, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z1), (11, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z1), (10, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (9, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1),
  (10, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (9, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (13, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (14, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1),
  (15, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (16, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (13, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z1, .z2, .z0], .z1), (15, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1], .z1),
  (14, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z2], .z1), (16, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2], .z1), (13, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (14, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1),
  (15, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (16, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (13, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (15, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1),
  (14, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z1), (16, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1), (15, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (16, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1),
  (13, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (14, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (14, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (16, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1),
  (13, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (15, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (15, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (16, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1),
  (13, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (14, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (14, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (16, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1),
  (13, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (15, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (0, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (0, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2),
  (0, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (0, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (0, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (0, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2),
  (0, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (0, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (0, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (2, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (2, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2),
  (1, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (1, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (4, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (4, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2),
  (3, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (3, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (9, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (9, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2),
  (10, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (10, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (11, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (11, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2),
  (12, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (12, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (1, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (1, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2),
  (2, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (2, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (3, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (3, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (4, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (4, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (16, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (15, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z1),
  (14, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z1), (13, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z1), (16, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z1), (14, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z2, .z0, .z0], .z1),
  (15, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z1), (13, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1),
  (14, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (16, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z1),
  (15, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (2, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z1], .z2), (2, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z1, .z2], .z2),
  (1, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1], .z2), (1, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z2, .z1, .z0], .z2), (4, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z2], .z2), (4, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z2, .z0, .z1], .z2),
  (3, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z2, .z2], .z2), (3, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z2, .z2, .z1, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z2), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z2),
  (9, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2], .z2), (12, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (15, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z2, .z1], .z2), (16, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z1, .z2], .z2),
  (13, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z1], .z2), (14, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z2, .z1, .z0], .z2), (14, [.z1, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z2], .z2), (16, [.z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z2, .z0, .z0], .z2),
  (13, [.z1, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z2], .z2), (15, [.z2, .z0, .z2, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z2), (16, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z2),
  (13, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (16, [.z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2),
  (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (1, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z2, .z1, .z1, .z0], .z2), (1, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z1, .z2, .z0, .z1], .z2),
  (2, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z2, .z1], .z2), (2, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z2], .z2), (3, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z1, .z2, .z2, .z0], .z2), (3, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z1, .z2], .z2),
  (4, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z1, .z0, .z2], .z2), (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z2, .z1], .z2), (9, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (10, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (11, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (11, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (12, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (12, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (1, [.z1, .z2, .z2, .z2, .z0, .z1, .z0, .z2, .z1, .z1, .z0], .z1), (1, [.z1, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z2, .z0, .z1], .z1),
  (2, [.z2, .z1, .z1, .z0, .z2, .z1, .z0, .z1, .z0, .z2, .z1], .z1), (2, [.z2, .z1, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z2], .z1), (3, [.z0, .z1, .z2, .z1, .z0, .z2, .z0, .z1, .z2, .z2, .z0], .z1), (3, [.z0, .z1, .z2, .z0, .z1, .z2, .z0, .z2, .z0, .z1, .z2], .z1),
  (4, [.z0, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z1, .z0, .z2], .z1), (4, [.z0, .z2, .z1, .z0, .z1, .z0, .z2, .z0, .z2, .z2, .z1], .z1), (9, [.z0, .z0, .z1, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z1),
  (10, [.z0, .z0, .z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z0, .z1, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0], .z1), (11, [.z1, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (11, [.z2, .z2, .z2, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (12, [.z1, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (12, [.z2, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z1, .z2, .z1, .z1, .z0, .z1, .z0, .z2, .z1, .z1, .z0], .z2), (13, [.z1, .z1, .z2, .z1, .z0, .z0, .z1, .z1, .z2, .z0, .z1], .z2),
  (16, [.z2, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z2, .z1], .z2), (15, [.z2, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z1, .z2], .z2), (15, [.z2, .z1, .z2, .z1, .z0, .z1, .z0, .z1, .z2, .z1, .z0], .z2), (13, [.z1, .z2, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1, .z2], .z2),
  (16, [.z2, .z2, .z1, .z1, .z0, .z0, .z1, .z2, .z1, .z0, .z1], .z2), (14, [.z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z1], .z2), (14, [.z2, .z2, .z2, .z2, .z0, .z2, .z0, .z2, .z2, .z0, .z0], .z2), (13, [.z2, .z2, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z0, .z0], .z2),
  (16, [.z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z2, .z2], .z2), (15, [.z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z2, .z2], .z2), (15, [.z0, .z1, .z0, .z2, .z0, .z2, .z0, .z1, .z0, .z0, .z0], .z2), (13, [.z0, .z1, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z0], .z2),
  (16, [.z0, .z0, .z1, .z2, .z0, .z0, .z2, .z0, .z1, .z0, .z0], .z2), (14, [.z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z1], .z2), (14, [.z1, .z2, .z1, .z2, .z0, .z1, .z0, .z0, .z1, .z1, .z0], .z1), (13, [.z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z1], .z1),
  (16, [.z2, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z1], .z1), (15, [.z2, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z0], .z1), (15, [.z2, .z1, .z2, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0], .z1), (13, [.z1, .z2, .z0, .z0, .z1, .z2, .z0, .z1, .z0, .z0, .z2], .z1),
  (16, [.z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z0, .z0, .z1], .z1), (14, [.z1, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z1, .z2, .z0], .z1), (14, [.z0, .z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z1, .z0, .z0], .z1),
  (16, [.z0, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z1),
  (16, [.z0, .z0, .z0, .z2, .z0, .z0, .z1, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z1), (7, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (8, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (7, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (8, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (5, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (6, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (5, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (7, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (7, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (5, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (6, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (2, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (2, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (1, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (1, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (4, [.z2, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (4, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (3, [.z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (3, [.z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (10, [.z2, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (10, [.z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (9, [.z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (9, [.z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (12, [.z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (11, [.z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (11, [.z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (6, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (6, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (5, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (5, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (8, [.z2, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (8, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (7, [.z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (7, [.z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (6, [.z2, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (6, [.z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (5, [.z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (5, [.z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (8, [.z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (7, [.z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (7, [.z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (5, [.z0, .z2, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (5, [.z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (6, [.z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (6, [.z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (7, [.z1, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (7, [.z2, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (8, [.z1, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (8, [.z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (5, [.z2, .z1, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z2, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (6, [.z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z1, .z2, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (7, [.z2, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2),
  (8, [.z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z2, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z1, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (11, [.z0, .z0, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2], .z2), (1, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (2, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (3, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2], .z2), (4, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2], .z2), (0, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z2], .z2), (0, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z0], .z2),
  (0, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (0, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z2),
  (11, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2], .z2), (1, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (2, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z0, .z0], .z2),
  (3, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z1], .z2), (4, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z0, .z1, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1),
  (10, [.z0, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z1], .z1), (10, [.z0, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z1], .z1), (11, [.z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (12, [.z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (12, [.z0, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (1, [.z2, .z1, .z2, .z1, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (1, [.z2, .z2, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1),
  (2, [.z1, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (2, [.z1, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (3, [.z1, .z2, .z1, .z2, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (3, [.z2, .z1, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z1], .z1),
  (4, [.z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (4, [.z2, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z1], .z1), (2, [.z2, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (2, [.z2, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0], .z1),
  (1, [.z1, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (1, [.z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (4, [.z1, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (4, [.z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (3, [.z1, .z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (3, [.z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (10, [.z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (10, [.z1, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (9, [.z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (9, [.z2, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z1, .z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (12, [.z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (11, [.z1, .z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (11, [.z2, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (0, [.z2, .z1, .z1, .z2, .z1, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (0, [.z1, .z2, .z2, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z1], .z1),
  (0, [.z0, .z2, .z1, .z0, .z0, .z2, .z1, .z2, .z0, .z2, .z0], .z1), (0, [.z0, .z1, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2], .z1), (0, [.z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1], .z1), (0, [.z0, .z0, .z0, .z1, .z0, .z2, .z2, .z1, .z1, .z0, .z0], .z1),
  (0, [.z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z1), (0, [.z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z1), (0, [.z1, .z2, .z1, .z2, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z1, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z2),
  (0, [.z2, .z1, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z1], .z2), (0, [.z2, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z1], .z2), (0, [.z2, .z1, .z2, .z1, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z2), (0, [.z1, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z0], .z2),
  (0, [.z2, .z2, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (0, [.z1, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z2], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2], .z2),
  (0, [.z0, .z0, .z0, .z2, .z0, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0, .z2, .z0, .z2], .z2), (0, [.z0, .z0, .z0, .z1, .z2, .z0, .z2, .z1, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z1, .z1], .z2),
  (0, [.z0, .z0, .z0, .z1, .z2, .z2, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1], .z2), (7, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (8, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (7, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (8, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (5, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (6, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (5, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (6, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (7, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (8, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (7, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (8, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (5, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (6, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (5, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (6, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (7, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (8, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (7, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (8, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (5, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (6, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1),
  (5, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (6, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (7, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (8, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (7, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (8, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (5, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (6, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1),
  (5, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (6, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (2, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (2, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (1, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (1, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (4, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (4, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (3, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (3, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (10, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (10, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (9, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (9, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (12, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (12, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (11, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (11, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (4, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (3, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (4, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (3, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (2, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (1, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (2, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (1, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (12, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (11, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (12, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (11, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (10, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (9, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (10, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (9, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (9, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (9, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (10, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (10, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (11, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (11, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (12, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (12, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (1, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (1, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2),
  (2, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (2, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (3, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (3, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (4, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (4, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (2, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z2, .z0], .z1), (2, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z2], .z1),
  (1, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z1, .z1], .z1), (1, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z1], .z1), (4, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z1, .z2, .z0], .z1), (4, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1], .z1),
  (3, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z1, .z2, .z0, .z2], .z1), (3, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z2], .z1), (10, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z1),
  (9, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (12, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (12, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z1], .z1),
  (11, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z1), (11, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z1, .z0, .z2, .z1, .z0, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z2, .z0, .z0], .z1),
  (2, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z2, .z1], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z2], .z1), (3, [.z0, .z2, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z2, .z0], .z1), (3, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z1, .z0], .z1),
  (4, [.z0, .z0, .z2, .z1, .z0, .z0, .z2, .z0, .z1, .z0, .z2], .z1), (4, [.z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z1], .z1), (9, [.z0, .z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (9, [.z0, .z0, .z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1),
  (10, [.z0, .z2, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (11, [.z1, .z1, .z1, .z2, .z0, .z1, .z0, .z0, .z1, .z0, .z0], .z1), (11, [.z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z1], .z1),
  (12, [.z1, .z1, .z1, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z0], .z1), (12, [.z2, .z0, .z0, .z0, .z2, .z0, .z1, .z0, .z0, .z1, .z0], .z1), (0, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (0, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2),
  (0, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2), (0, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (0, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (0, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (0, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (0, [.z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z2), (0, [.z0, .z0, .z1, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z2),
  (0, [.z0, .z1, .z0, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (0, [.z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (0, [.z2, .z2, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (0, [.z1, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2),
  (0, [.z2, .z2, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (0, [.z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z0, .z0, .z0], .z1),
  (2, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z1], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1, .z0], .z1), (3, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (3, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z1),
  (4, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (4, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (9, [.z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (9, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1),
  (10, [.z0, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (11, [.z2, .z2, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z1), (11, [.z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z1),
  (12, [.z2, .z2, .z2, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z1), (12, [.z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z2, .z0, .z1, .z1, .z2, .z0], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z1, .z0, .z2], .z2),
  (2, [.z2, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z1, .z1], .z2), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z1], .z2), (3, [.z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z2, .z0], .z2), (3, [.z0, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z2, .z1], .z2),
  (4, [.z0, .z0, .z2, .z2, .z0, .z0, .z2, .z1, .z2, .z0, .z2], .z2), (4, [.z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z1, .z2], .z2), (9, [.z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (9, [.z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2),
  (10, [.z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (10, [.z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (11, [.z2, .z2, .z2, .z1, .z0, .z1, .z0, .z2, .z0, .z0, .z0], .z2), (11, [.z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z0], .z2),
  (12, [.z2, .z2, .z2, .z1, .z0, .z0, .z1, .z0, .z2, .z0, .z0], .z2), (12, [.z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z2], .z2), (0, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z2), (0, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z2),
  (0, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z2), (0, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z2), (0, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z2), (0, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1], .z2),
  (0, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z2), (0, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z0, .z2], .z2),
  (0, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z0, .z2, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z2], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z1, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z1, .z1], .z2),
  (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z1, .z1, .z0, .z0], .z2), (0, [.z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1, .z1], .z2), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (1, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1),
  (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (2, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (3, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1], .z1),
  (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1), (4, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (9, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1),
  (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z1),
  (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z1), (2, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z2, .z0], .z1), (2, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z2], .z1),
  (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z1], .z1), (1, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0], .z1), (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z2, .z0], .z1), (4, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z1], .z1),
  (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z1, .z0, .z0, .z2], .z1), (3, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1),
  (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1], .z1),
  (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1], .z1), (3, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (4, [.z1, .z1, .z1, .z2, .z0, .z0, .z0, .z1, .z1, .z1, .z1], .z1),
  (3, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (4, [.z2, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z1), (1, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z2], .z1), (2, [.z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z2, .z2, .z2], .z1),
  (1, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2], .z1), (2, [.z0, .z0, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2], .z1), (11, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z1), (12, [.z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z1),
  (11, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0], .z1), (3, [.z0, .z2, .z2, .z1, .z1, .z2, .z0, .z2, .z2, .z2, .z2], .z1), (4, [.z0, .z2, .z2, .z1, .z1, .z0, .z2, .z2, .z2, .z2, .z2], .z1),
  (1, [.z0, .z1, .z1, .z2, .z0, .z1, .z1, .z1, .z1, .z1, .z1], .z1), (2, [.z0, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z1, .z1], .z1), (11, [.z0, .z1, .z0, .z2, .z2, .z1, .z0, .z1, .z0, .z1, .z0], .z1), (12, [.z0, .z0, .z1, .z2, .z2, .z0, .z1, .z0, .z1, .z0, .z1], .z1),
  (9, [.z2, .z2, .z2, .z1, .z0, .z2, .z2, .z2, .z2, .z0, .z0], .z1), (10, [.z1, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z2, .z2], .z1), (3, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z1, .z2, .z2, .z2], .z1), (4, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z1, .z2, .z2], .z1),
  (3, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z1, .z2], .z1), (4, [.z0, .z2, .z2, .z1, .z1, .z0, .z0, .z2, .z2, .z2, .z1], .z1), (1, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z2, .z1, .z1, .z1], .z1), (2, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z2, .z1], .z1),
  (1, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z2, .z1, .z1], .z1), (2, [.z0, .z1, .z1, .z0, .z0, .z1, .z1, .z1, .z1, .z1, .z2], .z1), (11, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z2, .z0, .z0], .z1),
  (11, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z1, .z0], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z1], .z1), (13, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z1, .z2, .z2, .z0], .z2), (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z1, .z0, .z2], .z2),
  (15, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z1, .z2], .z2), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z2, .z1], .z2), (13, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z1, .z0], .z2), (15, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z1, .z1], .z2),
  (14, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z1], .z2), (16, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z1], .z2), (13, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z2),
  (15, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0], .z2), (13, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (16, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (10, [.z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0], .z2), (10, [.z0, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z1], .z2),
  (9, [.z0, .z0, .z2, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z2), (9, [.z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z2), (12, [.z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0], .z2), (12, [.z1, .z1, .z1, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z2),
  (11, [.z2, .z0, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z1], .z2), (11, [.z1, .z1, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z2), (2, [.z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (2, [.z1, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (1, [.z2, .z2, .z2, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (1, [.z2, .z2, .z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (3, [.z0, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (3, [.z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (15, [.z2, .z1, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0], .z2), (16, [.z2, .z2, .z1, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z1], .z2),
  (13, [.z1, .z2, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z2), (14, [.z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z2), (14, [.z1, .z2, .z1, .z1, .z0, .z1, .z0, .z0, .z1, .z1, .z0], .z2), (16, [.z2, .z1, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z1], .z2),
  (13, [.z1, .z1, .z2, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z1], .z2), (15, [.z2, .z0, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z1, .z0], .z2), (15, [.z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z1, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (13, [.z0, .z1, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z0, .z0, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (14, [.z2, .z2, .z2, .z2, .z0, .z2, .z0, .z0, .z2, .z0, .z0], .z2), (16, [.z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z2], .z2),
  (13, [.z2, .z2, .z2, .z2, .z0, .z0, .z2, .z2, .z0, .z0, .z0], .z2), (15, [.z1, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z2, .z0], .z2), (14, [.z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z1, .z0], .z2), (13, [.z2, .z0, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z1], .z2),
  (16, [.z1, .z1, .z1, .z0, .z1, .z1, .z0, .z1, .z0, .z0, .z2], .z2), (15, [.z1, .z1, .z1, .z0, .z1, .z0, .z1, .z0, .z1, .z2, .z0], .z2), (15, [.z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0], .z2), (13, [.z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2], .z2),
  (16, [.z0, .z2, .z0, .z1, .z0, .z0, .z1, .z2, .z0, .z0, .z0], .z2), (14, [.z0, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z2, .z0], .z2), (14, [.z0, .z0, .z1, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2),
  (16, [.z0, .z0, .z1, .z0, .z2, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (15, [.z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (15, [.z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (13, [.z2, .z2, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z0, .z0], .z2),
  (16, [.z1, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (14, [.z2, .z2, .z2, .z0, .z2, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (7, [.z0, .z1, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2), (8, [.z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2),
  (7, [.z0, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (8, [.z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (5, [.z2, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2), (6, [.z1, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1, .z0], .z2),
  (5, [.z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (6, [.z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z1], .z2), (7, [.z1, .z2, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z1, .z1, .z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (7, [.z2, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z2, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z2, .z1, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z1, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0], .z2),
  (5, [.z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (6, [.z1, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2), (14, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z2),
  (15, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (16, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z2), (13, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (15, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (14, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (16, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (13, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (14, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (15, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (16, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (13, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (16, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (14, [.z0, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1), (13, [.z0, .z0, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z0, .z0], .z1),
  (16, [.z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (15, [.z0, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z2], .z1), (15, [.z1, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1),
  (16, [.z1, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (14, [.z2, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (14, [.z1, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z1, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0], .z1),
  (16, [.z2, .z2, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z2, .z0, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0], .z1), (15, [.z1, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1), (13, [.z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1),
  (16, [.z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (14, [.z2, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (7, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (8, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (7, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (8, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (5, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (6, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z1),
  (5, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (6, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (7, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (8, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (7, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (8, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (5, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z1), (6, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z1),
  (5, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z1), (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z1), (8, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (7, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2),
  (8, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (7, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (6, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (5, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (6, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (5, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (8, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (7, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (8, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (7, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (6, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (5, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2),
  (6, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (5, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (14, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z1), (13, [.z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z1),
  (16, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z1), (15, [.z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z1), (15, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1), (13, [.z0, .z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0], .z1),
  (16, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z0, .z1, .z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z0], .z1), (14, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z1), (13, [.z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z1),
  (16, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z2, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z1), (15, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1), (13, [.z0, .z0, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z2, .z0], .z1),
  (16, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (14, [.z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z2], .z1), (11, [.z2, .z0, .z2, .z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (12, [.z2, .z2, .z0, .z1, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2),
  (11, [.z1, .z1, .z0, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (12, [.z1, .z0, .z1, .z0, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (9, [.z2, .z0, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z2), (10, [.z1, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2),
  (9, [.z2, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (10, [.z1, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (3, [.z0, .z1, .z0, .z2, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2), (4, [.z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2),
  (3, [.z0, .z1, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (4, [.z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (1, [.z2, .z2, .z2, .z0, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (2, [.z1, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0], .z2),
  (1, [.z2, .z2, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2), (2, [.z1, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (9, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z0, .z2, .z0, .z0], .z1), (9, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z0, .z0, .z0], .z1),
  (10, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z0, .z2], .z1), (10, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z2, .z0], .z1), (11, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z1, .z0], .z1), (11, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z0, .z0], .z1),
  (12, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z0, .z0, .z1], .z1), (12, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z0], .z1), (1, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z2, .z0, .z1, .z0], .z1), (1, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z2, .z0, .z1], .z1),
  (2, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z2, .z0], .z1), (2, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z2], .z1), (3, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z1, .z2, .z0, .z0], .z1), (3, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z1, .z2], .z1),
  (4, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z1, .z0, .z0], .z1), (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z2, .z1], .z1), (9, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0, .z0, .z0], .z2), (9, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z0, .z2, .z0, .z0], .z2),
  (10, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z0, .z0, .z2, .z0], .z2), (10, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z0, .z0, .z2], .z2), (11, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z0, .z0, .z0], .z2), (11, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z0, .z0, .z1, .z0], .z2),
  (12, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z0, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z0, .z0, .z1], .z2), (1, [.z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z1, .z0], .z2), (1, [.z0, .z0, .z1, .z2, .z0, .z0, .z1, .z1, .z1, .z0, .z1], .z2),
  (2, [.z0, .z1, .z0, .z0, .z2, .z1, .z0, .z1, .z0, .z1, .z1], .z2), (2, [.z0, .z0, .z1, .z0, .z2, .z0, .z1, .z0, .z1, .z1, .z1], .z2), (3, [.z2, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z2, .z2, .z0], .z2), (3, [.z1, .z0, .z0, .z0, .z1, .z2, .z0, .z2, .z0, .z2, .z2], .z2),
  (4, [.z2, .z2, .z2, .z1, .z0, .z0, .z2, .z2, .z2, .z0, .z2], .z2), (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z2, .z0, .z2, .z2, .z2], .z2), (3, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z1, .z2, .z2, .z0], .z1), (4, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z1, .z0, .z2], .z1),
  (3, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z2, .z0, .z1, .z2], .z1), (4, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z0, .z2, .z2, .z1], .z1), (1, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z2, .z1, .z1, .z0], .z1), (2, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z0, .z2, .z1], .z1),
  (1, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z1, .z2, .z0, .z1], .z1), (2, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z1, .z2], .z1), (11, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z2, .z0, .z2], .z1),
  (11, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z2, .z0], .z1), (12, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z2, .z0, .z2], .z1), (9, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z1, .z1, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0, .z1, .z1], .z1),
  (9, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z1, .z1, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1], .z1), (2, [.z2, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z2, .z1, .z1], .z2), (1, [.z1, .z0, .z0, .z0, .z1, .z0, .z0, .z1, .z1, .z2, .z2], .z2),
  (4, [.z0, .z1, .z0, .z0, .z0, .z1, .z0, .z1, .z2, .z1, .z2], .z2), (3, [.z0, .z0, .z1, .z0, .z0, .z0, .z1, .z2, .z1, .z2, .z1], .z2), (10, [.z0, .z0, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z1, .z1], .z2), (9, [.z0, .z0, .z0, .z0, .z2, .z0, .z0, .z1, .z1, .z0, .z0], .z2),
  (12, [.z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z2, .z0, .z2], .z2), (11, [.z0, .z0, .z0, .z0, .z0, .z0, .z2, .z2, .z0, .z2, .z0], .z2), (13, [.z1, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (14, [.z1, .z0, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2),
  (15, [.z2, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (16, [.z2, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (13, [.z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z1, .z1], .z2), (15, [.z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z0, .z1], .z2),
  (14, [.z0, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z1], .z2), (16, [.z0, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z0], .z2), (13, [.z1, .z1, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (14, [.z1, .z1, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (15, [.z2, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (16, [.z2, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (13, [.z0, .z2, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z0, .z0], .z2), (15, [.z0, .z2, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z2, .z0], .z2),
  (14, [.z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (16, [.z0, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (14, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z0, .z2, .z2, .z2], .z2), (13, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z0, .z2, .z2], .z2),
  (16, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z0, .z2], .z2), (15, [.z0, .z2, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z0], .z2), (15, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2), (13, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z0, .z1, .z0, .z1], .z2),
  (16, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (14, [.z0, .z1, .z1, .z2, .z2, .z0, .z0, .z1, .z0, .z1, .z0], .z2), (14, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z1, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z1, .z0, .z0], .z2),
  (16, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z1, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z1], .z2), (15, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z2), (13, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z2, .z0, .z2, .z0], .z2),
  (16, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (14, [.z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z2, .z0, .z2], .z2), (1, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (1, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2),
  (2, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (2, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (3, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (3, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (4, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (4, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (9, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0], .z2), (9, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z2, .z0, .z0, .z0], .z2),
  (10, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z2], .z2), (10, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z0, .z2, .z0], .z2), (11, [.z2, .z0, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z1, .z0], .z2), (11, [.z1, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0, .z0], .z2),
  (12, [.z2, .z2, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z0, .z1], .z2), (12, [.z1, .z0, .z1, .z0, .z0, .z0, .z0, .z0, .z1, .z0, .z0], .z2), (3, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z2], .z2), (4, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z2], .z2),
  (3, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z2, .z1, .z1], .z2), (4, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z2, .z1, .z1], .z2), (1, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z1, .z2, .z1], .z2), (2, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z1, .z2, .z1], .z2),
  (1, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z1, .z2], .z2), (2, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z1, .z2], .z2), (11, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z2], .z2), (12, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z2], .z2),
  (11, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z0, .z0], .z2), (12, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z0, .z0], .z2), (9, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z1], .z2), (10, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z1], .z2),
  (9, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z1, .z0], .z2), (10, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z1, .z0], .z2), (15, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z2], .z1), (16, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z2], .z1),
  (13, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z2, .z1, .z1], .z1), (14, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z2, .z1, .z1], .z1), (14, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z1], .z1), (16, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z1, .z2, .z0], .z1),
  (13, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z1, .z2], .z1), (15, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2], .z1), (15, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z2], .z1), (16, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z2], .z1),
  (13, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z0, .z0], .z1), (14, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z2, .z2, .z0, .z0], .z1), (14, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z1], .z1), (16, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z0], .z1),
  (13, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0], .z1), (15, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0], .z1), (4, [.z2, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z0, .z2], .z1), (3, [.z2, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z2, .z0], .z1),
  (4, [.z1, .z2, .z2, .z2, .z0, .z1, .z1, .z0, .z2, .z1, .z1], .z1), (3, [.z1, .z2, .z2, .z2, .z0, .z1, .z1, .z2, .z0, .z1, .z1], .z1), (2, [.z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2, .z1], .z1), (1, [.z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z1, .z2, .z0], .z1),
  (2, [.z0, .z1, .z2, .z1, .z1, .z2, .z0, .z0, .z2, .z1, .z2], .z1), (1, [.z0, .z1, .z2, .z1, .z1, .z2, .z0, .z1, .z2, .z0, .z2], .z1), (12, [.z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z0], .z1), (11, [.z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0, .z1], .z1),
  (12, [.z0, .z0, .z0, .z1, .z0, .z2, .z2, .z1, .z0, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z1, .z0, .z2, .z2, .z0, .z1, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z2, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z0, .z0, .z2], .z1),
  (10, [.z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z0, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z2, .z1, .z0, .z0, .z0, .z2, .z0], .z1), (16, [.z2, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z0, .z2], .z2), (15, [.z2, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z2, .z0], .z2),
  (14, [.z1, .z2, .z2, .z2, .z0, .z1, .z1, .z0, .z2, .z1, .z1], .z2), (13, [.z1, .z2, .z2, .z2, .z0, .z1, .z1, .z2, .z0, .z1, .z1], .z2), (16, [.z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2, .z0], .z2), (14, [.z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2, .z0], .z2),
  (15, [.z0, .z1, .z2, .z1, .z1, .z2, .z0, .z0, .z2, .z0, .z2], .z2), (13, [.z0, .z1, .z2, .z1, .z1, .z2, .z0, .z0, .z2, .z0, .z2], .z2), (16, [.z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z0], .z2), (15, [.z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z0, .z1], .z2),
  (14, [.z0, .z0, .z0, .z1, .z0, .z2, .z2, .z1, .z0, .z0, .z0], .z2), (13, [.z0, .z0, .z0, .z1, .z0, .z2, .z2, .z0, .z1, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z2), (14, [.z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z2),
  (15, [.z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z2), (13, [.z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z2), (2, [.z1, .z2, .z1, .z0, .z1, .z2, .z1, .z1, .z1, .z1, .z0], .z1), (2, [.z1, .z1, .z2, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z1], .z1),
  (1, [.z2, .z1, .z0, .z1, .z0, .z2, .z1, .z1, .z0, .z1, .z1], .z1), (1, [.z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z1, .z1, .z1], .z1), (4, [.z2, .z1, .z2, .z2, .z1, .z0, .z1, .z2, .z2, .z2, .z0], .z1), (4, [.z1, .z2, .z0, .z1, .z2, .z0, .z1, .z2, .z0, .z2, .z2], .z1),
  (3, [.z2, .z2, .z1, .z2, .z1, .z1, .z0, .z2, .z2, .z0, .z2], .z1), (3, [.z1, .z0, .z2, .z1, .z2, .z1, .z0, .z0, .z2, .z2, .z2], .z1), (10, [.z0, .z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z0, .z0], .z1), (10, [.z0, .z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z0], .z1),
  (9, [.z0, .z0, .z0, .z2, .z0, .z1, .z2, .z0, .z0, .z2, .z0], .z1), (9, [.z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0, .z0, .z0, .z2], .z1), (12, [.z0, .z0, .z0, .z1, .z2, .z0, .z2, .z1, .z0, .z0, .z0], .z1), (12, [.z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z1, .z0], .z1),
  (11, [.z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z0, .z0], .z1), (11, [.z0, .z0, .z0, .z2, .z1, .z2, .z0, .z0, .z0, .z0, .z1], .z1), (11, [.z0, .z0, .z0, .z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0], .z2),
  (11, [.z0, .z0, .z0, .z1, .z0, .z2, .z1, .z0, .z0, .z1, .z1], .z2), (12, [.z0, .z0, .z0, .z1, .z0, .z1, .z2, .z0, .z0, .z1, .z1], .z2), (9, [.z0, .z0, .z0, .z2, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z1, .z2, .z0, .z1, .z2, .z0, .z2, .z0], .z2),
  (9, [.z0, .z0, .z0, .z2, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (10, [.z0, .z0, .z0, .z1, .z2, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (3, [.z2, .z1, .z2, .z0, .z2, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (4, [.z2, .z2, .z1, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2], .z2),
  (3, [.z1, .z2, .z0, .z2, .z0, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (4, [.z1, .z0, .z2, .z2, .z0, .z2, .z1, .z0, .z2, .z0, .z2], .z2), (1, [.z1, .z2, .z1, .z1, .z2, .z0, .z2, .z1, .z1, .z0, .z0], .z2), (2, [.z2, .z1, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z1, .z1], .z2),
  (1, [.z1, .z1, .z2, .z1, .z2, .z2, .z0, .z1, .z1, .z0, .z0], .z2), (2, [.z2, .z0, .z1, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1], .z2), (3, [.z2, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z0, .z0], .z2), (4, [.z2, .z1, .z1, .z0, .z2, .z1, .z1, .z1, .z1, .z0, .z0], .z2),
  (3, [.z1, .z2, .z2, .z2, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z2), (4, [.z1, .z2, .z2, .z2, .z0, .z1, .z1, .z0, .z0, .z1, .z1], .z2), (1, [.z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2, .z0], .z2), (2, [.z0, .z2, .z1, .z1, .z1, .z0, .z2, .z2, .z0, .z2, .z0], .z2),
  (1, [.z0, .z1, .z2, .z1, .z1, .z2, .z0, .z0, .z2, .z0, .z2], .z2), (2, [.z0, .z1, .z2, .z1, .z1, .z2, .z0, .z0, .z2, .z0, .z2], .z2), (11, [.z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1], .z2), (12, [.z0, .z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1], .z2),
  (11, [.z0, .z0, .z0, .z1, .z0, .z2, .z2, .z1, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z1, .z0, .z2, .z2, .z1, .z1, .z0, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z0, .z1, .z0, .z2, .z0, .z2], .z2),
  (9, [.z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2, .z0], .z2), (3, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z0], .z2), (4, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z2], .z2),
  (3, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z0, .z1, .z1], .z2), (4, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z0, .z2, .z1, .z1], .z2), (1, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z1, .z2, .z0], .z2), (2, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z1], .z2),
  (1, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2], .z2), (2, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z1, .z2], .z2), (11, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z2), (12, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z2),
  (11, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z2), (12, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z2), (9, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z0], .z2), (10, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z1], .z2),
  (9, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0], .z2), (10, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0], .z2), (4, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z2, .z0], .z1), (3, [.z2, .z1, .z1, .z0, .z1, .z1, .z1, .z1, .z1, .z0, .z2], .z1),
  (4, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z2, .z0, .z1, .z1], .z1), (3, [.z1, .z2, .z2, .z1, .z0, .z1, .z1, .z0, .z2, .z1, .z1], .z1), (2, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z1, .z2, .z0], .z1), (1, [.z0, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2, .z1], .z1),
  (2, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z1, .z2, .z0, .z2], .z1), (1, [.z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0, .z2, .z1, .z2], .z1), (12, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z2, .z0], .z1), (11, [.z1, .z0, .z0, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z2], .z1),
  (12, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z2, .z0, .z0, .z0], .z1), (11, [.z2, .z2, .z2, .z2, .z0, .z2, .z2, .z0, .z2, .z0, .z0], .z1), (10, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z1, .z0, .z0], .z1), (9, [.z0, .z0, .z1, .z2, .z2, .z0, .z2, .z0, .z0, .z0, .z1], .z1),
  (10, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z1, .z0, .z0, .z0], .z1), (9, [.z0, .z1, .z0, .z2, .z2, .z2, .z0, .z0, .z0, .z1, .z0], .z1), (2, [.z1, .z2, .z1, .z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0], .z2), (2, [.z1, .z1, .z2, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0], .z2),
  (1, [.z2, .z1, .z0, .z1, .z0, .z2, .z1, .z0, .z0, .z1, .z1], .z2), (1, [.z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z0, .z1, .z1], .z2), (4, [.z2, .z1, .z2, .z2, .z1, .z0, .z1, .z2, .z0, .z2, .z0], .z2), (4, [.z1, .z2, .z0, .z1, .z2, .z0, .z1, .z2, .z0, .z2, .z0], .z2),
  (3, [.z2, .z2, .z1, .z2, .z1, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (3, [.z1, .z0, .z2, .z1, .z2, .z1, .z0, .z0, .z2, .z0, .z2], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (10, [.z0, .z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2], .z2),
  (9, [.z0, .z0, .z0, .z2, .z0, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (9, [.z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0, .z2, .z0, .z2], .z2), (12, [.z0, .z0, .z0, .z1, .z2, .z0, .z2, .z1, .z1, .z0, .z0], .z2), (12, [.z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z1, .z1], .z2),
  (11, [.z0, .z0, .z0, .z1, .z2, .z2, .z0, .z1, .z1, .z0, .z0], .z2), (11, [.z0, .z0, .z0, .z2, .z1, .z2, .z0, .z0, .z0, .z1, .z1], .z2), (15, [.z1, .z2, .z1, .z0, .z1, .z2, .z1, .z1, .z1, .z0, .z0], .z2), (16, [.z1, .z1, .z2, .z0, .z1, .z1, .z2, .z1, .z1, .z0, .z0], .z2),
  (13, [.z2, .z1, .z0, .z1, .z0, .z2, .z1, .z0, .z0, .z1, .z1], .z2), (14, [.z2, .z0, .z1, .z1, .z0, .z1, .z2, .z0, .z0, .z1, .z1], .z2), (14, [.z2, .z1, .z2, .z2, .z1, .z0, .z1, .z2, .z2, .z2, .z0], .z2), (16, [.z1, .z2, .z0, .z1, .z2, .z0, .z1, .z2, .z0, .z2, .z2], .z2),
  (13, [.z2, .z2, .z1, .z2, .z1, .z1, .z0, .z2, .z2, .z0, .z2], .z2), (15, [.z1, .z0, .z2, .z1, .z2, .z1, .z0, .z0, .z2, .z2, .z2], .z2), (15, [.z0, .z0, .z0, .z0, .z2, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (16, [.z0, .z0, .z0, .z0, .z2, .z2, .z1, .z0, .z2, .z0, .z2], .z2),
  (13, [.z0, .z0, .z0, .z2, .z0, .z1, .z2, .z2, .z0, .z2, .z0], .z2), (14, [.z0, .z0, .z0, .z2, .z0, .z2, .z1, .z0, .z2, .z0, .z2], .z2), (14, [.z0, .z0, .z0, .z1, .z2, .z0, .z2, .z1, .z0, .z0, .z0], .z2), (16, [.z0, .z0, .z0, .z2, .z1, .z0, .z2, .z0, .z0, .z1, .z0], .z2),
  (13, [.z0, .z0, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z0, .z0], .z2), (15, [.z0, .z0, .z0, .z2, .z1, .z2, .z0, .z0, .z0, .z0, .z1], .z2), (6, [.z2, .z1, .z0, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (6, [.z2, .z0, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2),
  (5, [.z1, .z2, .z1, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (5, [.z1, .z1, .z2, .z2, .z2, .z0, .z0, .z1, .z1, .z1, .z1], .z2), (8, [.z2, .z2, .z1, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (8, [.z1, .z0, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2),
  (7, [.z2, .z1, .z2, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (7, [.z1, .z2, .z0, .z0, .z0, .z2, .z2, .z2, .z2, .z2, .z2], .z2), (6, [.z2, .z0, .z2, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (6, [.z2, .z2, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2),
  (5, [.z1, .z1, .z0, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (5, [.z1, .z0, .z1, .z1, .z1, .z0, .z0, .z0, .z0, .z0, .z0], .z2), (8, [.z2, .z0, .z2, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (8, [.z1, .z1, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2),
  (7, [.z2, .z2, .z0, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2), (7, [.z1, .z0, .z1, .z0, .z0, .z1, .z1, .z0, .z0, .z0, .z0], .z2)
]

theorem del_apex_in_M3 : InM3 G_del_apex :=
  inM3_of_sparse_cert G_del_apex bTrits_del_apex (by decide) cert_del_apex
    (by decide) (by decide) (by intro v; fin_cases v <;> decide)

/-! ### 7. Main Summary Theorem: `M(K_{1,2,2,2})` is the Certified Seventh Excluded Minor of `ℳ₃` -/

theorem k1222_seventh_excluded_minor_of_M3 :
    (¬ InM3Tilde G_K1222) ∧
    (¬ InM3 G_K1222) ∧
    InM3 G_con_apex ∧
    InM3 G_con_oct ∧
    InM3 G_del_oct ∧
    InM3 G_del_apex :=
  ⟨k1222_not_in_M3Tilde, k1222_not_in_M3,
   con_apex_in_M3, con_oct_in_M3, del_oct_in_M3, del_apex_in_M3⟩

end M3SeventhExcludedMinor

#print axioms M3SeventhExcludedMinor.k1222_not_in_M3Tilde
#print axioms M3SeventhExcludedMinor.k1222_not_in_M3
#print axioms M3SeventhExcludedMinor.k1222_edges_two_orbits
#print axioms M3SeventhExcludedMinor.con_apex_in_M3
#print axioms M3SeventhExcludedMinor.con_oct_in_M3
#print axioms M3SeventhExcludedMinor.del_oct_in_M3
#print axioms M3SeventhExcludedMinor.del_apex_in_M3
#print axioms M3SeventhExcludedMinor.k1222_seventh_excluded_minor_of_M3

#check M3SeventhExcludedMinor.k1222_not_in_M3Tilde
#check M3SeventhExcludedMinor.k1222_not_in_M3
#check M3SeventhExcludedMinor.k1222_edges_two_orbits
#check M3SeventhExcludedMinor.con_apex_in_M3
#check M3SeventhExcludedMinor.con_oct_in_M3
#check M3SeventhExcludedMinor.del_oct_in_M3
#check M3SeventhExcludedMinor.del_apex_in_M3
#check M3SeventhExcludedMinor.k1222_seventh_excluded_minor_of_M3
