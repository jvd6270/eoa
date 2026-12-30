import EOA.Cocycle
import Mathlib.Tactic.Linarith

/-!
# Changing the length on a vector bundle

A uniform block gain grows linearly under repetition. In contrast, changing
the length affects a whole word by at most the two endpoint errors. The
argument works for both the tangent walk and its forward dual.
-/

noncomputable section

namespace EOA

variable {ι Z : Type*} [Fintype ι] [Nonempty ι]

private theorem average_add_lower {a b : ι → ℝ} {c : ℝ}
    (h : ∀ i, a i + c ≤ b i) :
    (∑ i, a i) / (Fintype.card ι : ℝ) + c ≤ (∑ i, b i) / (Fintype.card ι : ℝ) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [le_div_iff₀ hcard, add_mul, div_mul_cancel₀ _ hcard.ne', mul_comm c]
  exact hs

/-- A uniform lower bound for a suffix can be added after any prefix. -/
theorem totalDrift_add_lower {T : ι → Z → Z} {g : Z → ℝ} {n : ℕ} {c : ℝ}
    (h : ∀ z, c ≤ totalDrift T g n z) (k : ℕ) (z : Z) :
    totalDrift T g k z + c ≤ totalDrift T g (k + n) z := by
  induction k generalizing z with
  | zero => simpa only [zero_add, totalDrift_zero] using h z
  | succ k ih =>
    rw [Nat.succ_add, totalDrift_succ, totalDrift_succ, add_assoc]
    exact add_le_add le_rfl (average_add_lower (fun i => ih (T i z)))

/-- Repeat a good block with the same margin at every new initial state. -/
theorem totalDrift_mul_lower {T : ι → Z → Z} {g : Z → ℝ} {n : ℕ} {c : ℝ}
    (h : ∀ z, c ≤ totalDrift T g n z) (j : ℕ) (z : Z) :
    (j : ℝ) * c ≤ totalDrift T g (j * n) z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add ih le_rfl).trans (totalDrift_add_lower h (j * n) z)

variable {M : Type*} {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]

/-- One comparison constant suffices for all fibres and both inequalities. -/
def Length.Comparable (L K : Length V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x v, L.len x v ≤ C * K.len x v ∧ K.len x v ≤ C * L.len x v

namespace Walk

variable (F : Walk ι V) {L K : Length V} {C : ℝ}

/-- Represent the same oriented direction with unit length for `L`. -/
def renorm (L : Length V) (z : UnitVector K) : UnitVector L where
  x := z.x
  v := (L.len z.x z.v)⁻¹ • z.v
  unit := by
    have hp := L.pos _ _ (unit_ne K z)
    rw [L.scale _ _ _ (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

omit [Fintype ι] [Nonempty ι] in
/-- The loss from the initial and final lengths is independent of word length. -/
theorem logWord_metric_bound (hC : 0 < C)
    (h : ∀ x v, L.len x v ≤ C * K.len x v ∧ K.len x v ≤ C * L.len x v)
    (w : List ι) (z : UnitVector K) :
    F.logWord L w (renorm L z) - 2 * Real.log C ≤ F.logWord K w z := by
  let A := F.transport w z.x
  have hp := L.pos _ _ (unit_ne K z)
  have hv : A z.v ≠ 0 := (map_ne_zero_iff _ A.injective).mpr (unit_ne K z)
  have hL := L.pos _ _ hv
  have hK := K.pos _ _ hv
  have h₀ := Real.log_le_log (K.pos _ _ (unit_ne K z)) (h z.x z.v).2
  rw [z.unit, Real.log_one, Real.log_mul hC.ne' hp.ne'] at h₀
  have h₁ := Real.log_le_log hL (h _ (A z.v)).1
  rw [Real.log_mul hC.ne' hK.ne'] at h₁
  change Real.log (L.len _ (A ((L.len z.x z.v)⁻¹ • z.v))) - 2 * Real.log C ≤
    Real.log (K.len _ (A z.v))
  rw [map_smul, L.scale _ _ _ (inv_pos.mpr hp), Real.log_mul (inv_ne_zero hp.ne') hL.ne',
    Real.log_inv]
  linarith

theorem expected_metric_bound (hC : 0 < C)
    (h : ∀ x v, L.len x v ≤ C * K.len x v ∧ K.len x v ≤ C * L.len x v)
    (n : ℕ) (z : UnitVector K) :
    F.expected L n (renorm L z) - 2 * Real.log C ≤ F.expected K n z := by
  have ha := average_add_lower (ι := Fin n → ι) (c := -(2 * Real.log C))
    (a := fun w => F.logWord L (List.ofFn w) (renorm L z))
    (b := fun w => F.logWord K (List.ofFn w) z)
    (fun w => F.logWord_metric_bound hC h (List.ofFn w) z)
  simpa only [expected, sub_eq_add_neg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using ha

theorem expands_of_comparable (h : L.Comparable K) (he : F.Expands L) : F.Expands K := by
  obtain ⟨C, hC, hlen⟩ := h
  obtain ⟨n, hn, c, hc, hblock⟩ := (F.expands_iff_uniform L).mp he
  obtain ⟨j, hj⟩ := exists_nat_gt (max 0 (2 * Real.log C / c))
  have hjpos : 0 < j := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hj)
  have hgain := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hj)
  refine ⟨j * n, Nat.mul_pos hjpos hn, (j : ℝ) * c - 2 * Real.log C,
    sub_pos.mpr hgain, fun z => ?_⟩
  apply le_trans _ (F.expected_metric_bound hC hlen (j * n) z)
  rw [F.expected_eq_total]
  exact sub_le_sub (totalDrift_mul_lower hblock j (renorm L z)) le_rfl

/-- Uniform expansion depends only on the uniform equivalence class of the lengths. -/
theorem expands_iff_of_comparable (h : L.Comparable K) : F.Expands L ↔ F.Expands K := by
  refine ⟨F.expands_of_comparable h, F.expands_of_comparable ?_⟩
  obtain ⟨C, hC, hlen⟩ := h
  exact ⟨C, hC, fun x v => (hlen x v).symm⟩

end Walk
end EOA
