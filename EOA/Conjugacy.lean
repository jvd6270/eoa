import EOA.Cocycle

/-!
# Fibrewise conjugacy and expansion

Equality in the total space records both the final base point and the vector
over that point. This lets two walks use different representations of their
fibres without requiring their endpoint formulas to agree by definition.
-/

namespace EOA.Walk

variable {ι M : Type*} {V : M → Type*} {W : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  (F : Walk ι V) (G : Walk ι W) (L : Length V) (K : Length W)
  (e : ∀ x, V x ≃ₗ[ℝ] W x)
  (hA : ∀ i x v, (⟨F.step i x, e (F.step i x) (F.A i x v)⟩ : Σ y, W y) =
    ⟨G.step i x, G.A i x (e x v)⟩)
  (hL : ∀ x v, K.len x (e x v) = L.len x v)

include hA

/-- Intertwining each generator intertwines transport by any finite word. -/
theorem transport_of_conjugacy (w : List ι) (x : M) (v : V x) :
    (⟨F.endpoint w x, e (F.endpoint w x) (F.transport w x v)⟩ : Σ y, W y) =
      ⟨G.endpoint w x, G.transport w x (e x v)⟩ := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    exact (ih (F.step i x) (F.A i x v)).trans
      (congrArg (fun p : Σ y, W y =>
        (⟨G.endpoint w p.1, G.transport w p.1 p.2⟩ : Σ y, W y)) (hA i x v))

include hL

/-- A length-preserving conjugacy preserves the exact gain of each word. -/
theorem logWord_of_conjugacy (w : List ι) (x : M) (v : V x) (hv : L.len x v = 1) :
    F.logWord L w ⟨x, v, hv⟩ =
      G.logWord K w ⟨x, e x v, (hL x v).trans hv⟩ := by
  have hl := congrArg (fun p : Σ y, W y => K.len p.1 p.2)
    (F.transport_of_conjugacy G e hA w x v)
  exact congrArg Real.log ((hL _ (F.transport w x v)).symm.trans hl)

variable [Fintype ι]

theorem expected_of_conjugacy (n : ℕ) (x : M) (v : V x) (hv : L.len x v = 1) :
    F.expected L n ⟨x, v, hv⟩ =
      G.expected K n ⟨x, e x v, (hL x v).trans hv⟩ := by
  unfold expected
  exact congrArg (fun a : ℝ => a / (Fintype.card ι : ℝ) ^ n)
    (Finset.sum_congr rfl fun w _ => F.logWord_of_conjugacy G L K e hA hL (List.ofFn w) x v hv)

/-- The same block length and margin work on both sides of the conjugacy. -/
theorem expands_iff_of_conjugacy : F.Expands L ↔ G.Expands K := by
  constructor
  · rintro ⟨n, hn, c, hc, hb⟩
    refine ⟨n, hn, c, hc, ?_⟩
    rintro ⟨x, u, hu⟩
    obtain ⟨v, rfl⟩ := (e x).surjective u
    have hv := (hL x v).symm.trans hu
    exact (hb ⟨x, v, hv⟩).trans_eq (F.expected_of_conjugacy G L K e hA hL n x v hv)
  · rintro ⟨n, hn, c, hc, hb⟩
    refine ⟨n, hn, c, hc, ?_⟩
    rintro ⟨x, v, hv⟩
    exact (hb ⟨x, e x v, (hL x v).trans hv⟩).trans_eq
      (F.expected_of_conjugacy G L K e hA hL n x v hv).symm

end EOA.Walk
