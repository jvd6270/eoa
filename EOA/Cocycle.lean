import EOA.Drift
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite words on a vector bundle

The fibres may depend on the base point. Nothing here requires a frame on the
whole manifold. A choice of length is explicit so that a norm on the chart
model cannot accidentally substitute for the Riemannian metric.
-/

noncomputable section
open MeasureTheory

namespace EOA

variable {ι M : Type*} {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]

/-- Only the radial properties of a norm are needed for normalization. -/
structure Length (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] where
  len : ∀ x, V x → ℝ
  zero : ∀ x, len x 0 = 0
  pos : ∀ x v, v ≠ 0 → 0 < len x v
  scale : ∀ x v (r : ℝ), 0 < r → len x (r • v) = r * len x v

/-- A point on the unit sphere bundle, with its base point retained. -/
structure UnitVector (L : Length V) where
  x : M
  v : V x
  unit : L.len x v = 1

/-- One invertible linear map above each generator at each point. -/
structure Walk (ι : Type*) (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] where
  step : ι → M → M
  A : ∀ i x, V x ≃ₗ[ℝ] V (step i x)

namespace Walk

variable (F : Walk ι V)

/-- Letters act from left to right. -/
abbrev endpoint (w : List ι) (x : M) : M := w.foldl (fun y i => F.step i y) x

def transport : (w : List ι) → (x : M) → V x ≃ₗ[ℝ] V (F.endpoint w x)
  | [], x => LinearEquiv.refl ℝ (V x)
  | i :: w, x => (F.A i x).trans (transport w (F.step i x))

/-- The covector moves to the forward image of the point. -/
def dual : Walk ι (fun x => Module.Dual ℝ (V x)) where
  step := F.step
  A i x := (F.A i x).symm.dualMap

theorem dual_transport (w : List ι) (x : M) :
    F.dual.transport w x = (F.transport w x).symm.dualMap := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [transport, transport, ih]
    rfl

theorem pairing (w : List ι) (x : M) (q : Module.Dual ℝ (V x)) (v : V x) :
    F.dual.transport w x q (F.transport w x v) = q v := by
  rw [dual_transport]
  change q ((F.transport w x).symm (F.transport w x v)) = q v
  rw [LinearEquiv.symm_apply_apply]

variable (L : Length V)

theorem unit_ne (z : UnitVector L) : z.v ≠ 0 := by
  intro hz
  have := z.unit
  rw [hz, L.zero] at this
  exact zero_ne_one this

theorem step_pos (i : ι) (z : UnitVector L) :
    0 < L.len (F.step i z.x) (F.A i z.x z.v) :=
  L.pos _ _ ((map_ne_zero_iff _ (F.A i z.x).injective).mpr (unit_ne L z))

def lift (i : ι) (z : UnitVector L) : UnitVector L where
  x := F.step i z.x
  v := (L.len _ (F.A i z.x z.v))⁻¹ • F.A i z.x z.v
  unit := by
    rw [L.scale _ _ _ (inv_pos.mpr (F.step_pos L i z)), inv_mul_cancel₀ (F.step_pos L i z).ne']

def logGain (i : ι) (z : UnitVector L) : ℝ :=
  Real.log (L.len _ (F.A i z.x z.v))

def logWord (w : List ι) (z : UnitVector L) : ℝ :=
  Real.log (L.len _ (F.transport w z.x z.v))

@[simp] theorem logWord_nil (z : UnitVector L) : F.logWord L [] z = 0 := by
  change Real.log (L.len z.x z.v) = 0
  rw [z.unit, Real.log_one]

/-- Normalizing after the first letter removes exactly its logarithmic gain. -/
theorem logWord_cons (i : ι) (w : List ι) (z : UnitVector L) :
    F.logWord L (i :: w) z = F.logGain L i z + F.logWord L w (F.lift L i z) := by
  let a := F.A i z.x z.v
  let B := F.transport w (F.step i z.x)
  have ha : 0 < L.len _ a := F.step_pos L i z
  have hb : 0 < L.len _ (B a) := L.pos _ _ <|
    (map_ne_zero_iff _ B.injective).mpr <|
      (map_ne_zero_iff _ (F.A i z.x).injective).mpr (unit_ne L z)
  change Real.log (L.len _ (B a)) =
    Real.log (L.len _ a) + Real.log (L.len _ (B ((L.len _ a)⁻¹ • a)))
  rw [map_smul, L.scale _ _ _ (inv_pos.mpr ha), Real.log_mul (inv_ne_zero ha.ne') hb.ne',
    Real.log_inv, ← add_assoc, add_neg_cancel, zero_add]

variable [Fintype ι]

def drift (z : UnitVector L) : ℝ :=
  (∑ i, F.logGain L i z) / (Fintype.card ι : ℝ)

def expected (n : ℕ) (z : UnitVector L) : ℝ :=
  (∑ w : Fin n → ι, F.logWord L (List.ofFn w) z) / (Fintype.card ι : ℝ) ^ n

/-- The same block and lower bound must work in every fibre and direction. -/
def Expands : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, c ≤ F.expected L n z

variable [Nonempty ι]

theorem expected_eq_total (n : ℕ) (z : UnitVector L) :
    F.expected L n z = totalDrift (F.lift L) (F.drift L) n z := by
  induction n generalizing z with
  | zero => simp [expected]
  | succ n ih =>
    rw [totalDrift_succ, oneStep]
    simp_rw [← ih]
    unfold expected drift
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      logWord_cons, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [← Finset.mul_sum, ← Finset.sum_div, pow_succ]
    have hm : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem expands_iff_uniform : F.Expands L ↔ UniformDrift (F.lift L) (F.drift L) := by
  simp only [Expands, UniformDrift, expected_eq_total]

/-- Compactness and continuity are properties of the chosen bundle topology. -/
theorem expands_iff_stationary [TopologicalSpace (UnitVector L)] [T2Space (UnitVector L)]
    [CompactSpace (UnitVector L)]
    [MeasurableSpace (UnitVector L)] [BorelSpace (UnitVector L)]
    (hT : ∀ i, Continuous (F.lift L i)) (hg : Continuous (F.drift L)) :
    F.Expands L ↔ ∀ μ : Measure (UnitVector L), IsProbabilityMeasure μ →
      Stationary (F.lift L) μ → 0 < ∫ z, F.drift L z ∂μ :=
  (F.expands_iff_uniform L).trans (uniformDrift_iff hT hg)

end Walk
end EOA
