import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three quantitatively independent secant directions (`lem:directions`)

Torus paper L1111–1140. The Euclidean three-space is `Fin 3 → ℝ` with the dot product `⬝ᵥ`
(it stands for `sl₂(ℝ)` with the Frobenius inner product, in an orthonormal basis). Lengths are
written through squares, `|v|² = v ⬝ᵥ v`, and `secantDir p q = (q - p)/|q - p|`.

* `card_le_of_grid` (planar packing): two real coordinates bounded by `R`, with
  `(Δf)² + (Δg)² ≥ 2 s²` between distinct points, allow at most `(2R/s + 2)²` points
  (distinct points lie in distinct grid squares of side `s`).
* `card_le_of_coords` (projection): if coordinates `⟨·, a⟩, ⟨·, b⟩` with `|a|, |b| ≤ 1` satisfy
  `|y|² ≤ 8 (⟨y,a⟩² + ⟨y,b⟩²)` on every secant `y`, then a `σ`-separated subset of a ball of
  radius `ρ` has at most `64 (1 + ρ/σ)²` points.
* `exists_three_secants` (`lem:directions`): with more than `64 (1 + ρ/σ)²` points, three unit
  secants have `|det| ≥ 1/4`.
* `exists_three_secants_euclidean`: the same statement in `EuclideanSpace ℝ (Fin 3)`, with
  `closedBall`, `dist` and `‖q - p‖⁻¹ • (q - p)`.

The greedy choice of the paper is run as follows. `u₁` is any unit secant. If every unit secant
`u` has `⟨u, u₁⟩² > 3/4` (distance `< 1/2` from the line `ℝ u₁`), the coordinate `⟨·, u₁⟩` alone
packs `Q`. Otherwise some `u₂` has distance `≥ 1/2` from `ℝ u₁`, so `n = u₁ × u₂` has
`|n| ≥ 1/2`. If every unit secant `u` had `|det (u₁, u₂, u)| = |⟨u, n⟩| < 1/4`, every secant
would lie within `1/2` of the plane `n^⊥`; the coordinates `⟨·, u₁⟩, ⟨·, n × u₁⟩` on that plane
(Gram identity `triple_sq_eq_gram`) then pack `Q`, contradicting the count. The orthogonal
components of `u₁, u₂, u₃` have lengths `≥ 1, 1/2, 1/2`, as in the paper.
-/

namespace TorusEoA

open Matrix

lemma dot3_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [vec3_dotProduct]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Gram identity in `ℝ³`: the squared triple product is the Gram determinant. -/
lemma triple_sq_eq_gram (y n u : Fin 3 → ℝ) :
    (y ⬝ᵥ n ⨯₃ u) ^ 2 = (y ⬝ᵥ y) * (n ⬝ᵥ n) * (u ⬝ᵥ u)
      + 2 * (y ⬝ᵥ n) * (n ⬝ᵥ u) * (u ⬝ᵥ y) - (y ⬝ᵥ y) * (n ⬝ᵥ u) ^ 2
      - (n ⬝ᵥ n) * (y ⬝ᵥ u) ^ 2 - (u ⬝ᵥ u) * (y ⬝ᵥ n) ^ 2 := by
  simp only [cross_apply, vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Cauchy–Schwarz in `ℝ³` from the Lagrange identity. -/
lemma dot3_sq_le (y v : Fin 3 → ℝ) : (y ⬝ᵥ v) ^ 2 ≤ (y ⬝ᵥ y) * (v ⬝ᵥ v) := by
  have h := cross_dot_cross y v y v
  have h0 := dot3_self_nonneg (y ⨯₃ v)
  rw [dotProduct_comm v y] at h
  nlinarith

/-- The unit secant direction from `p` to `q` (Euclidean length `√((q - p) ⬝ᵥ (q - p))`). -/
noncomputable def secantDir (p q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt ((q - p) ⬝ᵥ (q - p)))⁻¹ • (q - p)

lemma secantDir_dot_sq (p q v : Fin 3 → ℝ) :
    (secantDir p q ⬝ᵥ v) ^ 2 = ((q - p) ⬝ᵥ v) ^ 2 / ((q - p) ⬝ᵥ (q - p)) := by
  rw [secantDir, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt (dot3_self_nonneg _), inv_mul_eq_div]

lemma secantDir_dot_self (p q : Fin 3 → ℝ) (h : 0 < (q - p) ⬝ᵥ (q - p)) :
    secantDir p q ⬝ᵥ secantDir p q = 1 := by
  have hs := Real.sq_sqrt h.le
  have hsp := Real.sqrt_pos.2 h
  rw [secantDir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  linarith

/-- **Planar packing by a grid.** If two real coordinates `f, g` on a finite set are bounded by
`R` and distinct points have `(Δf)² + (Δg)² ≥ 2 s²`, then distinct points lie in distinct grid
squares of side `s`, so there are at most `(2R/s + 2)²` of them. -/
lemma card_le_of_grid {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → ℝ) {R s : ℝ}
    (hR : 0 ≤ R) (hs : 0 < s) (hf : ∀ p ∈ S, |f p| ≤ R) (hg : ∀ p ∈ S, |g p| ≤ R)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * s ^ 2 ≤ (f p - f q) ^ 2 + (g p - g q) ^ 2) :
    (S.card : ℝ) ≤ (2 * R / s + 2) ^ 2 := by
  set I := Finset.Icc ⌊-R / s⌋ ⌊R / s⌋ with hI
  have hmap : ∀ p ∈ S, (⌊f p / s⌋, ⌊g p / s⌋) ∈ I ×ˢ I := by
    intro p hp
    have h1 := abs_le.1 (hf p hp)
    have h2 := abs_le.1 (hg p hp)
    simp only [Finset.mem_product, Finset.mem_Icc, hI]
    refine ⟨⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩⟩ <;>
      apply div_le_div_of_nonneg_right _ hs.le <;> linarith
  have hinj : Set.InjOn (fun p => (⌊f p / s⌋, ⌊g p / s⌋)) S := by
    intro p hp q hq hpq
    by_contra hne
    simp only [Prod.mk.injEq] at hpq
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hpq.1
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hpq.2
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1 h2
    have h := hsep p hp q hq hne
    have e1 : (f p - f q) ^ 2 < s ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
    have e2 : (g p - g q) ^ 2 < s ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_product, hI, Int.card_Icc] at hcard
  have hk : (((⌊R / s⌋ + 1 - ⌊-R / s⌋).toNat : ℕ) : ℝ) ≤ 2 * R / s + 2 := by
    have e : (((⌊R / s⌋ + 1 - ⌊-R / s⌋).toNat : ℕ) : ℝ)
        = (((⌊R / s⌋ + 1 - ⌊-R / s⌋).toNat : ℤ) : ℝ) := rfl
    rw [e, Int.toNat_eq_max, Int.cast_max]
    refine max_le ?_ (by simp; positivity)
    have h1 := Int.floor_le (R / s)
    have h2 := Int.lt_floor_add_one (-R / s)
    have h3 : -R / s = -(R / s) := neg_div _ _
    have h4 : 2 * R / s = 2 * (R / s) := mul_div_assoc _ _ _
    push_cast
    linarith
  have hnn : (0 : ℝ) ≤ (((⌊R / s⌋ + 1 - ⌊-R / s⌋).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (S.card : ℝ) ≤ (((⌊R / s⌋ + 1 - ⌊-R / s⌋).toNat * (⌊R / s⌋ + 1 - ⌊-R / s⌋).toNat : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ (2 * R / s + 2) * (2 * R / s + 2) := by
        push_cast; exact mul_le_mul hk hk hnn (by positivity)
    _ = (2 * R / s + 2) ^ 2 := (sq _).symm

/-- **Packing after projection.** Suppose two vectors `a, b` of length `≤ 1` give coordinates
that capture a fixed proportion of every secant: `|y|² ≤ 8 (⟨y,a⟩² + ⟨y,b⟩²)` for `y = q - p`.
Then a `σ`-separated finite set in the ball of radius `ρ` has at most `64 (1 + ρ/σ)²` points. -/
lemma card_le_of_coords (Q : Finset (Fin 3 → ℝ)) (c : Fin 3 → ℝ) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hσ : 0 < σ)
    (hball : ∀ p ∈ Q, (p - c) ⬝ᵥ (p - c) ≤ ρ ^ 2)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → σ ^ 2 ≤ (q - p) ⬝ᵥ (q - p))
    (a b : Fin 3 → ℝ) (ha : a ⬝ᵥ a ≤ 1) (hb : b ⬝ᵥ b ≤ 1)
    (hab : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      (q - p) ⬝ᵥ (q - p) ≤ 8 * (((q - p) ⬝ᵥ a) ^ 2 + ((q - p) ⬝ᵥ b) ^ 2)) :
    (Q.card : ℝ) ≤ 64 * (1 + ρ / σ) ^ 2 := by
  have hcoord : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 → ∀ p ∈ Q, |(p - c) ⬝ᵥ v| ≤ ρ := by
    intro v hv p hp
    apply abs_le_of_sq_le_sq _ hρ
    have h1 := dot3_sq_le (p - c) v
    have h2 := hball p hp
    have h3 := dot3_self_nonneg (p - c)
    have h4 := dot3_self_nonneg v
    nlinarith
  have hgrid := card_le_of_grid Q (fun p => (p - c) ⬝ᵥ a) (fun p => (p - c) ⬝ᵥ b) hρ
    (by positivity : (0 : ℝ) < σ / 4) (hcoord a ha) (hcoord b hb) (by
      intro p hp q hq hpq
      have e : p - c - (q - c) = p - q := by abel
      simp only [← sub_dotProduct, e]
      have h1 := hab q hq p hp (Ne.symm hpq)
      have h2 := hsep q hq p hp (Ne.symm hpq)
      nlinarith)
  calc (Q.card : ℝ) ≤ (2 * ρ / (σ / 4) + 2) ^ 2 := hgrid
    _ ≤ (8 * (1 + ρ / σ)) ^ 2 := by
        have e : 2 * ρ / (σ / 4) = 8 * (ρ / σ) := by field_simp; ring
        rw [e]
        have : 0 ≤ ρ / σ := by positivity
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 64 * (1 + ρ / σ) ^ 2 := by ring

/-- **`lem:directions`** (L1125–1137): enough separated points in a ball force three unit secant
directions spanning `ℝ³` quantitatively.

Here `ℝ³ = Fin 3 → ℝ` carries the Euclidean dot product `⬝ᵥ` (for `sl₂(ℝ)` with the Frobenius
inner product, in an orthonormal basis). If `Q` lies in the closed ball of radius `ρ` about `c`,
is `σ`-separated, and has more than `64 (1 + ρ/σ)²` points, then three ordered pairs of distinct
points of `Q` have unit secant directions `uₖ = (qₖ - pₖ)/|qₖ - pₖ|` with
`|det (u₁ u₂ u₃)| ≥ 1/4` (the `uₖ` are the columns). -/
theorem exists_three_secants (Q : Finset (Fin 3 → ℝ)) (c : Fin 3 → ℝ) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hσ : 0 < σ)
    (hball : ∀ p ∈ Q, (p - c) ⬝ᵥ (p - c) ≤ ρ ^ 2)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → σ ^ 2 ≤ (q - p) ⬝ᵥ (q - p))
    (hcard : 64 * (1 + ρ / σ) ^ 2 < Q.card) :
    ∃ p₁ ∈ Q, ∃ q₁ ∈ Q, ∃ p₂ ∈ Q, ∃ q₂ ∈ Q, ∃ p₃ ∈ Q, ∃ q₃ ∈ Q,
      p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ p₃ ≠ q₃ ∧
      1 / 4 ≤ |(Matrix.of ![secantDir p₁ q₁, secantDir p₂ q₂, secantDir p₃ q₃])ᵀ.det| := by
  have hpos : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 0 < (q - p) ⬝ᵥ (q - p) := fun p hp q hq h =>
    lt_of_lt_of_le (by positivity) (hsep p hp q hq h)
  -- the first secant
  have h1 : 1 < Q.card := by
    have hr : 0 ≤ ρ / σ := by positivity
    have : (1 : ℝ) ≤ (1 + ρ / σ) ^ 2 := one_le_pow₀ (by linarith)
    have : (1 : ℝ) < Q.card := by linarith
    exact_mod_cast this
  obtain ⟨p₁, hp₁, q₁, hq₁, h₁⟩ := Finset.one_lt_card.1 h1
  set u₁ := secantDir p₁ q₁ with hu₁def
  have hu₁ : u₁ ⬝ᵥ u₁ = 1 := secantDir_dot_self p₁ q₁ (hpos p₁ hp₁ q₁ hq₁ h₁)
  by_cases hB : ∃ p₂ ∈ Q, ∃ q₂ ∈ Q, p₂ ≠ q₂ ∧ (secantDir p₂ q₂ ⬝ᵥ u₁) ^ 2 ≤ 3 / 4
  · -- the second secant is at distance `≥ 1/2` from the line `ℝ u₁`
    obtain ⟨p₂, hp₂, q₂, hq₂, h₂, hu₁₂⟩ := hB
    set u₂ := secantDir p₂ q₂ with hu₂def
    have hu₂ : u₂ ⬝ᵥ u₂ = 1 := secantDir_dot_self p₂ q₂ (hpos p₂ hp₂ q₂ hq₂ h₂)
    set n := u₁ ⨯₃ u₂ with hn
    have hN : n ⬝ᵥ n = 1 - (u₂ ⬝ᵥ u₁) ^ 2 := by
      rw [hn, cross_dot_cross, hu₁, hu₂, dotProduct_comm u₁ u₂]; ring
    have hnu : n ⬝ᵥ u₁ = 0 := by rw [dotProduct_comm]; exact dot_self_cross u₁ u₂
    have hN1 : n ⬝ᵥ n ≤ 1 := by rw [hN]; nlinarith [sq_nonneg (u₂ ⬝ᵥ u₁)]
    have hN0 : 1 / 4 ≤ n ⬝ᵥ n := by rw [hN]; linarith
    by_contra H
    push Not at H
    -- if no third secant works, every secant is within `1/2` of the plane `n^⊥`
    have hsmall : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
        16 * ((q - p) ⬝ᵥ n) ^ 2 ≤ (q - p) ⬝ᵥ (q - p) := by
      intro p hp q hq hpq
      have h := H p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂ p hp q hq h₁ h₂ hpq
      have e : (Matrix.of ![u₁, u₂, secantDir p q])ᵀ.det = secantDir p q ⬝ᵥ n := by
        rw [Matrix.det_transpose]
        show Matrix.det ![u₁, u₂, secantDir p q] = _
        rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
      rw [e] at h
      have h2 : (secantDir p q ⬝ᵥ n) ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
      rw [secantDir_dot_sq, div_le_iff₀ (hpos p hp q hq hpq)] at h2
      linarith
    have hb : (n ⨯₃ u₁) ⬝ᵥ (n ⨯₃ u₁) ≤ 1 := by
      rw [cross_dot_cross, hu₁, hnu]; nlinarith
    have hQ := card_le_of_coords Q c hρ hσ hball hsep u₁ (n ⨯₃ u₁) hu₁.le hb (by
      intro p hp q hq hpq
      have hg := triple_sq_eq_gram (q - p) n u₁
      rw [hu₁, hnu, dotProduct_comm u₁ (q - p)] at hg
      have hs := hsmall p hp q hq hpq
      have hy := dot3_self_nonneg (q - p)
      nlinarith [mul_nonneg (sub_nonneg.2 hN1) (sq_nonneg ((q - p) ⬝ᵥ u₁)),
        mul_nonneg (sub_nonneg.2 hN0) hy])
    exact absurd hcard (not_lt.2 hQ)
  · -- every secant is within `1/2` of the line `ℝ u₁`
    push Not at hB
    have hQ := card_le_of_coords Q c hρ hσ hball hsep u₁ 0 hu₁.le (by simp) (by
      intro p hp q hq hpq
      have h := hB p hp q hq hpq
      rw [secantDir_dot_sq, lt_div_iff₀ (hpos p hp q hq hpq)] at h
      simp only [dotProduct_zero]
      nlinarith)
    exact absurd hcard (not_lt.2 hQ)


/-! ### The same statement in `EuclideanSpace ℝ (Fin 3)` -/

lemma norm_sq_eq_ofLp_dot (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

lemma secantDir_ofLp (x y : EuclideanSpace ℝ (Fin 3)) :
    secantDir (WithLp.ofLp x) (WithLp.ofLp y) = WithLp.ofLp (‖y - x‖⁻¹ • (y - x)) := by
  rw [secantDir, WithLp.ofLp_smul, WithLp.ofLp_sub, ← WithLp.ofLp_sub, ← norm_sq_eq_ofLp_dot,
    Real.sqrt_sq (norm_nonneg _)]

/-- **`lem:directions`** in `EuclideanSpace ℝ (Fin 3)`: a `σ`-separated finite subset of the
closed ball of radius `ρ` with more than `64 (1 + ρ/σ)²` points has three ordered pairs of
distinct points whose unit secant directions, as the columns of a `3 × 3` matrix, have
determinant of modulus at least `1/4`. -/
theorem exists_three_secants_euclidean (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) {ρ σ : ℝ} (hσ : 0 < σ)
    (hball : (Q : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.closedBall c ρ)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → σ ≤ dist p q)
    (hcard : 64 * (1 + ρ / σ) ^ 2 < Q.card) :
    ∃ p₁ ∈ Q, ∃ q₁ ∈ Q, ∃ p₂ ∈ Q, ∃ q₂ ∈ Q, ∃ p₃ ∈ Q, ∃ q₃ ∈ Q,
      p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ p₃ ≠ q₃ ∧
      1 / 4 ≤ |(Matrix.of ![WithLp.ofLp (‖q₁ - p₁‖⁻¹ • (q₁ - p₁)),
        WithLp.ofLp (‖q₂ - p₂‖⁻¹ • (q₂ - p₂)), WithLp.ofLp (‖q₃ - p₃‖⁻¹ • (q₃ - p₃))])ᵀ.det| := by
  classical
  have hne : Q.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Q.card := lt_of_le_of_lt (by positivity) hcard
    exact_mod_cast this
  obtain ⟨p₀, hp₀⟩ := hne
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (Metric.mem_closedBall.1 (hball hp₀))
  have hinj : Function.Injective (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :=
    WithLp.ofLp_injective 2
  have hcard' : (Q.image WithLp.ofLp).card = Q.card := Finset.card_image_of_injective _ hinj
  have hdot : ∀ x y : EuclideanSpace ℝ (Fin 3),
      (WithLp.ofLp y - WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y - WithLp.ofLp x) = dist y x ^ 2 := by
    intro x y; rw [dist_eq_norm, norm_sq_eq_ofLp_dot, WithLp.ofLp_sub]
  obtain ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, a₃, ha₃, b₃, hb₃, h₁, h₂, h₃, hdet⟩ :=
    exists_three_secants (Q.image WithLp.ofLp) (WithLp.ofLp c) hρ hσ (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      rw [hdot]
      exact pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.1 (hball hx)) 2)
    (by
      intro p hp q hq hpq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      have hxy : x ≠ y := fun h => hpq (h ▸ rfl)
      rw [hdot]
      exact pow_le_pow_left₀ hσ.le (by rw [dist_comm]; exact hsep x hx y hy hxy) 2)
    (by rw [hcard']; exact hcard)
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 ha₁
  obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hb₁
  obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 ha₂
  obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 hb₂
  obtain ⟨x₃, hx₃, rfl⟩ := Finset.mem_image.1 ha₃
  obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_image.1 hb₃
  rw [secantDir_ofLp, secantDir_ofLp, secantDir_ofLp] at hdet
  exact ⟨x₁, hx₁, y₁, hy₁, x₂, hx₂, y₂, hy₂, x₃, hx₃, y₃, hy₃, fun h => h₁ (h ▸ rfl),
    fun h => h₂ (h ▸ rfl), fun h => h₃ (h ▸ rfl), hdet⟩


end TorusEoA
