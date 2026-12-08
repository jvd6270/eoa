import TorusEoA.EntropyLower
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Additivity of relative entropy over words (`eq:add`)

This file formalizes `(eq:add)` in the proof of `lem:entropy` in
`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex` (L342–354) at `p = 1/2`:
for a stationary probability `μ`, the average over the `2^l` words `W` of length `l` of
`KL(W_* μ | μ)` equals `l · 𝓗(μ)`.

The proof follows the paper. Write a word of length `l + 1` as `h ∘ W` with `W` of length `l`
and a last letter `h`. The density of `(h ∘ W)_* μ` is `r_h(z) r_W(h⁻¹ z)` (`density_comp_ae`),
so integrating its logarithm against `(h ∘ W)_* μ` splits into `∫ log r_h d(h ∘ W)_* μ` and
`KL(W_* μ | μ)` (`relEntropy_comp`). Averaging over `W` replaces `(h ∘ W)_* μ` by `h_* μ`, by
stationarity (`sum_map_wordComp`); this gives `KL(h_* μ | μ)` (`sum_relEntropy_comp`).
We use the log-likelihood ratio `llr` of Mathlib for `log r`.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace TorusEoA

/-- Composition along a word, first letter applied first. -/
def wordComp {X : Type*} (T₁ T₂ : X → X) : List Bool → X → X
  | [] => id
  | b :: w => wordComp T₁ T₂ w ∘ (if b then T₁ else T₂)

section Words

variable {X : Type*}

lemma wordComp_append (T₁ T₂ : X → X) (w : List Bool) (b : Bool) :
    wordComp T₁ T₂ (w ++ [b]) = (if b then T₁ else T₂) ∘ wordComp T₁ T₂ w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append, wordComp, ih, Function.comp_assoc]

lemma measurable_wordComp [MeasurableSpace X] {T₁ T₂ : X → X} (h₁ : Measurable T₁)
    (h₂ : Measurable T₂) (w : List Bool) : Measurable (wordComp T₁ T₂ w) := by
  induction w with
  | nil => exact measurable_id
  | cons b w ih =>
    cases b
    · exact ih.comp h₂
    · exact ih.comp h₁

/-- Splitting off the last letter of a word of length `l + 1`. -/
lemma sum_words_succ {M : Type*} [AddCommMonoid M] (l : ℕ) (F : List Bool → M) :
    ∑ w : Fin (l + 1) → Bool, F (List.ofFn w) =
      ∑ b : Bool, ∑ w : Fin l → Bool, F (List.ofFn w ++ [b]) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snocEquiv]

end Words

section Density

variable {X : Type*} [MeasurableSpace X]

lemma map_finsetSum {ι : Type*} (s : Finset ι) (ν : ι → Measure X) (T : X → X)
    (hT : Measurable T) : (∑ i ∈ s, ν i).map T = ∑ i ∈ s, (ν i).map T := by
  ext t ht
  simp [Measure.map_apply hT ht]

/-- If `T_* μ ≤ K μ`, the density of `T_* μ` is at most `K` almost everywhere. -/
lemma rnDeriv_map_le (T : X → X) (μ : Measure X) [IsFiniteMeasure μ] (K : ℝ≥0∞)
    (h : μ.map T ≤ K • μ) : ∀ᵐ z ∂μ, (μ.map T).rnDeriv μ z ≤ K := by
  have hac : μ.map T ≪ μ := Measure.absolutelyContinuous_of_le_smul h
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := μ) (Measure.measurable_rnDeriv _ _)
      (g := fun _ => K) fun s _ _ => ?_
  rw [Measure.setLIntegral_rnDeriv hac s, setLIntegral_const]
  calc (μ.map T) s ≤ (K • μ) s := h s
    _ = K * μ s := by simp

/-- If `T_* μ ≤ K μ` with `K` finite, then `r log r` is integrable for the density `r`. -/
lemma integrable_rnDeriv_map_mul_log (T : X → X) (μ : Measure X) [IsFiniteMeasure μ]
    (K : ℝ≥0∞) (hK : K ≠ ⊤) (h : μ.map T ≤ K • μ) :
    Integrable (fun z => ((μ.map T).rnDeriv μ z).toReal *
      Real.log ((μ.map T).rnDeriv μ z).toReal) μ := by
  have hle := rnDeriv_map_le T μ K h
  refine (integrable_const (1 + K.toReal ^ 2)).mono' ?_ ?_
  · exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.log).aestronglyMeasurable
  · filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs]
    exact SurfacePaper.abs_mul_log_le ENNReal.toReal_nonneg (ENNReal.toReal_mono hK hz)

/-- `log r_T` is integrable against `T_* μ`. -/
lemma integrable_llr_map (T : X → X) (μ : Measure X) [IsFiniteMeasure μ]
    (K : ℝ≥0∞) (hK : K ≠ ⊤) (h : μ.map T ≤ K • μ) :
    Integrable (llr (μ.map T) μ) (μ.map T) :=
  (integrable_rnDeriv_mul_log_iff (Measure.absolutelyContinuous_of_le_smul h)).1
    (integrable_rnDeriv_map_mul_log T μ K hK h)

/-- `KL(T_* μ | μ) = ∫ log r_T d(T_* μ)`. -/
lemma relEntropy_eq_integral_llr (T : X → X) (μ : Measure X) [IsFiniteMeasure μ]
    (hac : μ.map T ≪ μ) : relEntropy T μ = ∫ z, llr (μ.map T) μ z ∂(μ.map T) := by
  unfold relEntropy pushDensity
  exact integral_rnDeriv_mul_log hac

/-- Pushing a density forward by a measurable equivalence. -/
lemma map_withDensity_equiv (μ : Measure X) (h : X ≃ᵐ X) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map h = (μ.map h).withDensity (fun z => f (h.symm z)) := by
  ext s hs
  rw [Measure.map_apply h.measurable hs, withDensity_apply _ (h.measurable hs),
    withDensity_apply _ hs,
    setLIntegral_map (f := fun z => f (h.symm z)) hs (hf.comp h.symm.measurable) h.measurable]
  simp

/-- **The density of `(h ∘ W)_* μ` is `r_h(z) · r_W(h⁻¹ z)`** (L344). -/
lemma map_comp_eq_withDensity (μ : Measure X) [IsFiniteMeasure μ] (h : X ≃ᵐ X)
    (hh : μ.map h ≪ μ) (W : X → X) (hW : μ.map W ≪ μ) :
    (μ.map W).map h = μ.withDensity
      (fun z => (μ.map h).rnDeriv μ z * (μ.map W).rnDeriv μ (h.symm z)) := by
  have hmW := Measure.measurable_rnDeriv (μ.map W) μ
  have hmh := Measure.measurable_rnDeriv (μ.map h) μ
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (μ.map W) μ hW]
  rw [map_withDensity_equiv μ h _ hmW]
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (μ.map h) μ hh]
  rw [← withDensity_mul₀ (g := fun z => (μ.map W).rnDeriv μ (h.symm z)) hmh.aemeasurable
    (hmW.comp h.symm.measurable).aemeasurable]
  rfl

end Density

section Chain

variable {X : Type*} [MeasurableSpace X]

/-- **One step of the chain rule.** For a measurable equivalence `h` with `h_* μ ≤ 2 μ` and a
measurable `W` with `W_* μ ≤ K μ`,
`KL((h ∘ W)_* μ | μ) = ∫ log r_h d(h ∘ W)_* μ + KL(W_* μ | μ)`, and `log r_h` is integrable
against `(h ∘ W)_* μ`. -/
lemma relEntropy_comp (μ : Measure X) [IsProbabilityMeasure μ] (h : X ≃ᵐ X)
    (hh : μ.map h ≤ (2 : ℝ≥0∞) • μ) (W : X → X) (hW : Measurable W) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hWK : μ.map W ≤ K • μ) :
    Integrable (llr (μ.map h) μ) ((μ.map W).map h) ∧
      relEntropy (h ∘ W) μ =
        ∫ z, llr (μ.map h) μ z ∂((μ.map W).map h) + relEntropy W μ := by
  have hacW : μ.map W ≪ μ := Measure.absolutelyContinuous_of_le_smul hWK
  have hach : μ.map h ≪ μ := Measure.absolutelyContinuous_of_le_smul hh
  have hmap : μ.map (h ∘ W) = (μ.map W).map h := (Measure.map_map h.measurable hW).symm
  have hle : (μ.map W).map h ≤ K • μ.map h := by
    calc (μ.map W).map h ≤ (K • μ).map h := Measure.map_mono hWK h.measurable
      _ = K • μ.map h := Measure.map_smul K h.measurable.aemeasurable
  have hacν : (μ.map W).map h ≪ μ := (Measure.absolutelyContinuous_of_le_smul hle).trans hach
  -- integrability
  have hih : Integrable (llr (μ.map h) μ) ((μ.map W).map h) :=
    ((integrable_llr_map h μ 2 (by simp) hh).smul_measure hK).mono_measure hle
  have hiW : Integrable (llr (μ.map W) μ) (μ.map W) := integrable_llr_map W μ K hK hWK
  have hiW' : Integrable (fun z => llr (μ.map W) μ (h.symm z)) ((μ.map W).map h) := by
    rw [integrable_map_equiv]
    simpa [Function.comp_def] using hiW
  refine ⟨hih, ?_⟩
  -- the density identity
  set g : X → ℝ≥0∞ := fun z => (μ.map h).rnDeriv μ z * (μ.map W).rnDeriv μ (h.symm z) with hg
  have hgm : Measurable g := (Measure.measurable_rnDeriv _ _).mul
    ((Measure.measurable_rnDeriv _ _).comp h.symm.measurable)
  have hEq := map_comp_eq_withDensity μ h hach W hacW
  have hρ : ((μ.map W).map h).rnDeriv μ =ᵐ[μ] g := by
    rw [hEq]
    exact Measure.rnDeriv_withDensity μ hgm
  have hllr : llr ((μ.map W).map h) μ =ᵐ[(μ.map W).map h]
      fun z => llr (μ.map h) μ z + llr (μ.map W) μ (h.symm z) := by
    filter_upwards [hacν.ae_le hρ, Measure.rnDeriv_pos hacν,
      hacν.ae_le (Measure.rnDeriv_lt_top ((μ.map W).map h) μ)] with z h1 h2 h3
    have hpos : 0 < (((μ.map W).map h).rnDeriv μ z).toReal :=
      ENNReal.toReal_pos h2.ne' h3.ne
    rw [h1, hg, ENNReal.toReal_mul] at hpos
    simp only [llr_def]
    rw [h1, hg, ENNReal.toReal_mul]
    refine Real.log_mul ?_ ?_
    · intro h0
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    · intro h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  rw [relEntropy_eq_integral_llr (h ∘ W) μ (hmap ▸ hacν), hmap, integral_congr_ae hllr,
    integral_add hih hiW', relEntropy_eq_integral_llr W μ hacW]
  congr 1
  rw [integral_map_equiv]
  simp

/-- **Averaging over the first part of the word.** If `∑_i (S_i)_* μ = K μ`, then
`∑_i KL((h ∘ S_i)_* μ | μ) = K · KL(h_* μ | μ) + ∑_i KL((S_i)_* μ | μ)`. -/
lemma sum_relEntropy_comp {ι : Type*} [Fintype ι] (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X ≃ᵐ X) (hh : μ.map h ≤ (2 : ℝ≥0∞) • μ) (K : ℝ≥0∞) (hK : K ≠ ⊤) (S : ι → X → X)
    (hS : ∀ i, Measurable (S i)) (hsum : ∑ i, μ.map (S i) = K • μ) :
    ∑ i, relEntropy (h ∘ S i) μ = K.toReal * relEntropy h μ + ∑ i, relEntropy (S i) μ := by
  have hle : ∀ i, μ.map (S i) ≤ K • μ := by
    intro i
    rw [← hsum, Measure.le_iff']
    intro s
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => (μ.map (S j)) s) (fun j _ => zero_le)
      (Finset.mem_univ i)
  have hchain := fun i => relEntropy_comp μ h hh (S i) (hS i) K hK (hle i)
  rw [Finset.sum_congr rfl fun i _ => (hchain i).2, Finset.sum_add_distrib]
  congr 1
  rw [← integral_finsetSum_measure fun i _ => (hchain i).1,
    ← map_finsetSum _ _ _ h.measurable, hsum, Measure.map_smul K h.measurable.aemeasurable,
    integral_smul_measure,
    relEntropy_eq_integral_llr h μ (Measure.absolutelyContinuous_of_le_smul hh), smul_eq_mul]

end Chain

section Main

variable {X : Type*} [MeasurableSpace X]

lemma stationary_add (T₁ T₂ : X → X) (μ : Measure X) (hμ : IsStationary T₁ T₂ μ) :
    μ.map T₁ + μ.map T₂ = (2 : ℝ≥0∞) • μ := by
  unfold IsStationary markovDual at hμ
  conv_rhs => rw [← hμ]
  rw [smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

/-- Stationarity along words: `∑_{|w| = l} (W_w)_* μ = 2^l μ`. -/
lemma sum_map_wordComp (T₁ T₂ : X ≃ᵐ X) (μ : Measure X) (hμ : IsStationary T₁ T₂ μ) (l : ℕ) :
    ∑ w : Fin l → Bool, μ.map (wordComp T₁ T₂ (List.ofFn w)) = ((2 : ℝ≥0∞) ^ l) • μ := by
  have hmeas := measurable_wordComp (X := X) T₁.measurable T₂.measurable
  induction l with
  | zero => simp [wordComp]
  | succ l ih =>
    rw [sum_words_succ l (fun w => μ.map (wordComp T₁ T₂ w)), Fintype.sum_bool]
    simp only [wordComp_append, ite_true, Bool.false_eq_true, ite_false]
    simp only [← Measure.map_map T₁.measurable (hmeas _),
      ← Measure.map_map T₂.measurable (hmeas _)]
    rw [← map_finsetSum _ _ _ T₁.measurable, ← map_finsetSum _ _ _ T₂.measurable, ih,
      Measure.map_smul _ T₁.measurable.aemeasurable,
      Measure.map_smul _ T₂.measurable.aemeasurable, ← smul_add, stationary_add T₁ T₂ μ hμ,
      smul_smul, pow_succ]

lemma relEntropy_id (μ : Measure X) [IsFiniteMeasure μ] : relEntropy id μ = 0 := by
  unfold relEntropy pushDensity
  rw [Measure.map_id]
  have : (fun z => (μ.rnDeriv μ z).toReal * Real.log (μ.rnDeriv μ z).toReal) =ᵐ[μ] 0 := by
    filter_upwards [Measure.rnDeriv_self μ] with z hz
    simp [hz]
  rw [integral_congr_ae this]
  simp

/-- **(eq:add)** For a stationary probability, the average relative entropy of the images under
words of length `l` is `l · 𝓗(μ)`. -/
theorem average_relEntropy_wordComp {X : Type*} [MeasurableSpace X] (T₁ T₂ : X ≃ᵐ X)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : IsStationary T₁ T₂ μ) (l : ℕ) :
    (1 / 2 ^ l : ℝ) * ∑ w : Fin l → Bool, relEntropy (wordComp T₁ T₂ (List.ofFn w)) μ =
      l * walkEntropy T₁ T₂ μ := by
  have hst := stationary_add T₁ T₂ μ hμ
  have hle₁ : μ.map T₁ ≤ (2 : ℝ≥0∞) • μ := hst ▸ Measure.le_add_right le_rfl
  have hle₂ : μ.map T₂ ≤ (2 : ℝ≥0∞) • μ := hst ▸ Measure.le_add_left le_rfl
  have hmeas := measurable_wordComp (X := X) T₁.measurable T₂.measurable
  have hKL : ∀ l : ℕ, ∑ w : Fin l → Bool, relEntropy (wordComp T₁ T₂ (List.ofFn w)) μ =
      2 ^ l * l * walkEntropy T₁ T₂ μ := by
    intro l
    induction l with
    | zero => simp [wordComp, relEntropy_id]
    | succ l ih =>
      rw [sum_words_succ l (fun w => relEntropy (wordComp T₁ T₂ w) μ), Fintype.sum_bool]
      simp only [wordComp_append, ite_true, Bool.false_eq_true, ite_false]
      have hK : ((2 : ℝ≥0∞) ^ l) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [sum_relEntropy_comp μ T₁ hle₁ _ hK _ (fun w => hmeas _)
          (sum_map_wordComp T₁ T₂ μ hμ l),
        sum_relEntropy_comp μ T₂ hle₂ _ hK _ (fun w => hmeas _)
          (sum_map_wordComp T₁ T₂ μ hμ l), ih]
      simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, walkEntropy]
      push_cast
      ring
  rw [hKL]
  field_simp

end Main

end TorusEoA
