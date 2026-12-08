import TorusEoA.SkewProduct

/-!
# Restricting a stationary law to a skew-invariant event (`lem:restrict`)

Torus paper, L385–399. Let `ν` be stationary and let `E ⊆ 𝕋² × {0,1}^ℕ` be invariant under the
skew product, with `(ν ⊗ β) E > 0`. Put `u(x) = β(E_x)`, where `E_x` is the section at `x`.

* `section_split`: invariance splits `β(C ∩ E_x)` along the first letter.
* `section_invariant`: `u = (u ∘ f + u ∘ g)/2`, and the variance identity together with
  stationarity gives `u ∘ f = u ∘ g = u` `ν`-a.e. (L392–395).
* `section_indep`: for a.e. `x`, `E_x` is independent of every finite cylinder.
* `section_zero_one`: testing this on `E_x` itself gives `u ∈ {0, 1}` a.e. (L397). This replaces
  the martingale convergence step of the paper.
* `exists_stationary_restrict`: `ν' = ν|_A / ν(A)` with `A = {u = 1}` (L397–398).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace TorusEoA

/-- Splitting `β` along the first letter. -/
lemma bernoulli_preimage_skewSplit {T : Set (Bool × (ℕ → Bool))} (hT : MeasurableSet T) :
    bernoulli (skewSplit ⁻¹' T) = ∑ b : Bool, bernoulli (Prod.mk b ⁻¹' T) * coin {b} := by
  rw [← Measure.map_apply measurable_skewSplit hT, map_skewSplit_bernoulli,
    Measure.prod_apply hT, lintegral_fintype]

/-- The cylinder of futures whose first `n` letters lie in prescribed sets. -/
def restrictBox {n : ℕ} (t : Fin n → Set Bool) : Set (ℕ → Bool) :=
  {ω | ∀ j : Fin n, ω j ∈ t j}

lemma measurableSet_restrictBox {n : ℕ} (t : Fin n → Set Bool) :
    MeasurableSet (restrictBox t) := by
  have h : restrictBox t = ⋂ j : Fin n, (fun ω : ℕ → Bool => ω j) ⁻¹' t j := by
    ext ω; simp [restrictBox]
  rw [h]
  exact MeasurableSet.iInter fun j => measurable_pi_apply _ (Set.toFinite _).measurableSet

lemma restrictBox_succ {n : ℕ} (t : Fin (n + 1) → Set Bool) :
    restrictBox t = skewSplit ⁻¹' (t 0 ×ˢ restrictBox (fun j : Fin n => t j.succ)) := by
  ext ω
  exact Fin.forall_fin_succ

lemma pi_eq_restrictBox (s : Finset ℕ) (t : ℕ → Set Bool) :
    ∃ (n : ℕ) (a : Fin n → Set Bool), (s : Set ℕ).pi t = restrictBox a := by
  classical
  refine ⟨s.sup id + 1, fun j => if (j : ℕ) ∈ s then t j else univ, ?_⟩
  ext ω
  constructor
  · intro h j
    by_cases hj : (j : ℕ) ∈ s
    · simpa [hj] using h j hj
    · simp [hj]
  · intro h i hi
    have hi' : i < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hmem : i ∈ s := hi
    have hj := h ⟨i, hi'⟩
    change ω i ∈ (if i ∈ s then t i else univ) at hj
    simpa only [ite_eq_left_iff, hmem, ite_true] using hj

namespace ConservativePair
variable (F : ConservativePair)

/-- Stationarity gives `h_* ν ≪ ν` for each generator (since `h_* ν ≤ 2 ν`). -/
lemma map_sel_ac (ν : Measure Torus) (hν : IsStationary F.1.torusMap F.2.torusMap ν)
    (b : Bool) : ν.map (F.sel b).torusMap ≪ ν := by
  intro s hs
  rw [← hν] at hs
  simp only [markovDual, smul_apply, add_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
    ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
  cases b
  · exact hs.2
  · exact hs.1

lemma quasiMeasurePreserving_sel (ν : Measure Torus)
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) (b : Bool) :
    QuasiMeasurePreserving (F.sel b).torusMap ν ν :=
  ⟨(F.sel b).continuous_torusMap.measurable.aemeasurable, F.map_sel_ac ν hν b⟩

/-- Integral form of stationarity for a bounded measurable test function. -/
lemma integral_comp_add (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) (φ : Torus → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    ∫ x, φ (F.1.torusMap x) ∂ν + ∫ x, φ (F.2.torusMap x) ∂ν = 2 * ∫ x, φ x ∂ν := by
  have hm1 := F.1.continuous_torusMap.measurable
  have hm2 := F.2.continuous_torusMap.measurable
  have hb : ∀ μ : Measure Torus, IsProbabilityMeasure μ → Integrable φ μ := fun μ _ =>
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hC x)
  have h1 := hb (ν.map F.1.torusMap) inferInstance
  have h2 := hb (ν.map F.2.torusMap) inferInstance
  have h := congrArg (fun μ : Measure Torus => ∫ x, φ x ∂μ) hν
  simp only [markovDual] at h
  rw [integral_smul_measure, integral_add_measure h1 h2,
    integral_map hm1.aemeasurable hφ.aestronglyMeasurable,
    integral_map hm2.aemeasurable hφ.aestronglyMeasurable] at h
  rw [← h, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Invariance splits the section `E_x` along the first letter. -/
lemma section_split {E : Set (Torus × (ℕ → Bool))} (hE : MeasurableSet E)
    (hinv : F.skew ⁻¹' E = E) (x : Torus) {T : Set (Bool × (ℕ → Bool))}
    (hT : MeasurableSet T) :
    bernoulli (skewSplit ⁻¹' T ∩ Prod.mk x ⁻¹' E) =
      ∑ b : Bool, bernoulli (Prod.mk b ⁻¹' T ∩ Prod.mk ((F.sel b).torusMap x) ⁻¹' E) *
        coin {b} := by
  let next : Bool × (ℕ → Bool) → Torus × (ℕ → Bool) := fun q => ((F.sel q.1).torusMap x, q.2)
  have hm : Measurable next :=
    ((Measurable.of_discrete (f := fun b : Bool => (F.sel b).torusMap x)).comp
      measurable_fst).prodMk measurable_snd
  have hset : skewSplit ⁻¹' T ∩ Prod.mk x ⁻¹' E = skewSplit ⁻¹' (T ∩ next ⁻¹' E) := by
    ext ω
    have h : (x, ω) ∈ F.skew ⁻¹' E ↔ (x, ω) ∈ E := by rw [hinv]
    exact and_congr_right fun _ => h.symm
  rw [hset, bernoulli_preimage_skewSplit (hT.inter (hm hE))]
  rfl

/-- `u(x) = β(E_x)` satisfies `u ∘ f = u ∘ g = u` almost everywhere (L392–395). -/
lemma section_invariant (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) {E : Set (Torus × (ℕ → Bool))}
    (hE : MeasurableSet E) (hinv : F.skew ⁻¹' E = E) :
    ∀ᵐ x ∂ν, ∀ b : Bool, bernoulli (Prod.mk ((F.sel b).torusMap x) ⁻¹' E) =
      bernoulli (Prod.mk x ⁻¹' E) := by
  let u : Torus → ℝ := fun x => (bernoulli (Prod.mk x ⁻¹' E)).toReal
  have hum : Measurable u := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hu0 : ∀ x, 0 ≤ u x := fun x => ENNReal.toReal_nonneg
  have hu1 : ∀ x, u x ≤ 1 := fun x => by
    have : bernoulli (Prod.mk x ⁻¹' E) ≤ 1 := prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have harm : ∀ x, u x = (u (F.1.torusMap x) + u (F.2.torusMap x)) / 2 := by
    intro x
    have h := F.section_split hE hinv x (T := univ) MeasurableSet.univ
    simp only [preimage_univ, univ_inter, Fintype.sum_bool, coin_singleton] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv] at h'
    change u x = u (F.1.torusMap x) * _ + u (F.2.torusMap x) * _ at h'
    rw [h']
    norm_num
    ring
  have hm1 := F.1.continuous_torusMap.measurable
  have hm2 := F.2.continuous_torusMap.measurable
  have hint : ∀ φ : Torus → ℝ, Measurable φ → (∀ x, |φ x| ≤ 1) → Integrable φ ν :=
    fun φ hφ hb => Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have hsq : ∀ y, |u y ^ 2| ≤ 1 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hu0 y) (hu1 y)
  have hq := F.integral_comp_add ν hν (fun x => u x ^ 2) (hum.pow_const 2) 1 hsq
  have i1 : Integrable (fun x => u (F.1.torusMap x) ^ 2) ν :=
    hint _ ((hum.comp hm1).pow_const 2) fun x => hsq _
  have i2 : Integrable (fun x => u (F.2.torusMap x) ^ 2) ν :=
    hint _ ((hum.comp hm2).pow_const 2) fun x => hsq _
  have i0 : Integrable (fun x => u x ^ 2) ν := hint _ (hum.pow_const 2) hsq
  let w : Torus → ℝ := fun x =>
    2 * u (F.1.torusMap x) ^ 2 + 2 * u (F.2.torusMap x) ^ 2 - 4 * u x ^ 2
  have hw : ∀ x, w x = (u (F.1.torusMap x) - u (F.2.torusMap x)) ^ 2 := by
    intro x; simp only [w]; rw [harm x]; ring
  have hwint : Integrable w ν :=
    ((i1.const_mul 2).add (i2.const_mul 2)).sub (i0.const_mul 4)
  have hwz : ∫ x, w x ∂ν = 0 := by
    simp only [w]
    have hA : Integrable (fun x => 2 * u (F.1.torusMap x) ^ 2 + 2 * u (F.2.torusMap x) ^ 2) ν :=
      (i1.const_mul 2).add (i2.const_mul 2)
    rw [integral_sub hA (i0.const_mul 4),
      integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_const_mul]
    linarith
  have hw0 : 0 ≤ᵐ[ν] w := ae_of_all _ fun x => by
    show 0 ≤ w x
    rw [hw x]; exact sq_nonneg _
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hw0 hwint).mp hwz] with x hx b
  have hx' : (u (F.1.torusMap x) - u (F.2.torusMap x)) ^ 2 = 0 := by
    rw [← hw x]; exact hx
  have heq : u (F.1.torusMap x) = u (F.2.torusMap x) :=
    sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx')
  have hr : u ((F.sel b).torusMap x) = u x := by
    cases b
    · show u (F.2.torusMap x) = u x
      rw [harm x, heq]; ring
    · show u (F.1.torusMap x) = u x
      rw [harm x, heq]; ring
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr

/-- For almost every `x`, the section `E_x` is independent of every finite cylinder. -/
lemma section_indep (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) {E : Set (Torus × (ℕ → Bool))}
    (hE : MeasurableSet E) (hinv : F.skew ⁻¹' E = E) (n : ℕ) (t : Fin n → Set Bool) :
    ∀ᵐ x ∂ν, bernoulli (restrictBox t ∩ Prod.mk x ⁻¹' E) =
      bernoulli (Prod.mk x ⁻¹' E) * bernoulli (restrictBox t) := by
  induction n with
  | zero =>
    have h : restrictBox t = univ := by ext ω; simp [restrictBox]
    simp [h]
  | succ n ih =>
    have hT : MeasurableSet (t 0 ×ˢ restrictBox (fun j : Fin n => t j.succ)) :=
      (Set.toFinite _).measurableSet.prod (measurableSet_restrictBox _)
    have next : ∀ b : Bool, ∀ᵐ x ∂ν,
        bernoulli (restrictBox (fun j : Fin n => t j.succ) ∩
          Prod.mk ((F.sel b).torusMap x) ⁻¹' E) =
        bernoulli (Prod.mk ((F.sel b).torusMap x) ⁻¹' E) *
          bernoulli (restrictBox (fun j : Fin n => t j.succ)) :=
      fun b => (F.quasiMeasurePreserving_sel ν hν b).ae (ih (fun j => t j.succ))
    filter_upwards [ae_all_iff.mpr next, F.section_invariant ν hν hE hinv] with x hx hmass
    rw [restrictBox_succ, F.section_split hE hinv x hT, bernoulli_preimage_skewSplit hT,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc]
    congr 1
    by_cases hb : b ∈ t 0
    · have hsec : Prod.mk b ⁻¹' (t 0 ×ˢ restrictBox (fun j : Fin n => t j.succ)) =
          restrictBox (fun j : Fin n => t j.succ) := by
        ext ω; simp [hb]
      rw [hsec, ← hmass b]
      exact hx b
    · have hsec : Prod.mk b ⁻¹' (t 0 ×ˢ restrictBox (fun j : Fin n => t j.succ)) = ∅ := by
        ext ω; simp [hb]
      simp [hsec]

/-- Conditional zero-one law: `β(E_x) ∈ {0, 1}` for almost every `x`. -/
lemma section_zero_one (ν : Measure Torus) [IsProbabilityMeasure ν]
    (hν : IsStationary F.1.torusMap F.2.torusMap ν) {E : Set (Torus × (ℕ → Bool))}
    (hE : MeasurableSet E) (hinv : F.skew ⁻¹' E = E) :
    ∀ᵐ x ∂ν, bernoulli (Prod.mk x ⁻¹' E) = 0 ∨ bernoulli (Prod.mk x ⁻¹' E) = 1 := by
  have allBoxes := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr (F.section_indep ν hν hE hinv n)
  filter_upwards [allBoxes] with x hx
  have heq : bernoulli.restrict (Prod.mk x ⁻¹' E) =
      bernoulli (Prod.mk x ⁻¹' E) • bernoulli := by
    apply ext_of_generate_finite _ (generateFrom_squareCylinders (α := fun _ : ℕ => Bool)).symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => (MeasurableSet.univ : MeasurableSet (univ : Set Bool))))
    · rintro _ ⟨s, t, _, rfl⟩
      obtain ⟨n, a, ha⟩ := pi_eq_restrictBox s t
      rw [ha, Measure.restrict_apply (measurableSet_restrictBox a), smul_apply, smul_eq_mul]
      exact hx n a
    · simp
  have hid := congrArg (fun μ : Measure (ℕ → Bool) => μ (Prod.mk x ⁻¹' E)) heq
  simp only [Measure.restrict_apply_self, smul_apply, smul_eq_mul] at hid
  by_cases h0 : bernoulli (Prod.mk x ⁻¹' E) = 0
  · exact Or.inl h0
  · refine Or.inr ((ENNReal.mul_left_inj h0 (measure_ne_top _ _)).mp ?_)
    rw [one_mul]
    exact hid.symm

/-- Restricting a stationary law to an a.e. invariant set keeps it stationary. -/
lemma isStationary_restrict (ν : Measure Torus) (hν : IsStationary F.1.torusMap F.2.torusMap ν)
    {A : Set Torus} (hA : MeasurableSet A)
    (hAinv : ∀ b : Bool, (F.sel b).torusMap ⁻¹' A =ᵐ[ν] A) :
    IsStationary F.1.torusMap F.2.torusMap (ν.restrict A) := by
  have hm : ∀ b : Bool, Measurable (F.sel b).torusMap :=
    fun b => (F.sel b).continuous_torusMap.measurable
  have part : ∀ b : Bool, ∀ B, MeasurableSet B →
      ((ν.restrict A).map (F.sel b).torusMap) B = (ν.map (F.sel b).torusMap) (B ∩ A) := by
    intro b B hB
    rw [Measure.map_apply (hm b) hB, Measure.restrict_apply (hm b hB),
      Measure.map_apply (hm b) (hB.inter hA), preimage_inter]
    exact measure_congr (ae_eq_set_inter (by rfl) (hAinv b).symm)
  ext B hB
  have h := congrArg (fun θ : Measure Torus => θ (B ∩ A)) hν
  have p1 : ((ν.restrict A).map F.1.torusMap) B = (ν.map F.1.torusMap) (B ∩ A) :=
    part true B hB
  have p2 : ((ν.restrict A).map F.2.torusMap) B = (ν.map F.2.torusMap) (B ∩ A) :=
    part false B hB
  simp only [markovDual, smul_apply, add_apply, smul_eq_mul] at h ⊢
  rw [Measure.restrict_apply hB, ← h, p1, p2]

/-- **`lem:restrict`.** A skew-invariant event of positive probability is carried, almost surely,
by the stationary law restricted to a set of starting points. -/
theorem exists_stationary_restrict (ν : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure ν] (hν : IsStationary F.1.torusMap F.2.torusMap ν)
    (E : Set (Torus × (ℕ → Bool))) (hE : MeasurableSet E) (hinv : F.skew ⁻¹' E = E)
    (hpos : (ν.prod bernoulli) E ≠ 0) :
    ∃ ν' : MeasureTheory.Measure Torus, MeasureTheory.IsProbabilityMeasure ν' ∧
      IsStationary F.1.torusMap F.2.torusMap ν' ∧ ν' ≪ ν ∧ (ν'.prod bernoulli) Eᶜ = 0 := by
  let A := {x : Torus | bernoulli (Prod.mk x ⁻¹' E) = 1}
  have hum : Measurable fun x : Torus => bernoulli (Prod.mk x ⁻¹' E) :=
    measurable_measure_prodMk_left hE
  have hA : MeasurableSet A := hum (measurableSet_singleton 1)
  have hmassA : (ν.prod bernoulli) E = ν A := by
    rw [Measure.prod_apply hE, ← lintegral_indicator_one hA]
    apply lintegral_congr_ae
    filter_upwards [F.section_zero_one ν hν hE hinv] with x hx
    rcases hx with h | h
    · have hxA : x ∉ A := by
        change ¬ (bernoulli (Prod.mk x ⁻¹' E) = 1)
        rw [h]; exact zero_ne_one
      rw [indicator_of_notMem hxA, h]
    · have hxA : x ∈ A := h
      rw [indicator_of_mem hxA, h]
      rfl
  have hA0 : ν A ≠ 0 := hmassA ▸ hpos
  have hAinv : ∀ b : Bool, (F.sel b).torusMap ⁻¹' A =ᵐ[ν] A := by
    intro b
    filter_upwards [F.section_invariant ν hν hE hinv] with x hx
    show bernoulli _ = 1 ↔ bernoulli _ = 1
    rw [hx b]
  refine ⟨(ν A)⁻¹ • ν.restrict A, ?_, ?_, ?_, ?_⟩
  · constructor
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hA0 (measure_ne_top _ _)]
  · have hres := F.isStationary_restrict ν hν hA hAinv
    unfold IsStationary markovDual at hres ⊢
    rw [Measure.map_smul _ F.1.continuous_torusMap.measurable.aemeasurable,
      Measure.map_smul _ F.2.continuous_torusMap.measurable.aemeasurable, ← smul_add, smul_comm,
      hres]
  · exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  · rw [Measure.prod_apply hE.compl, lintegral_smul_measure]
    have hz : ∫⁻ x, bernoulli (Prod.mk x ⁻¹' Eᶜ) ∂ν.restrict A = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [ae_restrict_mem hA] with x hx
      have hx' : bernoulli (Prod.mk x ⁻¹' E) = 1 := hx
      rw [Set.preimage_compl, measure_compl (measurable_prodMk_left hE) (measure_ne_top _ _),
        hx', measure_univ, tsub_self]
    rw [hz, smul_zero]

end ConservativePair

end TorusEoA
