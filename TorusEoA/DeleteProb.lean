import TorusEoA.Scheme
import TorusEoA.Deletion

/-!
# Comparison by deletion: the probabilistic half (`lem:delete`)

The torus paper (`full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:delete`, L512–525) freezes all parameters except those of finitely many chosen factors.
On an event `A` on which each designated path's jet equals a comparison `V_i K_i U_i` with
frozen `U_i, V_i`, the probability of `A` and a test is at most the mass of the test under the
product of the comparison laws. "We never condition their law on `A`": the unfrozen
parameters are integrated with their own (independent) law, slice by slice.

## Main results

* `paramLaw`: the law of the parameters, the product of the uniform laws `factorLaw` on
  `[−1,1]⁵` over all factors (`Measure.infinitePi`). Both are probability measures.
* `paramLaw_split`, `measurePreserving_paramSplit`: for a finite set `S` of factors,
  `paramLaw` is the image of `paramLaw ⊗ Measure.pi (fun _ : S ↦ factorLaw)` under
  `(ω', θ) ↦ ω'` updated on `S` by `θ`. That is, the coordinates in `S` are independent of
  the others, with law `factorLaw` each.
* `paramLaw_eq_lintegral`: the resulting Fubini formula, integrating over the frozen part.
* `delete_prob_lintegral`, `delete_prob`: the comparison bound, in integral and in supremum
  form, from the pointwise comparison via `Deletion.product_comparison` on each slice.
* `delete_prob_density`: the form used downstream: if each comparison law is at most
  `c i • ν i`, the probability is at most `(∏ c i) * Measure.pi ν T`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace TorusEoA

/-! ### The parameter law -/

/-- The cube `[−1,1]⁵` has volume `2⁵`. -/
theorem volume_factorCube :
    volume (Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)) = 2 ^ 5 := by
  rw [Real.volume_Icc_pi]
  norm_num

instance isProbabilityMeasure_factorLaw : IsProbabilityMeasure factorLaw := by
  constructor
  rw [factorLaw, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    volume_factorCube, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- The parameter law `Q`: the product of the uniform laws over all factors. -/
noncomputable def paramLaw : Measure ParamSpace :=
  Measure.infinitePi (fun _ : FactorIndex => factorLaw)

instance isProbabilityMeasure_paramLaw : IsProbabilityMeasure paramLaw := by
  unfold paramLaw
  infer_instance

/-! ### Splitting off a finite set of factors -/

/-- The preimage of a measurable box under the update map on `S`. -/
private theorem updateFinset_preimage_pi (S s : Finset FactorIndex)
    (t : FactorIndex → Set FactorParam) :
    (fun p : ParamSpace × (S → FactorParam) => Function.updateFinset p.1 S p.2) ⁻¹'
        (Set.pi (s : Set FactorIndex) t) =
      Set.pi ((s \ S : Finset FactorIndex) : Set FactorIndex) t ×ˢ
        Set.pi Set.univ (fun j : S => if (j : FactorIndex) ∈ s then t j else Set.univ) := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
    forall_const, Finset.mem_sdiff, Function.updateFinset]
  constructor
  · intro h
    refine ⟨fun i ⟨his, hiS⟩ => ?_, fun j => ?_⟩
    · simpa [hiS] using h i his
    · split_ifs with hjs
      · simpa [j.2] using h j hjs
      · exact Set.mem_univ _
  · rintro ⟨h₁, h₂⟩ i his
    by_cases hiS : i ∈ S
    · simpa [hiS, his] using h₂ ⟨i, hiS⟩
    · simpa [hiS] using h₁ i ⟨his, hiS⟩

/-- **Splitting off a finite set `S` of factors.** The parameter law is the image of
`paramLaw ⊗ (factorLaw)^S` under `(ω', θ) ↦ ω'` updated on `S` by `θ`: the coordinates in
`S` are independent of the others, each with law `factorLaw`. -/
theorem paramLaw_split (S : Finset FactorIndex) :
    (paramLaw.prod (Measure.pi fun _ : S => factorLaw)).map
        (fun p : ParamSpace × (S → FactorParam) => Function.updateFinset p.1 S p.2) =
      paramLaw := by
  refine Measure.eq_infinitePi (fun _ : FactorIndex => factorLaw) fun s t ht => ?_
  rw [Measure.map_apply measurable_updateFinset' (MeasurableSet.pi s.countable_toSet
      fun i _ => ht i), updateFinset_preimage_pi, Measure.prod_prod, paramLaw,
    Measure.infinitePi_pi _ (fun i _ => ht i), Measure.pi_pi]
  have h2 : (∏ j : S, factorLaw (if (j : FactorIndex) ∈ s then t j else Set.univ)) =
      ∏ i ∈ s ∩ S, factorLaw (t i) := by
    rw [Finset.prod_coe_sort S (fun i => factorLaw (if i ∈ s then t i else Set.univ))]
    simp_rw [apply_ite factorLaw, measure_univ]
    rw [Finset.prod_ite_mem, Finset.inter_comm]
  rw [h2, ← Finset.sdiff_inter_self_left s S]
  exact Finset.prod_sdiff Finset.inter_subset_left

/-- `paramLaw_split` as a measure-preserving map. -/
theorem measurePreserving_paramSplit (S : Finset FactorIndex) :
    MeasurePreserving
      (fun p : ParamSpace × (S → FactorParam) => Function.updateFinset p.1 S p.2)
      (paramLaw.prod (Measure.pi fun _ : S => factorLaw)) paramLaw :=
  ⟨measurable_updateFinset', paramLaw_split S⟩

/-- Fubini over the frozen part: the probability of a measurable event is the average over the
frozen parameters `ω'` of the probability of the slice in the parameters of `S`. -/
theorem paramLaw_eq_lintegral (S : Finset FactorIndex) {E : Set ParamSpace}
    (hE : MeasurableSet E) :
    paramLaw E = ∫⁻ ω', Measure.pi (fun _ : S => factorLaw)
      {θ | Function.updateFinset ω' S θ ∈ E} ∂paramLaw := by
  conv_lhs => rw [← paramLaw_split S]
  rw [Measure.map_apply measurable_updateFinset' hE,
    Measure.prod_apply (measurable_updateFinset' hE)]
  rfl

/-! ### The comparison bound -/

/-- **`lem:delete`, probabilistic half (integral form).** Freeze every parameter outside a
finite set `S` of factors. On a measurable event `A`, each chosen parameter `ω i` (`i ∈ S`)
lies in its good region `good i`, and the joint terminal data `Φ ω` equal the comparison
`G i ω (ω i)`, where `G i ω` depends only on the frozen parameters (`hfrozen`). Then the
probability of `A` and a measurable test `T` is at most the average over the frozen parameters
of the mass of `T` under the product of the comparison laws (restricted, not renormalized).
The law of the unfrozen parameters is never conditioned on `A`. -/
theorem delete_prob_lintegral (S : Finset FactorIndex) {Y : S → Type*}
    [∀ i, MeasurableSpace (Y i)] {A : Set ParamSpace} (hA : MeasurableSet A)
    {Φ : ParamSpace → ∀ i : S, Y i} (hΦ : Measurable Φ) (good : S → Set FactorParam)
    (G : ∀ i : S, ParamSpace → FactorParam → Y i) (hG : ∀ i ω, Measurable (G i ω))
    (hfrozen : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' → G i ω = G i ω')
    (hcomp : ∀ ω ∈ A, ∀ i : S, ω i ∈ good i ∧ Φ ω i = G i ω (ω i))
    {T : Set (∀ i : S, Y i)} (hT : MeasurableSet T) :
    paramLaw (A ∩ Φ ⁻¹' T) ≤
      ∫⁻ ω', Measure.pi (fun i => (factorLaw.restrict (good i)).map (G i ω')) T ∂paramLaw := by
  rw [paramLaw_eq_lintegral S (hA.inter (hΦ hT))]
  refine lintegral_mono fun ω' => ?_
  have hupd : ∀ (θ : S → FactorParam) (i : S), Function.updateFinset ω' S θ i = θ i := by
    intro θ i
    simp [Function.updateFinset, i.2]
  have hagree : ∀ θ : S → FactorParam,
      AgreeOff (S : Set FactorIndex) (Function.updateFinset ω' S θ) ω' := by
    intro θ i hi
    simp [Function.updateFinset, show i ∉ S from hi]
  have key := Deletion.product_comparison (fun _ : S => factorLaw) good (fun i => G i ω')
    (fun i => hG i ω') (fun θ => Φ (Function.updateFinset ω' S θ))
    {θ | Function.updateFinset ω' S θ ∈ A} T ?_ hT
  · exact le_of_eq_of_le rfl key
  · intro θ hθ
    have h := hcomp _ hθ
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · simpa [hupd] using (h i).1
    · rw [(h i).2, hupd, hfrozen i _ _ (hagree θ)]

/-- **`lem:delete`, probabilistic half (supremum form).** Under the hypotheses of
`delete_prob_lintegral`, the probability of `A` and the test is at most the supremum over the
frozen parameters of the mass of the test under the product of the comparison laws. -/
theorem delete_prob (S : Finset FactorIndex) {Y : S → Type*}
    [∀ i, MeasurableSpace (Y i)] {A : Set ParamSpace} (hA : MeasurableSet A)
    {Φ : ParamSpace → ∀ i : S, Y i} (hΦ : Measurable Φ) (good : S → Set FactorParam)
    (G : ∀ i : S, ParamSpace → FactorParam → Y i) (hG : ∀ i ω, Measurable (G i ω))
    (hfrozen : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' → G i ω = G i ω')
    (hcomp : ∀ ω ∈ A, ∀ i : S, ω i ∈ good i ∧ Φ ω i = G i ω (ω i))
    {T : Set (∀ i : S, Y i)} (hT : MeasurableSet T) :
    paramLaw (A ∩ Φ ⁻¹' T) ≤
      ⨆ ω', Measure.pi (fun i => (factorLaw.restrict (good i)).map (G i ω')) T := by
  refine (delete_prob_lintegral S hA hΦ good G hG hfrozen hcomp hT).trans ?_
  refine (lintegral_mono fun ω' =>
    le_iSup (fun ω' => Measure.pi (fun i => (factorLaw.restrict (good i)).map (G i ω')) T)
      ω').trans ?_
  simp

/-! ### Density form -/

/-- `Measure.pi` is monotone in its factors. -/
theorem measure_pi_mono {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ ν : ∀ i, Measure (X i)} (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  refine Measure.le_iff.2 fun T hT => ?_
  rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hT, toMeasure_apply _ _ hT]
  refine (OuterMeasure.le_pi.2 fun s _ => ?_) T
  exact (OuterMeasure.pi_pi_le _ s).trans (Finset.prod_le_prod fun i _ => h i (s i))

/-- `Measure.pi` of scaled σ-finite factors, with finite scalars. -/
theorem measure_pi_smul {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i => c i • ν i) = (∏ i, c i) • Measure.pi ν := by
  have : ∀ i, SigmaFinite (c i • ν i) := fun i => by
    rw [← ENNReal.coe_toNNReal (hc i), ← ENNReal.smul_def]
    infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

/-- **`lem:delete` with densities.** If, for every chosen factor and every value of the frozen
parameters, the comparison law is at most `c i • ν i` (finite `c i`, σ-finite `ν i`), then the
probability of `A` and the test is at most `(∏ c i) * Measure.pi ν T`. -/
theorem delete_prob_density (S : Finset FactorIndex) {Y : S → Type*}
    [∀ i, MeasurableSpace (Y i)] {A : Set ParamSpace} (hA : MeasurableSet A)
    {Φ : ParamSpace → ∀ i : S, Y i} (hΦ : Measurable Φ) (good : S → Set FactorParam)
    (G : ∀ i : S, ParamSpace → FactorParam → Y i) (hG : ∀ i ω, Measurable (G i ω))
    (hfrozen : ∀ i ω ω', AgreeOff (S : Set FactorIndex) ω ω' → G i ω = G i ω')
    (hcomp : ∀ ω ∈ A, ∀ i : S, ω i ∈ good i ∧ Φ ω i = G i ω (ω i))
    {T : Set (∀ i : S, Y i)} (hT : MeasurableSet T)
    (ν : ∀ i : S, Measure (Y i)) [∀ i, SigmaFinite (ν i)] (c : S → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞)
    (hdens : ∀ i ω', (factorLaw.restrict (good i)).map (G i ω') ≤ c i • ν i) :
    paramLaw (A ∩ Φ ⁻¹' T) ≤ (∏ i, c i) * Measure.pi ν T := by
  refine (delete_prob S hA hΦ good G hG hfrozen hcomp hT).trans (iSup_le fun ω' => ?_)
  calc Measure.pi (fun i => (factorLaw.restrict (good i)).map (G i ω')) T
      ≤ Measure.pi (fun i => c i • ν i) T := measure_pi_mono (fun i => hdens i ω') T
    _ = (∏ i, c i) * Measure.pi ν T := by
      rw [measure_pi_smul ν c hc, smul_apply, smul_eq_mul]

end TorusEoA
