import TorusEoA.ShortLemmaMain
import TorusEoA.ContractNetStatement

/-!
# `lem:contractnet` for almost every random pair (`p = 1/2`)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L859–885.

* `fwdL`, `fwdPos_eq_fwdL`, `S_eq_stretch_fwdL`, `norm_derT_le_of_S_le`: forward words as
  signed words; `S_n ≤ −an` bounds the sup norm of `D W d` by `√2 e^{−an}`.
* `FactorScheme.dist_fwdL_torusMap_le`, `norm_fwdL_derT_le`, `norm_sub_fwdL_derT_le`:
  positions and derivatives along forward words are Lipschitz in the base point, with constants
  `L^m` and `m L^{2m}` (uses the `C²` field `deriv_lip`).
* `exists_bundle_net`: a net of the bundle with mesh `2^{−l}` (torus) and `4 · 2^{−l}` (direction)
  and at most `9 · 16^l` points.
* **`FactorScheme.contractNet`**: `lem:contractnet` for almost every pair (Markov over the
  uniform letter tuples, union bound over the net, Borel–Cantelli over the scales).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace TorusEoA

/-! ### Forward words as signed words -/

/-- The forward signed word of a list of letters (first letter applied first). -/
def fwdL (w : List Bool) : List (Bool × Bool) := w.map fun b => (b, true)

@[simp] lemma length_fwdL (w : List Bool) : (fwdL w).length = w.length := by simp [fwdL]

lemma take_ofFn_prefix (ω : ℕ → Bool) {t n : ℕ} (h : t ≤ n) :
    (List.ofFn fun i : Fin n => ω i).take t = List.ofFn fun i : Fin t => ω i := by
  apply List.ext_getElem
  · simp [h]
  · intro k h1 h2
    simp

namespace ConservativePair

variable (F : ConservativePair)

lemma fwdPos_eq_fwdL (x : Torus) (ω : ℕ → Bool) (t : ℕ) :
    F.fwdPos x ω t = (F.signedCM (fwdL (List.ofFn fun i : Fin t => ω i))).torusMap x := by
  simp only [fwdPos, wordLoc, fwdWord, List.reverse_reverse, fwdL, List.map_ofFn]
  rfl

lemma derT_comp_cn (g f : ConservativeMap) (q : Torus) :
    (g.comp f).derT q = (g.derT (f.torusMap q)).comp (f.derT q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show fderiv ℝ (g.toFun ∘ f.toFun) x =
      (fderiv ℝ g.toFun (f.toFun x)).comp (fderiv ℝ f.toFun x)
    exact fderiv_comp x ((g.contDiff_toFun.differentiable (by norm_num)) _)
      ((f.contDiff_toFun.differentiable (by norm_num)) _)

lemma torusMap_comp_cn (g f : ConservativeMap) (q : Torus) :
    (g.comp f).torusMap q = g.torusMap (f.torusMap q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

lemma signedCM_fwdL_cons (b : Bool) (w : List Bool) :
    F.signedCM (fwdL (b :: w)) = (F.signedCM (fwdL w)).comp (F.sel b) := by
  simp [fwdL, signedCM, letterCM]

lemma wordStretch_eq_stretch_fwdL (w : List Bool) (q : Torus) (d : Dir) :
    F.wordStretch w (q, d) = stretch ((F.signedCM (fwdL w)).derT q) d := by
  induction w generalizing q d with
  | nil =>
    have : (F.signedCM (fwdL [])).derT q = ContinuousLinearMap.id ℝ R2 := by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        show fderiv ℝ id x = _
        exact fderiv_id
    rw [this]
    simp only [wordStretch, stretch, ContinuousLinearMap.id_apply]
    rw [div_self (euclNorm_pos (Dir.ne_zero d)).ne', Real.log_one]
  | cons b w ih =>
    have hd := Dir.ne_zero d
    have hD : (F.sel b).derT q d ≠ 0 := (F.sel b).derT_apply_ne_zero q hd
    have hW : (F.signedCM (fwdL w)).derT ((F.sel b).torusMap q) ((F.sel b).derT q d) ≠ 0 :=
      (F.signedCM (fwdL w)).derT_apply_ne_zero _ hD
    rw [signedCM_fwdL_cons, derT_comp_cn, stretch_comp _ _ _ hd hD hW]
    change (F.sel b).gamma (q, d) +
      F.wordStretch w ((F.sel b).torusMap q, toDir _ hD) = _
    rw [ih]
    congr 1
    rw [coe_toDir]
    exact stretch_smul _ _ (inv_pos.mpr (norm_pos_iff.mpr hD)).ne'

/-- `S_n ≤ −an` bounds the sup norm of `D W d` by `√2 e^{−an}`. -/
lemma norm_derT_le_of_S_le {n : ℕ} {z : Bundle} {ω : ℕ → Bool} {c : ℝ} (h : F.S n z ω ≤ c) :
    ‖(F.signedCM (fwdL (List.ofFn fun i : Fin n => ω i))).derT z.1 z.2‖ ≤
      Real.sqrt 2 * Real.exp c := by
  set M := (F.signedCM (fwdL (List.ofFn fun i : Fin n => ω i))).derT z.1
  have hS : F.S n z ω = stretch M z.2 := F.wordStretch_eq_stretch_fwdL _ z.1 z.2
  have hd := Dir.ne_zero z.2
  have hMd : M z.2 ≠ 0 := ConservativeMap.derT_apply_ne_zero _ _ hd
  have h1 := euclNorm_pos hd
  have h2 := euclNorm_pos hMd
  rw [hS, stretch, Real.log_le_iff_le_exp (by positivity), div_le_iff₀ h1] at h
  have hdn : ‖(z.2 : R2)‖ = 1 := by simp
  have h3 : euclNorm (z.2 : R2) ≤ Real.sqrt 2 := by
    have := euclNorm_le_sqrt_two_mul_norm (z.2 : R2)
    rwa [hdn, mul_one] at this
  calc ‖M z.2‖ ≤ euclNorm (M z.2) := norm_le_euclNorm _
    _ ≤ Real.exp c * euclNorm (z.2 : R2) := h
    _ ≤ Real.exp c * Real.sqrt 2 := by gcongr
    _ = Real.sqrt 2 * Real.exp c := mul_comm _ _

lemma S_eq_stretch_fwdL (n : ℕ) (z : Bundle) (ω : ℕ → Bool) :
    F.S n z ω = stretch ((F.signedCM (fwdL (List.ofFn fun i : Fin n => ω i))).derT z.1) z.2 :=
  F.wordStretch_eq_stretch_fwdL _ z.1 z.2

end ConservativePair

/-! ### Lipschitz bounds along forward words -/

namespace FactorScheme

variable (Sc : FactorScheme)

theorem dist_sel_torusMap_le (ω : ParamSpace) (g : Bool) (a b : Torus) :
    dist (((Sc.pair ω).sel g).torusMap a) (((Sc.pair ω).sel g).torusMap b) ≤
      Sc.L * dist a b := by
  set h := (Sc.pair ω).sel g
  induction a using QuotientAddGroup.induction_on with
  | H p =>
  induction b using QuotientAddGroup.induction_on with
  | H p' =>
  obtain ⟨n, hn⟩ := exists_rep_dist_eq p p'
  have hdiff : ∀ z ∈ (Set.univ : Set R2), DifferentiableAt ℝ h.toFun z := fun z _ =>
    (h.contDiff_toFun.differentiable (by norm_num)) z
  have hbd : ∀ z ∈ (Set.univ : Set R2), ‖fderiv ℝ h.toFun z‖ ≤ Sc.L := fun z _ => by
    rw [← ConservativeMap.derT_tproj]
    exact (Sc.bound ω g (tproj z)).1
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (Set.mem_univ p)
    (Set.mem_univ (p' + lat n))
  have e1 : h.torusMap (tproj p') = tproj (h.toFun (p' + lat n)) := by
    rw [← ConservativeMap.torusMap_tproj, tproj_add_lat]
  rw [ConservativeMap.torusMap_tproj, e1]
  calc dist (tproj (h.toFun p)) (tproj (h.toFun (p' + lat n)))
      ≤ dist (h.toFun p) (h.toFun (p' + lat n)) := by
        rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
        exact QuotientAddGroup.norm_mk_le_norm
    _ ≤ Sc.L * dist p (p' + lat n) := by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, norm_sub_rev p]
        exact hmv
    _ = Sc.L * dist (tproj p) (tproj p') := by rw [hn]

lemma one_le_L : 1 ≤ Sc.L := by linarith [Sc.hL]

theorem dist_fwdL_torusMap_le (ω : ParamSpace) (w : List Bool) (a b : Torus) :
    dist (((Sc.pair ω).signedCM (fwdL w)).torusMap a) (((Sc.pair ω).signedCM (fwdL w)).torusMap b)
      ≤ Sc.L ^ w.length * dist a b := by
  induction w generalizing a b with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    induction a using QuotientAddGroup.induction_on with
    | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y => exact le_rfl
  | cons c w ih =>
    rw [ConservativePair.signedCM_fwdL_cons, ConservativePair.torusMap_comp_cn,
      ConservativePair.torusMap_comp_cn, List.length_cons, pow_succ, mul_assoc]
    refine (ih _ _).trans ?_
    gcongr
    · exact pow_nonneg (by linarith [Sc.one_le_L]) _
    · exact Sc.dist_sel_torusMap_le ω c a b

theorem norm_fwdL_derT_le (ω : ParamSpace) (w : List Bool) (a : Torus) :
    ‖((Sc.pair ω).signedCM (fwdL w)).derT a‖ ≤ Sc.L ^ w.length := by
  induction w generalizing a with
  | nil =>
    have : ((Sc.pair ω).signedCM (fwdL [])).derT a = ContinuousLinearMap.id ℝ R2 := by
      induction a using QuotientAddGroup.induction_on with
      | H x =>
        show fderiv ℝ id x = _
        exact fderiv_id
    rw [this]
    simp
  | cons c w ih =>
    rw [ConservativePair.signedCM_fwdL_cons, ConservativePair.derT_comp_cn, List.length_cons,
      pow_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (ih _) (Sc.bound ω c a).1 (norm_nonneg _)
      (pow_nonneg (by linarith [Sc.one_le_L]) _)

theorem norm_sub_fwdL_derT_le (ω : ParamSpace) (w : List Bool) (a b : Torus) :
    ‖((Sc.pair ω).signedCM (fwdL w)).derT a - ((Sc.pair ω).signedCM (fwdL w)).derT b‖ ≤
      (w.length : ℝ) * Sc.L ^ (2 * w.length) * dist a b := by
  have hL1 := Sc.one_le_L
  have hL0 : 0 ≤ Sc.L := by linarith
  induction w generalizing a b with
  | nil =>
    have : ∀ a : Torus, ((Sc.pair ω).signedCM (fwdL [])).derT a = ContinuousLinearMap.id ℝ R2 := by
      intro a
      induction a using QuotientAddGroup.induction_on with
      | H x =>
        show fderiv ℝ id x = _
        exact fderiv_id
    simp [this]
  | cons c w ih =>
    rw [ConservativePair.signedCM_fwdL_cons, ConservativePair.derT_comp_cn,
      ConservativePair.derT_comp_cn, List.length_cons]
    set h := (Sc.pair ω).sel c
    set W := (Sc.pair ω).signedCM (fwdL w)
    have e : (W.derT (h.torusMap a)).comp (h.derT a) - (W.derT (h.torusMap b)).comp (h.derT b) =
        (W.derT (h.torusMap a) - W.derT (h.torusMap b)).comp (h.derT a) +
          (W.derT (h.torusMap b)).comp (h.derT a - h.derT b) := by
      ext v; simp
    rw [e]
    have hd0 : 0 ≤ dist a b := dist_nonneg
    have h1 : ‖(W.derT (h.torusMap a) - W.derT (h.torusMap b)).comp (h.derT a)‖ ≤
        (w.length : ℝ) * Sc.L ^ (2 * w.length) * (Sc.L * dist a b) * Sc.L := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      · refine (ih _ _).trans ?_
        gcongr
        exact Sc.dist_sel_torusMap_le ω c a b
      · exact (Sc.bound ω c a).1
    have h2 : ‖(W.derT (h.torusMap b)).comp (h.derT a - h.derT b)‖ ≤
        Sc.L ^ w.length * (Sc.L * dist a b) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      · exact Sc.norm_fwdL_derT_le ω w _
      · exact Sc.deriv_lip ω c a b
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hp : Sc.L ^ w.length ≤ Sc.L ^ (2 * w.length) * Sc.L :=
      (pow_le_pow_right₀ hL1 (by omega)).trans (le_mul_of_one_le_right (by positivity) hL1)
    have hp' : Sc.L ^ (2 * (w.length + 1)) = Sc.L ^ (2 * w.length) * Sc.L * Sc.L := by ring
    rw [hp']
    push_cast
    have : 0 ≤ Sc.L ^ (2 * w.length) * Sc.L := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hL0 hd0)]


/-! ### The relaxed event and the transfer to a nearby bundle point -/

/-- The event of `short_lemma` (privacy at `τ/2`, contraction `3 e^{−an}`) for the letter tuple
`u` at the bundle point `z`, as a set of parameters. -/
def relaxedSet (B : ℝ) (J K : ℕ) (a η : ℝ) {q : ℕ} (r : ℕ) (z : Bundle)
    (u : Fin q → Fin (3 ^ r) → Bool) : Set ParamSpace :=
  {ω | ∀ p, ∃ t, 1 ≤ t ∧ t ≤ ⌊η * (3 : ℝ) ^ r⌋₊ ∧
          ∀ p' k, k ≤ (fwdL (List.ofFn (u p'))).length → (p', k) ≠ (p, t) →
            ConservativePair.treeDelta B J r (K * r) / 16 / 2 <
              dist (((Sc.pair ω).signedCM ((fwdL (List.ofFn (u p))).take t)).torusMap z.1)
                (((Sc.pair ω).signedCM ((fwdL (List.ofFn (u p'))).take k)).torusMap z.1)} ∩
        {ω | ∀ p, ‖((Sc.pair ω).signedCM (fwdL (List.ofFn (u p)))).derT z.1 z.2‖ ≤
          3 * Real.exp (-a * 3 ^ r)}

lemma take_fwdL_prefix (ω : ℕ → Bool) {t n : ℕ} (h : t ≤ n) :
    (fwdL (List.ofFn (prefixMap n ω))).take t = fwdL (List.ofFn fun i : Fin t => ω i) := by
  rw [fwdL, ← List.map_take]
  exact congrArg _ (take_ofFn_prefix ω h)

/-- **Transfer.** If the tuple `ωs` lies in the event of `lem:contractnet` at `z` and `z'` is
`ρ`-close to `z` with `L^n ρ ≤ τ/4` and `(L^n + n L^{2n}) ρ ≤ e^{−an}`, then the parameter lies in
the relaxed event at `z'` for the letter tuple of `ωs`. -/
theorem mem_relaxedSet_of_mem (ω : ParamSpace) {B : ℝ} {J K : ℕ} {a η : ℝ} (hη1 : η ≤ 1)
    {q r : ℕ} {z z' : Bundle} {ρ : ℝ} (hρ1 : dist z'.1 z.1 ≤ ρ)
    (hρ2 : ‖(z'.2 : R2) - z.2‖ ≤ ρ)
    (hpos : Sc.L ^ (3 ^ r) * ρ ≤ ConservativePair.treeDelta B J r (K * r) / 16 / 4)
    (hder : (Sc.L ^ (3 ^ r) + ((3 ^ r : ℕ) : ℝ) * Sc.L ^ (2 * 3 ^ r)) * ρ ≤
      Real.exp (-a * 3 ^ r))
    (ωs : Fin q → ℕ → Bool) (h : ωs ∈ (Sc.pair ω).ContractEvent B J K a η q r z) :
    ω ∈ Sc.relaxedSet B J K a η r z' (fun p => prefixMap (3 ^ r) (ωs p)) := by
  have hL1 := Sc.one_le_L
  have hρ0 : 0 ≤ ρ := (dist_nonneg).trans hρ1
  set τ := ConservativePair.treeDelta B J r (K * r) / 16 with hτ
  set n := 3 ^ r with hn
  have hn' : ((3 : ℝ) ^ r) = (n : ℝ) := by rw [hn]; push_cast; ring
  -- positions move by at most `τ/4`
  have hmove : ∀ (p : Fin q) (t : ℕ), t ≤ n →
      dist (((Sc.pair ω).signedCM ((fwdL (List.ofFn (prefixMap n (ωs p)))).take t)).torusMap z'.1)
        ((Sc.pair ω).fwdPos z.1 (ωs p) t) ≤ τ / 4 := by
    intro p t ht
    rw [take_fwdL_prefix _ ht, ConservativePair.fwdPos_eq_fwdL]
    refine (Sc.dist_fwdL_torusMap_le ω _ _ _).trans ?_
    rw [List.length_ofFn]
    calc Sc.L ^ t * dist z'.1 z.1 ≤ Sc.L ^ n * ρ := by
          gcongr
      _ ≤ τ / 4 := hpos
  have htn : ⌊η * (3 : ℝ) ^ r⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    rw [hn']
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  refine ⟨fun p => ?_, fun p => ?_⟩
  · obtain ⟨⟨t, ht1, ht2, hpriv⟩, -⟩ := h p
    refine ⟨t, ht1, ht2, fun p' k hk hne => ?_⟩
    simp only [length_fwdL, List.length_ofFn] at hk
    have h1 := hpriv p' k hk hne
    have h2 := hmove p t (ht2.trans htn)
    have h3 := hmove p' k hk
    have := dist_triangle4 ((Sc.pair ω).fwdPos z.1 (ωs p) t)
      (((Sc.pair ω).signedCM ((fwdL (List.ofFn (prefixMap n (ωs p)))).take t)).torusMap z'.1)
      (((Sc.pair ω).signedCM ((fwdL (List.ofFn (prefixMap n (ωs p')))).take k)).torusMap z'.1)
      ((Sc.pair ω).fwdPos z.1 (ωs p') k)
    rw [dist_comm] at h2
    have hτ0 : 0 < τ := by rw [hτ]; exact div_pos (shortDelta_pos B J r (K * r)) (by norm_num)
    linarith
  · obtain ⟨-, hS⟩ := h p
    have h0 := (Sc.pair ω).norm_derT_le_of_S_le hS
    set W := (Sc.pair ω).signedCM (fwdL (List.ofFn fun i : Fin n => ωs p i))
    show ‖W.derT z'.1 z'.2‖ ≤ 3 * Real.exp (-a * 3 ^ r)
    have hd1 : ‖(z'.2 : R2)‖ = 1 := by simp
    have e : W.derT z'.1 z'.2 = W.derT z.1 z.2 + W.derT z.1 ((z'.2 : R2) - z.2) +
        (W.derT z'.1 - W.derT z.1) z'.2 := by
      simp only [map_sub, sub_apply]
      abel
    have hA : ‖W.derT z.1 ((z'.2 : R2) - z.2)‖ ≤ Sc.L ^ n * ρ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have := Sc.norm_fwdL_derT_le ω (List.ofFn fun i : Fin n => ωs p i) z.1
      rw [List.length_ofFn] at this
      exact mul_le_mul this hρ2 (norm_nonneg _) (by positivity)
    have hB' : ‖(W.derT z'.1 - W.derT z.1) z'.2‖ ≤ (n : ℝ) * Sc.L ^ (2 * n) * ρ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hd1, mul_one]
      have := Sc.norm_sub_fwdL_derT_le ω (List.ofFn fun i : Fin n => ωs p i) z'.1 z.1
      rw [List.length_ofFn] at this
      refine this.trans ?_
      gcongr
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hE := Real.exp_pos (-a * 3 ^ r)
    rw [e]
    have : ‖W.derT z.1 z.2 + W.derT z.1 ((z'.2 : R2) - z.2) + (W.derT z'.1 - W.derT z.1) z'.2‖ ≤
        ‖W.derT z.1 z.2‖ + ‖W.derT z.1 ((z'.2 : R2) - z.2)‖ + ‖(W.derT z'.1 - W.derT z.1) z'.2‖ :=
      norm_add₃_le
    have h0' : ‖W.derT z.1 z.2‖ ≤ 2 * Real.exp (-a * 3 ^ r) := by
      refine h0.trans ?_
      rw [hn'] at *
      gcongr
    rw [add_mul] at hder
    simp only [hn, Nat.cast_pow, Nat.cast_ofNat] at h0' hder hA hB' this ⊢
    linarith

/-- **Markov over the letter tuples.** -/
theorem measure_count_ge_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [Fintype ι]
    (A : ι → Set α) (S : α → Finset ι) (hS : ∀ x i, i ∈ S x → x ∈ A i) (w : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    μ {x | c ≤ w * ((S x).card : ℝ≥0∞)} ≤ (w * ∑ i, μ (A i)) / c := by
  classical
  set f : α → ℝ≥0∞ := fun x => ∑ i, w * (toMeasurable μ (A i)).indicator 1 x
  have hf : Measurable f := Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator (measurableSet_toMeasurable μ (A i))).const_mul w
  have hsub : {x | c ≤ w * ((S x).card : ℝ≥0∞)} ⊆ {x | c ≤ f x} := by
    intro x hx
    refine le_trans (show c ≤ w * ((S x).card : ℝ≥0∞) from hx) ?_
    simp only [f]
    rw [← Finset.mul_sum]
    gcongr
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    calc ∑ i ∈ S x, ((1 : ℕ) : ℝ≥0∞) = ∑ i ∈ S x, (toMeasurable μ (A i)).indicator 1 x := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Set.indicator_of_mem (subset_toMeasurable μ (A i) (hS x i hi))]
          simp
      _ ≤ ∑ i, (toMeasurable μ (A i)).indicator 1 x :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hf.aemeasurable hc hc').trans ?_)
  gcongr
  simp only [f]
  rw [lintegral_finsetSum _ fun i _ =>
    (measurable_one.indicator (measurableSet_toMeasurable μ (A i))).const_mul w, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_toMeasurable μ (A i))),
    lintegral_indicator_one (measurableSet_toMeasurable μ (A i)), measure_toMeasurable]

end FactorScheme

/-- The tuple law of the set of tuples whose letter prefixes lie in `U`. -/
theorem pi_bernoulli_prefix_mem_le {q n : ℕ} (U : Finset (Fin q → Fin n → Bool)) :
    (Measure.pi fun _ : Fin q => bernoulli) {ωs | (fun p => prefixMap n (ωs p)) ∈ U} ≤
      U.card * (2⁻¹ : ℝ≥0∞) ^ (n * q) := by
  have hset : {ωs : Fin q → ℕ → Bool | (fun p => prefixMap n (ωs p)) ∈ U} ⊆
      ⋃ u ∈ U, Set.pi univ (fun p => prefixMap n ⁻¹' {u p}) := by
    intro ωs h
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_preimage,
      Set.mem_singleton_iff, true_implies]
    exact ⟨_, h, fun p => rfl⟩
  refine (measure_mono hset).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have : ∀ u ∈ U, (Measure.pi fun _ : Fin q => bernoulli)
      (Set.pi univ fun p => prefixMap n ⁻¹' {u p}) = (2⁻¹ : ℝ≥0∞) ^ (n * q) := by
    intro u _
    rw [Measure.pi_pi]
    simp [bernoulli_prefix_preimage, Finset.prod_const, ← pow_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

/-! ### Nets of the bundle -/

/-- Grid point of `[−1,1]²` with spacing `1/N`. -/
noncomputable def gridPt (N : ℕ) (c : Fin (2 * N + 1) × Fin (2 * N + 1)) : R2 :=
  fun k => ((if k = 0 then c.1 else c.2 : Fin (2 * N + 1)) : ℕ) / (N : ℝ) - 1

lemma exists_gridPt (N : ℕ) (hN : 1 ≤ N) (v : R2) (hv : ‖v‖ ≤ 1) :
    ∃ c, ‖v - gridPt N c‖ ≤ 1 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ∀ k, 0 ≤ (N : ℝ) * (v k + 1) ∧ (N : ℝ) * (v k + 1) ≤ 2 * N := by
    intro k
    have := (norm_le_pi_norm v k).trans hv
    rw [Real.norm_eq_abs, abs_le] at this
    constructor <;> nlinarith
  have hlt : ∀ k, ⌊(N : ℝ) * (v k + 1)⌋₊ < 2 * N + 1 := by
    intro k
    have := Nat.floor_le_floor (hk k).2
    rw [show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this
    omega
  refine ⟨(⟨_, hlt 0⟩, ⟨_, hlt 1⟩), ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have hcoord : gridPt N (⟨_, hlt 0⟩, ⟨_, hlt 1⟩) k = (⌊(N : ℝ) * (v k + 1)⌋₊ : ℝ) / N - 1 := by
    fin_cases k <;> simp [gridPt]
  rw [Pi.sub_apply, hcoord, Real.norm_eq_abs]
  have h1 := Nat.floor_le (hk k).1
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * (v k + 1))
  have e : v k - ((⌊(N : ℝ) * (v k + 1)⌋₊ : ℝ) / N - 1) =
      ((N : ℝ) * (v k + 1) - ⌊(N : ℝ) * (v k + 1)⌋₊) / N := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hN0, div_le_div_iff_of_pos_right hN0, abs_le]
  constructor <;> linarith

/-- **A net of the bundle**: mesh `2^{−l}` in the torus, `2 · 2^{−l}` in the direction, and at
most `9 · 16^l` points. -/
theorem exists_bundle_net (l : ℕ) : ∃ T : Finset Bundle, (T.card : ℝ) ≤ 9 * 16 ^ l ∧
    ∀ z : Bundle, ∃ z' ∈ T, dist z'.1 z.1 ≤ (2⁻¹ : ℝ) ^ l ∧
      ‖(z'.2 : R2) - z.2‖ ≤ 2 * (2⁻¹ : ℝ) ^ l := by
  classical
  set N := 2 ^ l with hNdef
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hNr : (1 / (N : ℝ)) = (2⁻¹ : ℝ) ^ l := by simp [N, inv_pow]
  have hone : (fun _ : Fin 2 => (1 : ℝ)) ∈ Metric.sphere (0 : R2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by simp) ?_
    have := norm_le_pi_norm (fun _ : Fin 2 => (1 : ℝ)) 0
    simp at this ⊢
  let d₀ : Dir := ⟨_, hone⟩
  let pick : Fin (2 * N + 1) × Fin (2 * N + 1) → Dir := fun c =>
    if h : ∃ d : Dir, ‖(d : R2) - gridPt N c‖ ≤ 1 / N then h.choose else d₀
  let TT : Finset Torus := Finset.univ.image
    fun c : Fin (2 ^ l) × Fin (2 ^ l) => tproj (FactorIndex.mk true l c).centre
  let TD : Finset Dir := Finset.univ.image pick
  refine ⟨TT ×ˢ TD, ?_, ?_⟩
  · have h1 : TT.card ≤ 2 ^ l * 2 ^ l := by
      refine Finset.card_image_le.trans ?_
      simp
    have h2 : TD.card ≤ (2 * N + 1) * (2 * N + 1) := by
      refine Finset.card_image_le.trans ?_
      simp
    have h3 : (TT ×ˢ TD).card ≤ 9 * 16 ^ l := by
      rw [Finset.card_product]
      have h16 : 16 ^ l = N * N * (N * N) := by
        rw [hNdef, ← mul_pow, ← mul_pow]
        norm_num
      have hN3 : 2 * N + 1 ≤ 3 * N := by omega
      calc TT.card * TD.card ≤ (N * N) * ((2 * N + 1) * (2 * N + 1)) := Nat.mul_le_mul h1 h2
        _ ≤ (N * N) * ((3 * N) * (3 * N)) := by gcongr
        _ = 9 * 16 ^ l := by rw [h16]; ring
    exact_mod_cast h3
  · intro z
    obtain ⟨c, hc⟩ := exists_core_centre z.1 true l
    have hz2 : ‖(z.2 : R2)‖ ≤ 1 := by simp
    obtain ⟨g, hg⟩ := exists_gridPt N hN z.2 hz2
    have hex : ∃ d : Dir, ‖(d : R2) - gridPt N g‖ ≤ 1 / N := ⟨z.2, hg⟩
    refine ⟨(tproj (FactorIndex.mk true l c).centre, pick g), Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _
        (Finset.mem_univ _)⟩, ?_, ?_⟩
    · rw [dist_comm]
      exact hc
    · have hp : ‖((pick g : Dir) : R2) - gridPt N g‖ ≤ 1 / N := by
        simp only [pick, hex, ↓reduceDIte]
        exact hex.choose_spec
      calc ‖((pick g : Dir) : R2) - z.2‖
          = ‖(((pick g : Dir) : R2) - gridPt N g) - ((z.2 : R2) - gridPt N g)‖ := by
            congr 1; abel
        _ ≤ ‖((pick g : Dir) : R2) - gridPt N g‖ + ‖(z.2 : R2) - gridPt N g‖ := norm_sub_le _ _
        _ ≤ 1 / N + 1 / N := add_le_add hp hg
        _ = 2 * (2⁻¹ : ℝ) ^ l := by rw [hNr]; ring

/-! ### Scales -/

/-- `32 e^{−3^r} ≤ δ_{Kr}` for large `r` (eq:order). -/
theorem eventually_exp_neg_le_treeDelta {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) :
    ∀ᶠ r : ℕ in atTop,
      32 * Real.exp (-(3 : ℝ) ^ r) ≤ ConservativePair.treeDelta B J r (K * r) := by
  have hsq3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hsq3
  have hpos : (0 : ℝ) < 1 / (B + 6) := by positivity
  filter_upwards [ht.eventually (ge_mem_nhds hpos), eventually_ge_atTop 1] with r hr hr1
  simp only [pow_one] at hr
  set u : ℝ := Real.sqrt 3 ^ r with hu
  have hu1 : 1 ≤ u := one_le_pow₀ hsq3.le
  have hu0 : 0 < u := by linarith
  have hnu : (3 : ℝ) ^ r = u * u := by
    rw [hu, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hm := pow_ceil_le_sqrt_three hB hJ hBKJ r
  rw [← hu] at hm
  have hru : (r : ℝ) * (B + 6) ≤ u := by
    have := (div_le_div_iff₀ hu0 (by linarith : (0 : ℝ) < B + 6)).1 hr
    linarith
  have h32 : (32 : ℝ) ≤ Real.exp 6 := by
    have := Real.add_one_le_exp 1
    have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
    nlinarith [pow_le_pow_left₀ (by norm_num) h2 6]
  rw [ConservativePair.treeDelta]
  calc 32 * Real.exp (-(3 : ℝ) ^ r) ≤ Real.exp 6 * Real.exp (-(3 : ℝ) ^ r) := by gcongr
    _ = Real.exp (6 - (3 : ℝ) ^ r) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(r : ℝ) * B ^ ((K * r + J - 1) / J)) := by
      apply Real.exp_le_exp.2
      have hB0 : 0 ≤ B := by linarith
      have h1 : (r : ℝ) * B ^ ((K * r + J - 1) / J) ≤ r * (B * u) :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      rw [hnu]
      nlinarith

/-- `4 L^{3n} H^{−n} ≤ e^{−An} e^{−n}` when `4 L³ e^{A+1} ≤ H`. -/
lemma mesh_bound {L A H : ℝ} (hL : 0 < L) (hX : L ^ 3 * Real.exp (A + 1) * 4 ≤ H) {n : ℕ}
    (hn : 1 ≤ n) : 4 * (L ^ (3 * n) * H⁻¹ ^ n) ≤ Real.exp (-A * n) * Real.exp (-n) := by
  have hE := Real.exp_pos (A + 1)
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hX
  have h1 : L ^ 3 * H⁻¹ ≤ (Real.exp (A + 1))⁻¹ * 4⁻¹ := by
    have hP : 0 < Real.exp (A + 1) * 4 := by positivity
    rw [← mul_inv, ← div_eq_mul_inv, div_le_iff₀ hH]
    calc L ^ 3 = (Real.exp (A + 1) * 4)⁻¹ * (L ^ 3 * (Real.exp (A + 1) * 4)) := by
          rw [mul_left_comm, inv_mul_cancel₀ hP.ne', mul_one]
      _ ≤ (Real.exp (A + 1) * 4)⁻¹ * H := by
          gcongr
          linarith
  have h2 : L ^ (3 * n) * H⁻¹ ^ n ≤ ((Real.exp (A + 1))⁻¹ * 4⁻¹) ^ n := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 n
  have h3 : ((Real.exp (A + 1))⁻¹ * 4⁻¹) ^ n ≤ Real.exp (-(A + 1) * n) * 4⁻¹ := by
    rw [mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
    have : (4⁻¹ : ℝ) ^ n ≤ 4⁻¹ := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [show (n : ℝ) * -(A + 1) = -(A + 1) * n by ring]
    gcongr
  have e : Real.exp (-A * n) * Real.exp (-n) = Real.exp (-(A + 1) * n) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  linarith [Real.exp_pos (-(A + 1) * n)]


/-! ### Markov, union bound and Borel–Cantelli -/

namespace FactorScheme

variable (Sc : FactorScheme)

open Classical in
/-- The letter tuples whose relaxed event at `z` contains the parameter `ω`. -/
noncomputable def goodTuples (B : ℝ) (J K : ℕ) (a η : ℝ) (q r : ℕ) (z : Bundle)
    (ω : ParamSpace) : Finset (Fin q → Fin (3 ^ r) → Bool) :=
  Finset.univ.filter fun u => ω ∈ Sc.relaxedSet B J K a η r z u

lemma mem_goodTuples {B : ℝ} {J K : ℕ} {a η : ℝ} {q r : ℕ} {z : Bundle} {ω : ParamSpace}
    {u : Fin q → Fin (3 ^ r) → Bool} :
    u ∈ Sc.goodTuples B J K a η q r z ω ↔ ω ∈ Sc.relaxedSet B J K a η r z u := by
  simp [goodTuples]

/-- **One scale.** For `r ≥ r₀` (`short_lemma`) and any finite set `T` of bundle points, the
probability that some `z' ∈ T` has a fraction `≥ e^{−aqn/2}` of good letter tuples is at most
`|T| e^{−aqn/2}`. -/
theorem paramLaw_bad_le {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hηL : η * Real.log Sc.L < a / 4) (q : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ T : Finset Bundle,
      paramLaw {ω | ∃ z' ∈ T, ENNReal.ofReal (Real.exp (-a * q * 3 ^ r / 2)) ≤
        (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) * ((Sc.goodTuples B J K a η q r z' ω).card : ℝ≥0∞)} ≤
      T.card * ENNReal.ofReal (Real.exp (-a * q * 3 ^ r / 2)) := by
  obtain ⟨r₀, hr₀⟩ := Sc.short_lemma hB hJ hBKJ ha hη hη2 hηL (c₀ := 3) (by norm_num) q
  refine ⟨r₀, fun r hr T => ?_⟩
  set c := ENNReal.ofReal (Real.exp (-a * q * 3 ^ r / 2)) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have hc' : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set E := ENNReal.ofReal (Real.exp (-a * q * 3 ^ r)) with hEdef
  have hEc : E = c * c := by
    rw [hEdef, hcdef, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hcard : ((Fintype.card (Fin q → Fin (3 ^ r) → Bool) : ℕ) : ℝ≥0∞) *
      (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) = 1 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hone : ∀ z' : Bundle, paramLaw {ω | c ≤ (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) *
      ((Sc.goodTuples B J K a η q r z' ω).card : ℝ≥0∞)} ≤ c := by
    intro z'
    refine (measure_count_ge_le paramLaw (Sc.relaxedSet B J K a η r z') _
      (fun x u hu => Sc.mem_goodTuples.1 hu) _ hc hc').trans ?_
    have hsum : ∑ u, paramLaw (Sc.relaxedSet B J K a η r z' u) ≤
        ∑ _u : Fin q → Fin (3 ^ r) → Bool, E :=
      Finset.sum_le_sum fun u _ => hr₀ r hr z' (fun p => fwdL (List.ofFn (u p))) (by simp)
        (by simp [fwdL])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    calc ((2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) * ∑ u, paramLaw (Sc.relaxedSet B J K a η r z' u)) / c
        ≤ ((2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) *
            ((Fintype.card (Fin q → Fin (3 ^ r) → Bool) : ℝ≥0∞) * E)) / c := by gcongr
      _ = E / c := by rw [← mul_assoc, mul_comm ((2⁻¹ : ℝ≥0∞) ^ _), hcard, one_mul]
      _ = c := by rw [hEc, ENNReal.mul_div_cancel_right hc hc']
  have hU : {ω | ∃ z' ∈ T, c ≤ (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) *
      ((Sc.goodTuples B J K a η q r z' ω).card : ℝ≥0∞)} = ⋃ z' ∈ T, {ω | c ≤
        (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) * ((Sc.goodTuples B J K a η q r z' ω).card : ℝ≥0∞)} := by
    ext ω
    simp
  rw [hU]
  calc paramLaw (⋃ z' ∈ T, {ω | c ≤ (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) *
        ((Sc.goodTuples B J K a η q r z' ω).card : ℝ≥0∞)})
      ≤ ∑ z' ∈ T, paramLaw {ω | c ≤ (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) *
        ((Sc.goodTuples B J K a η q r z' ω).card : ℝ≥0∞)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z' ∈ T, c := Finset.sum_le_sum fun z' _ => hone z'
    _ = T.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

end FactorScheme

/-! ### `lem:contractnet` -/

/-- **`lem:contractnet`** (L859–885) at `p = 1/2`, for almost every random pair. Fix `a > 0`,
`0 < η < 1/2` with `η log L < a/4`, and the scales `n = 3^r`, `k = K r`, `τ = δ_k / 16`
(`B ≥ 1`, `J ≥ 1`, `B^{2K} ≤ 3^J`). There is a number `q` of paths such that for almost every
parameter, the probability (over `q` independent forward words) that every path has an early
vertex private at radius `τ` and every path contracts `z` to `S_n ≤ −an` tends to zero, uniformly
in the bundle point `z`. -/
theorem FactorScheme.contractNet (Sc : FactorScheme) {B : ℝ} (hB : 1 ≤ B) {K J : ℕ}
    (hJ : 1 ≤ J) (hBKJ : B ^ (2 * K) ≤ 3 ^ J) {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hη2 : η < 1 / 2) (hηL : η * Real.log Sc.L < a / 4) :
    ∃ q : ℕ, ∀ᵐ ω ∂paramLaw, (Sc.pair ω).ContractNetHolds B J K a η q := by
  have hL0 : 0 < Sc.L := by linarith [Sc.hL]
  have hL1 := Sc.one_le_L
  have hη1 : η ≤ 1 := by linarith
  -- the mesh exponent `H`: the net at scale `r` has mesh `2^{−H n}`
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt (Sc.L ^ 3 * Real.exp (a + 1) * 4)
    (by norm_num : (1 : ℝ) < 2)
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  -- the number of paths: `aq/2 ≥ H log 16 + 1`
  set q : ℕ := ⌈2 * (H * Real.log 16 + 1) / a⌉₊ with hq
  have hq' : (H : ℝ) * Real.log 16 + 1 ≤ a * q / 2 := by
    have := Nat.le_ceil (2 * (H * Real.log 16 + 1) / a)
    rw [← hq, div_le_iff₀ ha] at this
    linarith
  refine ⟨q, ?_⟩
  obtain ⟨r₀, hr₀⟩ := Sc.paramLaw_bad_le hB hJ hBKJ ha hη hη2 hηL q
  choose T hTcard hTcov using exists_bundle_net
  set c : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-a * q * 3 ^ r / 2)) with hcdef
  set Bad : ℕ → Set ParamSpace := fun r => if r₀ ≤ r then {ω | ∃ z' ∈ T (H * 3 ^ r),
    c r ≤ (2⁻¹ : ℝ≥0∞) ^ (3 ^ r * q) * ((Sc.goodTuples B J K a η q r z' ω).card : ℝ≥0∞)}
    else ∅ with hBaddef
  have hBad : ∀ r, paramLaw (Bad r) ≤ ENNReal.ofReal (9 * Real.exp (-(r : ℝ))) := by
    intro r
    by_cases hr : r₀ ≤ r
    · simp only [Bad, hr, ↓reduceIte]
      refine (hr₀ r hr _).trans ?_
      have h1 : ((T (H * 3 ^ r)).card : ℝ≥0∞) ≤ ENNReal.ofReal (9 * 16 ^ (H * 3 ^ r)) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hTcard _)
      refine (mul_le_mul_of_nonneg_right h1 (zero_le)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e16 : (16 : ℝ) ^ (H * 3 ^ r) = Real.exp (((H * 3 ^ r : ℕ) : ℝ) * Real.log 16) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [e16, mul_assoc, ← Real.exp_add]
      gcongr
      push_cast
      have h3 : (r : ℝ) ≤ 3 ^ r := by
        have := Nat.lt_pow_self (n := r) (by norm_num : 1 < 3)
        exact_mod_cast this.le
      have h4 := mul_le_mul_of_nonneg_right hq' (by positivity : (0 : ℝ) ≤ 3 ^ r)
      nlinarith
    · simp only [Bad, hr, ↓reduceIte, measure_empty]
      exact zero_le
  have hsum : ∑' r, paramLaw (Bad r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hBad)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity)
      (Real.summable_exp_neg_nat.mul_left 9)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  intro ε hε
  have hexp : Tendsto (fun r : ℕ => Real.exp (-(r : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hω, eventually_ge_atTop r₀, eventually_exp_neg_le_treeDelta hB hJ hBKJ,
    hexp.eventually (ge_mem_nhds hε)] with r hr hr0 hδ hεr
  intro z
  set n : ℕ := 3 ^ r with hn
  have hn1 : 1 ≤ n := Nat.one_le_pow _ _ (by norm_num)
  have hn' : ((3 : ℝ) ^ r) = (n : ℝ) := by rw [hn]; push_cast; ring
  obtain ⟨z', hz'T, hz1, hz2⟩ := hTcov (H * n) z
  set ρ : ℝ := 2 * (2⁻¹ : ℝ) ^ (H * n) with hρdef
  have hmesh := mesh_bound (A := a) hL0 (H := (2 : ℝ) ^ H) hH.le hn1
  have hY : Sc.L ^ (3 * n) * ((2 : ℝ) ^ H)⁻¹ ^ n * 2 = Sc.L ^ (3 * n) * ρ := by
    have : ((2 : ℝ) ^ H)⁻¹ ^ n = (2⁻¹ : ℝ) ^ (H * n) := by rw [← inv_pow, ← pow_mul]
    rw [this, hρdef]
    ring
  have hEa : Real.exp (-a * n) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith)
  have hEn := Real.exp_pos (-(n : ℝ))
  have hEan := Real.exp_pos (-a * (n : ℝ))
  have hρ0 : 0 ≤ ρ := by positivity
  have hLn : Sc.L ^ n ≤ Sc.L ^ (3 * n) := pow_le_pow_right₀ hL1 (by omega)
  have hnL : (n : ℝ) ≤ Sc.L ^ n := by
    have h2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    exact h2.le.trans (pow_le_pow_left₀ (by norm_num) Sc.hL n)
  have hL3 : Sc.L ^ (3 * n) = Sc.L ^ n * Sc.L ^ (2 * n) := by rw [← pow_add]; ring_nf
  have hpos : Sc.L ^ (3 ^ r) * ρ ≤ ConservativePair.treeDelta B J r (K * r) / 16 / 4 := by
    rw [← hn]
    have : Sc.L ^ n * ρ ≤ Sc.L ^ (3 * n) * ρ := mul_le_mul_of_nonneg_right hLn hρ0
    rw [hn'] at hδ
    nlinarith
  have hder : (Sc.L ^ (3 ^ r) + ((3 ^ r : ℕ) : ℝ) * Sc.L ^ (2 * 3 ^ r)) * ρ ≤
      Real.exp (-a * 3 ^ r) := by
    rw [← hn, hn']
    have h1 : Sc.L ^ n + (n : ℝ) * Sc.L ^ (2 * n) ≤ 2 * Sc.L ^ (3 * n) := by
      have := mul_le_mul_of_nonneg_right hnL (by positivity : (0 : ℝ) ≤ Sc.L ^ (2 * n))
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hρ0
    have h3 : Real.exp (-a * n) * Real.exp (-n) ≤ Real.exp (-a * n) :=
      mul_le_of_le_one_right hEan.le (Real.exp_le_one_iff.2 (by simp))
    nlinarith
  have hz1' : dist z'.1 z.1 ≤ ρ := by
    refine hz1.trans ?_
    rw [hρdef]
    have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (H * n) := by positivity
    linarith
  have hsub : (Sc.pair ω).ContractEvent B J K a η q r z ⊆
      {ωs | (fun p => prefixMap (3 ^ r) (ωs p)) ∈ Sc.goodTuples B J K a η q r z' ω} :=
    fun ωs h => Sc.mem_goodTuples.2 (Sc.mem_relaxedSet_of_mem ω hη1 hz1' hz2 hpos hder ωs h)
  refine (measure_mono hsub).trans ((pi_bernoulli_prefix_mem_le _).trans ?_)
  have hnot : ω ∉ Bad r := hr
  simp only [Bad, hr0, ↓reduceIte, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
  have h5 := hnot z' hz'T
  rw [mul_comm]
  refine h5.le.trans ?_
  simp only [c]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ hεr
  apply Real.exp_le_exp.2
  have h3 : (r : ℝ) ≤ 3 ^ r := by
    have := Nat.lt_pow_self (n := r) (by norm_num : 1 < 3)
    exact_mod_cast this.le
  have h6 : (1 : ℝ) ≤ a * q / 2 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 3 ^ r)
  nlinarith

end TorusEoA
