import TorusEoA.TupleLemma
import TorusEoA.ShortLemmaMain

/-!
# `lem:tuple` in final form

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:tuple`, L1022–1039, with the scales of L736–755 (eq:scales, eq:n, eq:order):
`n = 3^r`, `k = K r`, `T = n^{3/4}`, `M = exp(n^{2/3})`, `τ = δ_k / 16`, `s_r = 2^{-l_r}`
dyadic with `s_r ≤ δ_k²` (`shortExp`).

* `FactorScheme.factor_ne_of_private_signed`: designated factors of private visits are distinct,
  for uses of either sign (the `h`-relative site of a use of the opposite sign is the next
  vertex, `chiS_flip`).
* `FactorScheme.tuple_private_bound_fin`: `tuple_private_bound` indexed by `Fin q` with an
  injective choice of factors and a common box.
* `tuple_scales`, `tuple_cost_eventually`: the asymptotics
  `n 4^{l_r} C a_s⁻² d_s⁻³ · 972 (M + 1) e^{−18T} ≤ e^{−(18−θ)T}` for all large `r`.
* **`FactorScheme.tuple_lemma`**: `lem:tuple` (union bound over lists of one internal time and
  one core per path; non-injective lists are empty by `factor_ne_of_private_signed`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

namespace FactorScheme

open Deletion ConservativeMap

variable (Sc : FactorScheme)

/-! ### Distinct designated factors for signed uses -/

/-- **Designated factors of private visits are distinct, either sign** (L802–804). If the
positive endpoints of a use `(g, s)` from `y` and a use `(g, s')` from `y'` lie in the cores of
`f` and `f'`, and `y` is farther than `τ/2` from both `y'` and the next vertex after the use
`(g, s')`, then `f ≠ f'` (given `2 s_f ≤ τ/(2L)`). -/
theorem factor_ne_of_private_signed (ω : ParamSpace) (g s s' : Bool) (y y' : Torus)
    (f f' : FactorIndex) {τ : ℝ} (hτ : 0 ≤ τ) (hsep : 2 * f.size ≤ τ / 2 / Sc.L)
    (hc : dist (Sc.chiS ω (g, s) y) (tproj f.centre) ≤ f.size)
    (hc' : dist (Sc.chiS ω (g, s') y') (tproj f'.centre) ≤ f'.size)
    (hpriv : τ / 2 < dist y y')
    (hpriv' : τ / 2 < dist y (((Sc.pair ω).letterCM (g, s')).torusMap y')) : f ≠ f' := by
  rintro rfl
  obtain ⟨y'', hp, hchi⟩ : ∃ y'', τ / 2 < dist y y'' ∧
      Sc.chiS ω (g, s') y' = Sc.chiS ω (g, s) y'' := by
    by_cases hs : s' = s
    · exact ⟨y', hpriv, by rw [hs]⟩
    · refine ⟨_, hpriv', ?_⟩
      rw [Sc.chiS_flip ω g s' y']
      congr 2
      cases s <;> cases s' <;> simp_all
  have h := Sc.dist_chiS_gt_of_private ω g s y y'' (by linarith) hp
  rw [hchi] at hc'
  have h3 := dist_triangle (Sc.chiS ω (g, s) y) (tproj f.centre) (Sc.chiS ω (g, s) y'')
  rw [dist_comm (tproj f.centre)] at h3
  linarith

/-! ### `tuple_private_bound` indexed by the paths -/

/-- **`tuple_private_bound` indexed by the paths.** As `tuple_private_bound`, with the `q`
paths indexed by `Fin q`, an injective choice `ι` of designated factors, signs `sgn`, one
common test set `D3` and one common anchor `o`. -/
theorem tuple_private_bound_fin :
    ∃ C : ℝ≥0, ∃ d₀ ρ₀ : ℝ, 0 < d₀ ∧ 0 < ρ₀ ∧ ∀ (Sc : FactorScheme) {q : ℕ}
      (ι : Fin q → FactorIndex), Function.Injective ι → ∀ {τ : ℝ}, 0 ≤ τ →
      (∀ p, (ι p).size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ (ι p).size < (ι p).size ∧
        ampA Sc.ε Sc.κ (ι p).size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ (ι p).size ≤ d₀ ∧
        5 * (ι p).size + 2 * Sc.motionC * ampA Sc.ε Sc.κ (ι p).size ≤ τ / 2 / Sc.L) →
      ∀ (x : Torus) (w : Fin q → List (Bool × Bool)) (t : Fin q → ℕ) (sgn : Fin q → Bool)
        (ht : ∀ p, t p < (w p).length),
      (∀ p k (hk : k + 1 < (w p).length),
        (w p)[k + 1] ≠ (((w p)[k]'(by omega)).1, !((w p)[k]'(by omega)).2)) →
      (∀ p, (w p)[t p]'(ht p) = ((ι p).gen, sgn p)) →
      ∀ D3 : Set (Torus × RowFrame), MeasurableSet D3 → ∀ o : R2,
      paramLaw ({ω | ∀ p,
          ω (ι p) ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
          dist (Sc.chiS ω ((ι p).gen, sgn p) (Sc.vtx ω (w p) x (t p)))
            (tproj (ι p).centre) ≤ (ι p).size ∧
          ∀ p' k, k ≤ (w p').length → (p', k) ≠ (p, t p) →
            τ / 2 < dist (Sc.vtx ω (w p) x (t p)) (Sc.vtx ω (w p') x k)} ∩
          {ω | ∀ p, Sc.pathJet ω (w p) x ∈ D3}) ≤
        ∏ p, (C : ℝ≥0∞) * ENNReal.ofReal (ampA Sc.ε Sc.κ (ι p).size ^ 2)⁻¹ *
          ENNReal.ofReal (ampD Sc.ε Sc.κ (ι p).size ^ 3)⁻¹ * torusFrameMass o D3 := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := tuple_private_bound
  refine ⟨C, d₀, ρ₀, hd₀, hρ₀, fun Sc q ι hι τ hτ hS x w t sgn ht hred hti D3 hD3 o => ?_⟩
  classical
  set S : Finset FactorIndex := Finset.univ.image ι with hSdef
  let e : Fin q ≃ S := Equiv.ofBijective
    (fun p => ⟨ι p, Finset.mem_image_of_mem ι (Finset.mem_univ p)⟩)
    ⟨fun p p' h => hι (congrArg Subtype.val h), fun i => by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 i.2
      exact ⟨p, Subtype.ext hp⟩⟩
  have he : ∀ i : S, ι (e.symm i) = i := fun i => congrArg Subtype.val (e.apply_symm_apply i)
  have hS' : ∀ f ∈ S, f.size ≤ ρ₀ ∧ Sc.motionC * ampA Sc.ε Sc.κ f.size < f.size ∧
      ampA Sc.ε Sc.κ f.size ≤ ρ₀ ∧ ampD Sc.ε Sc.κ f.size ≤ d₀ ∧
      5 * f.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ f.size ≤ τ / 2 / Sc.L := by
    intro f hf
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
    exact hS p
  have key := H Sc S hτ hS' x (fun i => w (e.symm i)) (fun i => t (e.symm i))
    (fun i => sgn (e.symm i)) (fun i => ht _) (fun j k hk => hred _ k hk) (fun i => by
      have := hti (e.symm i)
      rwa [he] at this) (fun _ => D3) (fun _ => hD3) (fun _ => o)
  refine (measure_mono (Set.inter_subset_inter ?_ ?_)).trans (key.trans_eq ?_)
  · intro ω hω i
    obtain ⟨h1, h2, h3⟩ := hω (e.symm i)
    rw [he] at h1 h2
    refine ⟨h1, h2, fun j k hk hne => h3 (e.symm j) k hk ?_⟩
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨e.symm.injective h.1, h.2⟩
  · intro ω hω i
    exact hω (e.symm i)
  · refine (Fintype.prod_equiv e _ _ fun p => ?_).symm
    rfl

end FactorScheme

/-! ### The asymptotics -/

/-- **The scales as powers of `b = 3^{1/12}`** (eq:n): with `ρ = b^r`, `n = 3^r = ρ^{12}`,
`√n = ρ^6`, `n^{2/3} = ρ^8` and `T = n^{3/4} = ρ^9`. -/
theorem tuple_scales (r : ℕ) :
    (3 : ℝ) ^ r = (((3 : ℝ) ^ ((1 : ℝ) / 12)) ^ r) ^ 12 ∧
      Real.sqrt 3 ^ r = (((3 : ℝ) ^ ((1 : ℝ) / 12)) ^ r) ^ 6 ∧
      ((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3) = (((3 : ℝ) ^ ((1 : ℝ) / 12)) ^ r) ^ 8 ∧
      ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4) = (((3 : ℝ) ^ ((1 : ℝ) / 12)) ^ r) ^ 9 := by
  set b : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 12) with hb
  have hb0 : 0 < b := by positivity
  have hb12 : b ^ 12 = 3 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hb6 : b ^ 6 = Real.sqrt 3 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have h12 : (3 : ℝ) ^ r = (b ^ r) ^ 12 := by
    rw [← pow_mul, mul_comm, pow_mul, hb12]
  have hρ0 : 0 < b ^ r := pow_pos hb0 r
  refine ⟨h12, ?_, ?_, ?_⟩
  · rw [← hb6, ← pow_mul, ← pow_mul, mul_comm]
  · rw [h12, ← Real.rpow_natCast (b ^ r) 12, ← Real.rpow_mul hρ0.le]
    norm_num
  · rw [h12, ← Real.rpow_natCast (b ^ r) 12, ← Real.rpow_mul hρ0.le]
    norm_num

/-- **The asymptotics of `lem:tuple`** (L1033–1038 with eq:order). The number of choices per
path (`n` times and `4^{l_r}` cores) times the cost `C a_s⁻² d_s⁻³ · 972 (M + 1) e^{−18T}` is at
most `e^{−(18−θ)T}` for all large `r`, where `n = 3^r`, `T = n^{3/4}`, `M = exp(n^{2/3})`. -/
theorem tuple_cost_eventually {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) {ε κ C : ℝ} (hε : 0 < ε) (hκ : 3 ≤ κ) (hC : 0 ≤ C)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ r : ℕ in atTop,
      (3 : ℝ) ^ r * ((2 : ℝ) ^ shortExp (ConservativePair.treeDelta B J r (K * r)) *
        2 ^ shortExp (ConservativePair.treeDelta B J r (K * r))) *
        (C * (ampA ε κ ((2⁻¹ : ℝ) ^ shortExp (ConservativePair.treeDelta B J r (K * r))) ^ 2)⁻¹ *
          (ampD ε κ ((2⁻¹ : ℝ) ^ shortExp (ConservativePair.treeDelta B J r (K * r))) ^ 3)⁻¹ *
          (972 * (Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3)) + 1) *
            Real.exp (-18 * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4)))) ≤
        Real.exp (-(18 - θ) * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4)) := by
  have hκ0 : 0 ≤ κ := by linarith
  set K₀ := C * 1 ^ 2 * ε⁻¹ ^ 5 with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set A₁ := K₀ * (2 ^ κ) ^ 5 * 1944 + 1 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set b : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 12) with hb
  have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hb3 : 1 < b ^ 3 := one_lt_pow₀ hb1 (by norm_num)
  set G := 2 + 10 * κ * B with hG
  have hG0 : 0 < G := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hb3
  have hρt := tendsto_pow_atTop_atTop_of_one_lt hb1
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : 0 < θ / (3 * G))),
    hρt.eventually (eventually_ge_atTop (3 * |Real.log A₁| / θ + 3 / θ + 1))] with r hr hρr
  obtain ⟨e12, e6, e8, e9⟩ := tuple_scales r
  rw [← hb] at e12 e6 e8 e9
  simp only [pow_one] at hr
  set ρ := b ^ r with hρdef
  have hρ3 : (b ^ 3) ^ r = ρ ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
  rw [hρ3] at hr
  have hρ1 : 1 ≤ ρ := by
    have : 0 ≤ 3 * |Real.log A₁| / θ + 3 / θ := by positivity
    linarith
  have hρ0 : 0 < ρ := by linarith
  set δ := ConservativePair.treeDelta B J r (K * r) with hδdef
  set l := shortExp δ
  set m := (K * r + J - 1) / J with hm
  set X : ℝ := r * B ^ m with hX
  set u : ℝ := Real.sqrt 3 ^ r with hu
  have hδX : δ = Real.exp (-X) := by
    rw [hδdef, ConservativePair.treeDelta, hX, neg_mul]
  have hδ0 : 0 < δ := shortDelta_pos B J r (K * r)
  have hδ1 : δ ≤ 1 := (shortDelta_le_exp hB J r (K * r)).trans
    (Real.exp_le_one_iff.2 (by simp))
  -- the size
  have hP1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hPδ : (2 : ℝ) ^ l ≤ 2 * Real.exp (2 * X) := by
    refine (two_pow_shortExp_le hδ0 hδ1).trans_eq ?_
    rw [hδX, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    push_cast
    ring
  have hPκ : (((2 : ℝ) ^ l) ^ κ) ^ 5 ≤ (2 ^ κ) ^ 5 * Real.exp (10 * κ * X) := by
    have h1 : ((2 : ℝ) ^ l) ^ κ ≤ 2 ^ κ * Real.exp (2 * X * κ) := by
      refine (Real.rpow_le_rpow (by positivity) hPδ hκ0).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_mul]
    calc (((2 : ℝ) ^ l) ^ κ) ^ 5 ≤ (2 ^ κ * Real.exp (2 * X * κ)) ^ 5 := by
          gcongr
      _ = (2 ^ κ) ^ 5 * Real.exp (10 * κ * X) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  have hX' : X ≤ r * (B * u) :=
    mul_le_mul_of_nonneg_left (pow_ceil_le_sqrt_three hB hJ hBKJ r) (Nat.cast_nonneg r)
  have hn3 : Real.exp (r * Real.log 3) = (3 : ℝ) ^ r := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hMb : Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3)) + 1 ≤ 2 * Real.exp (ρ ^ 8) := by
    rw [e8]
    have := Real.one_le_exp (by positivity : 0 ≤ ρ ^ 8)
    linarith
  rw [show (2⁻¹ : ℝ) ^ l = ((2 : ℝ) ^ l)⁻¹ from inv_pow 2 l]
  set Λ := 972 * (Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3)) + 1) *
    Real.exp (-18 * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4)) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  calc (3 : ℝ) ^ r * ((2 : ℝ) ^ l * 2 ^ l) *
        (C * (ampA ε κ ((2 : ℝ) ^ l)⁻¹ ^ 2)⁻¹ * (ampD ε κ ((2 : ℝ) ^ l)⁻¹ ^ 3)⁻¹ * Λ)
      = (3 : ℝ) ^ r * ((2 : ℝ) ^ l * 2 ^ l) *
        (C * (ampA ε κ ((2 : ℝ) ^ l)⁻¹ ^ 2)⁻¹ * (ampD ε κ ((2 : ℝ) ^ l)⁻¹ ^ 3)⁻¹ * Λ *
          (1 * 1) ^ 2) := by ring
    _ ≤ (3 : ℝ) ^ r * K₀ * (((2 : ℝ) ^ l) ^ κ) ^ 5 * Λ * 1 ^ 2 :=
        short_cost_algebra hε hP1 (by positivity) hC hΛ0
    _ ≤ (3 : ℝ) ^ r * K₀ * ((2 ^ κ) ^ 5 * Real.exp (10 * κ * X)) *
          (972 * (2 * Real.exp (ρ ^ 8)) * Real.exp (-18 * ρ ^ 9)) * 1 ^ 2 := by
        rw [hΛ, e9]
        gcongr
    _ = (K₀ * (2 ^ κ) ^ 5 * 1944) * (3 : ℝ) ^ r *
          (Real.exp (10 * κ * X) * Real.exp (ρ ^ 8) * Real.exp (-18 * ρ ^ 9)) := by ring
    _ ≤ A₁ * (3 : ℝ) ^ r *
          (Real.exp (10 * κ * X) * Real.exp (ρ ^ 8) * Real.exp (-18 * ρ ^ 9)) := by
        gcongr
        linarith
    _ = Real.exp (Real.log A₁ + r * Real.log 3 + (10 * κ * X + ρ ^ 8 + -18 * ρ ^ 9)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hA₁0, hn3]
    _ ≤ Real.exp (-(18 - θ) * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4)) := by
        rw [e9]
        apply Real.exp_le_exp.2
        have hu1 : 1 ≤ u := by rw [e6]; exact one_le_pow₀ hρ1
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
          linarith
        -- the three terms
        have hρ9 : ρ ≤ ρ ^ 9 := le_self_pow₀ hρ1 (by norm_num)
        have hA : Real.log A₁ ≤ θ / 3 * ρ ^ 9 := by
          have h1 : 3 * |Real.log A₁| / θ ≤ ρ := by
            have : 0 ≤ 3 / θ := by positivity
            linarith
          rw [div_le_iff₀ hθ] at h1
          have := le_abs_self (Real.log A₁)
          have h2 := mul_le_mul_of_nonneg_left hρ9 hθ.le
          linarith
        have hB1 : r * Real.log 3 + 10 * κ * X ≤ G * r * ρ ^ 6 := by
          have h1 : r * Real.log 3 ≤ 2 * r * u :=
            calc r * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left hlog3 hr0
              _ = 2 * r * 1 := by ring
              _ ≤ 2 * r * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
          have h2 : 10 * κ * X ≤ 10 * κ * B * r * u := by
            have := mul_le_mul_of_nonneg_left hX' (by positivity : (0 : ℝ) ≤ 10 * κ)
            linarith
          rw [hG, ← e6]
          linarith
        have hB2 : G * r * ρ ^ 6 ≤ θ / 3 * ρ ^ 9 := by
          rw [div_le_iff₀ (by positivity)] at hr
          have h1 : G * r ≤ θ / 3 * ρ ^ 3 := by
            have := mul_le_mul_of_nonneg_left hr hG0.le
            calc G * r ≤ G * (θ / (3 * G) * ρ ^ 3) := this
              _ = θ / 3 * ρ ^ 3 := by field_simp
          have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ρ ^ 6)
          calc G * r * ρ ^ 6 ≤ θ / 3 * ρ ^ 3 * ρ ^ 6 := this
            _ = θ / 3 * ρ ^ 9 := by ring
        have hC8 : ρ ^ 8 ≤ θ / 3 * ρ ^ 9 := by
          have h1 : 3 / θ ≤ ρ := by
            have : 0 ≤ 3 * |Real.log A₁| / θ := by positivity
            linarith
          rw [div_le_iff₀ hθ] at h1
          have h8 : 0 ≤ ρ ^ 8 := by positivity
          have := mul_le_mul_of_nonneg_left h1 h8
          calc ρ ^ 8 = ρ ^ 8 * 3 / 3 := by ring
            _ ≤ ρ ^ 8 * (ρ * θ) / 3 := by gcongr
            _ = θ / 3 * ρ ^ 9 := by ring
        linarith

/-! ### `lem:tuple` -/

namespace FactorScheme

open Deletion ConservativeMap

/-- **`lem:tuple`** (L1026–1039), with `o(T)` made explicit. Use the scales of eq:n:
`n = 3^r`, `k = K r`, `T = n^{3/4}`, `M = exp(n^{2/3})`, `τ = δ_k / 16`, with
`δ_j = exp(−r B^{⌈j/J⌉})` (eq:delta), `B ≥ 1`, `J ≥ 1`, `B^{2K} ≤ 3^J` (eq:scales). Fix `q`
and `θ > 0`. Then for all large `r`, every source `y`, every tuple of `q` reduced signed words
of length `n`, and every set `D3` of (torus point, frame) contained in a box `3D` (positions in
the projection of a square of side `3e^{−6T}`, matrix rows in boxes of width `3e^{−2T}`, second
row entries bounded by `M + 1`), the probability that
* the tuple is admissible at `y`: every path has a vertex `t < n` (with an outgoing letter)
  private in the tuple at radius `τ/2` (farther than `τ/2` from every other vertex occurrence
  `(p', k)`, `0 ≤ k ≤ n`), and
* every jet `(w_p(y), D_y w_p)` lies in `D3`
is at most `e^{−(18−θ) q T}`. -/
theorem tuple_lemma (Sc : FactorScheme) {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) (q : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (y : Torus) (w : Fin q → List (Bool × Bool)),
      (∀ p, (w p).length = 3 ^ r) →
      (∀ p k (hk : k + 1 < (w p).length),
        (w p)[k + 1] ≠ (((w p)[k]'(by omega)).1, !((w p)[k]'(by omega)).2)) →
      ∀ (o c₁ c₂ : R2) (D3 : Set (Torus × RowFrame)), MeasurableSet D3 →
      (∀ v ∈ Icc c₂ (c₂ + fun _ => 3 * Real.exp (-2 * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4))), ∀ j,
        |v j| ≤ Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3)) + 1) →
      (∀ z D, (z, D) ∈ D3 →
        (∃ x ∈ Icc o (o + fun _ => 3 * Real.exp (-6 * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4))),
          tproj x = z) ∧
        D ∈ Icc c₁ (c₁ + fun _ => 3 * Real.exp (-2 * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4))) ×ˢ
          Icc c₂ (c₂ + fun _ => 3 * Real.exp (-2 * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4)))) →
      paramLaw ({ω | ∀ p, ∃ t < (w p).length, ∀ p' k, k ≤ (w p').length → (p', k) ≠ (p, t) →
            ConservativePair.treeDelta B J r (K * r) / 16 / 2 <
              dist (Sc.vtx ω (w p) y t) (Sc.vtx ω (w p') y k)} ∩
        {ω | ∀ p, Sc.pathJet ω (w p) y ∈ D3}) ≤
      ENNReal.ofReal (Real.exp (-(18 - θ) * q * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4))) := by
  obtain ⟨C, d₀, ρ₀, hd₀, hρ₀, H⟩ := tuple_private_bound_fin
  have hL2 := Sc.hL
  have hL0 : 0 < Sc.L := by linarith
  have hε := Sc.hε
  have hm1 : 0 < |Sc.motionC| + 1 := by positivity
  have hev := (eventually_shortDelta_le hB K J (θ := 1 / 2) (by norm_num)).and <|
    (eventually_shortDelta_le hB K J (θ := 1 / (2 * ((|Sc.motionC| + 1) * Sc.ε)))
      (by positivity)).and <|
    (eventually_shortDelta_le hB K J (θ := 1 / Sc.ε) (by positivity)).and <|
    (eventually_shortDelta_le hB K J (θ := d₀ / Sc.ε) (by positivity)).and <|
    (eventually_shortDelta_le hB K J
      (θ := 1 / ((5 + 2 * (|Sc.motionC| + 1) * Sc.ε) * (32 * Sc.L))) (by positivity)).and <|
    (eventually_shortDelta_le hB K J (θ := ρ₀) hρ₀).and <|
    (eventually_shortDelta_le hB K J (θ := ρ₀ / Sc.ε) (by positivity)).and <|
    tuple_cost_eventually hB hJ hBKJ Sc.hε Sc.hκ C.2 hθ
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev
  refine ⟨r₀, fun r hr y w hlen hred o c₁ c₂ D3 hD3 hbound hbox => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hcost⟩ := hr₀ r hr
  set T : ℝ := ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4) with hTdef
  set δ := ConservativePair.treeDelta B J r (K * r) with hδdef
  set l := shortExp δ with hldef
  set s : ℝ := (2⁻¹ : ℝ) ^ l with hsdef
  have hδ0 : 0 < δ := shortDelta_pos B J r (K * r)
  have hs0 : 0 < s := by positivity
  have hsδ : s ≤ δ ^ 2 := shortExp_spec hδ0
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4 h5 h7
  have hside := short_side (mC := Sc.motionC) (d₀ := d₀) hε Sc.hκ hL0 hs0 hsδ hδ0 h1
    (by linarith) (by linarith) (by linarith) (by linarith)
  -- the extra side conditions `s ≤ ρ₀`, `a_s ≤ ρ₀`
  have hδ1 : δ ≤ 1 := by linarith
  have hsδ' : s ≤ δ := hsδ.trans (by nlinarith)
  have hs1 : s ≤ 1 := by linarith
  have hsρ : s ≤ ρ₀ := hsδ'.trans h6
  have hAs : ampA Sc.ε Sc.κ s ≤ Sc.ε * s := by
    unfold ampA
    have := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith [Sc.hκ] : (1 : ℝ) ≤ Sc.κ)
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_left this hε.le
  have hAρ : ampA Sc.ε Sc.κ s ≤ ρ₀ :=
    hAs.trans ((mul_le_mul_of_nonneg_left hsδ' hε.le).trans (by linarith))
  -- the box
  set Mb : ℝ := Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3)) + 1 with hMb
  have hT1 : 1 ≤ T := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  have hT3 : 3 * Real.exp (-6 * T) < 1 := by
    have h7' : (7 : ℝ) ≤ Real.exp 6 := by
      have := Real.add_one_le_exp (6 : ℝ)
      linarith
    have he1 : Real.exp (-6 * T) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
    have he2 : Real.exp (-6) * Real.exp 6 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-6)]
  have hmass : torusFrameMass o D3 ≤ ENNReal.ofReal (972 * Mb * Real.exp (-18 * T)) :=
    tuple_box_torus_mass o c₁ c₂ (by positivity) hT3 hbound D3 hbox
  set Y : ℝ := C * (ampA Sc.ε Sc.κ s ^ 2)⁻¹ * (ampD Sc.ε Sc.κ s ^ 3)⁻¹ *
    (972 * Mb * Real.exp (-18 * T)) with hYdef
  have hA0 : 0 ≤ ampA Sc.ε Sc.κ s := mul_nonneg hε.le (Real.rpow_nonneg hs0.le _)
  have hD0 : 0 ≤ ampD Sc.ε Sc.κ s := div_nonneg hA0 hs0.le
  have hA' : 0 ≤ (ampA Sc.ε Sc.κ s ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have hD' : 0 ≤ (ampD Sc.ε Sc.κ s ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg hD0 3)
  have hΛ0 : 0 ≤ 972 * Mb * Real.exp (-18 * T) := by positivity
  have hY0 : 0 ≤ Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg C) hA') hD') hΛ0
  -- the lists
  let tL : (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))) → Fin q → ℕ :=
    fun lst p => (lst p).1.val
  let aL : (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))) → Fin q → Bool × Bool :=
    fun lst p => (w p).getD (tL lst p) (true, true)
  let iL : (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))) → Fin q → FactorIndex :=
    fun lst p => ⟨(aL lst p).1, l, (lst p).2⟩
  let sL : (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))) → Fin q → Bool :=
    fun lst p => (aL lst p).2
  have htL : ∀ lst p, tL lst p < (w p).length := fun lst p => by
    rw [hlen p]
    exact (lst p).1.2
  have hti : ∀ lst p, (w p)[tL lst p]'(htL lst p) = ((iL lst p).gen, sL lst p) := fun lst p => by
    show _ = (((w p).getD (tL lst p) (true, true)).1, ((w p).getD (tL lst p) (true, true)).2)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (htL lst p), Option.getD_some]
  have hsz : ∀ lst p, (iL lst p).size = s := fun _ _ => rfl
  let E : (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))) → Set ParamSpace := fun lst =>
    {ω | ∀ p,
          ω (iL lst p) ∈ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1) ∧
          dist (Sc.chiS ω ((iL lst p).gen, sL lst p) (Sc.vtx ω (w p) y (tL lst p)))
            (tproj (iL lst p).centre) ≤ (iL lst p).size ∧
          ∀ p' k, k ≤ (w p').length → (p', k) ≠ (p, tL lst p) →
            δ / 16 / 2 < dist (Sc.vtx ω (w p) y (tL lst p)) (Sc.vtx ω (w p') y k)} ∩
          {ω | ∀ p, Sc.pathJet ω (w p) y ∈ D3}
  let Nul : (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))) → Set ParamSpace := fun lst =>
    ⋃ p, {ω | ω (iL lst p) ∉ Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)}
  have hNul : ∀ lst, paramLaw (Nul lst) = 0 := fun lst =>
    measure_iUnion_null fun p => paramLaw_not_cube _
  have hE : ∀ lst, paramLaw (E lst) ≤ ENNReal.ofReal Y ^ q := by
    intro lst
    by_cases hinj : Function.Injective (iL lst)
    · refine (H Sc (iL lst) hinj (τ := δ / 16) (by positivity)
        (fun p => ⟨hsρ, hside.2.1, hAρ, hside.2.2.2.1, hside.2.2.2.2.1⟩)
        y w (tL lst) (sL lst) (htL lst) hred (hti lst) D3 hD3 o).trans ?_
      calc _ ≤ ∏ _p : Fin q, ENNReal.ofReal Y := by
            refine Finset.prod_le_prod fun p _ => ?_
            rw [hsz, hYdef, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
              (NNReal.coe_nonneg C) hA') hD'), ENNReal.ofReal_mul (mul_nonneg
              (NNReal.coe_nonneg C) hA'), ENNReal.ofReal_mul (NNReal.coe_nonneg C),
              ENNReal.ofReal_coe_nnreal]
            gcongr
        _ = ENNReal.ofReal Y ^ q := by simp
    · refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by simp)
      exfalso
      obtain ⟨hω, -⟩ := hω
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨p, p', heq, hne⟩ := hinj
      have hgen : (iL lst p').gen = (iL lst p).gen := congrArg FactorIndex.gen heq.symm
      have hc' := (hω p').2.1
      rw [hgen] at hc'
      have hnext : ((Sc.pair ω).letterCM ((iL lst p).gen, sL lst p')).torusMap
          (Sc.vtx ω (w p') y (tL lst p')) = Sc.vtx ω (w p') y (tL lst p' + 1) := by
        rw [Sc.vtx_succ ω (w p') y _ (htL lst p'), hti lst p', hgen]
      refine Sc.factor_ne_of_private_signed ω (iL lst p).gen (sL lst p) (sL lst p') _ _
        (iL lst p) (iL lst p') (τ := δ / 16) (by positivity) hside.2.2.2.2.2 (hω p).2.1 hc'
        ((hω p).2.2 p' (tL lst p') (htL lst p').le fun h => hne (congrArg Prod.fst h).symm)
        ?_ heq
      rw [hnext]
      exact (hω p).2.2 p' (tL lst p' + 1) (htL lst p') fun h => hne (congrArg Prod.fst h).symm
  have hsub : ({ω | ∀ p, ∃ t < (w p).length, ∀ p' k, k ≤ (w p').length → (p', k) ≠ (p, t) →
            δ / 16 / 2 < dist (Sc.vtx ω (w p) y t) (Sc.vtx ω (w p') y k)} ∩
        {ω | ∀ p, Sc.pathJet ω (w p) y ∈ D3}) ⊆ ⋃ lst, (E lst ∪ Nul lst) := by
    rintro ω ⟨hω1, hω2⟩
    choose tt htt hTpriv using hω1
    let lt : Fin q → Fin (3 ^ r) := fun p => ⟨tt p, by rw [← hlen p]; exact htt p⟩
    have hcov := fun p => exists_core_centre
      (Sc.chiS ω ((w p).getD (tt p) (true, true)) (Sc.vtx ω (w p) y (tt p)))
      (((w p).getD (tt p) (true, true)).1) l
    choose c hc using hcov
    refine Set.mem_iUnion.2 ⟨fun p => (lt p, c p), ?_⟩
    by_cases hcube : ∀ p, ω (iL (fun p => (lt p, c p)) p) ∈
        Set.Icc (fun _ : Fin 5 => (-1 : ℝ)) (fun _ => 1)
    · left
      exact ⟨fun p => ⟨hcube p, hc p, fun p' k hk hne => hTpriv p p' k hk hne⟩, hω2⟩
    · right
      push Not at hcube
      obtain ⟨p, hp⟩ := hcube
      exact Set.mem_iUnion.2 ⟨p, hp⟩
  have hcard : Fintype.card (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))) =
      (3 ^ r * (2 ^ l * 2 ^ l)) ^ q := by
    simp [Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ paramLaw (⋃ lst, (E lst ∪ Nul lst)) := measure_mono hsub
    _ ≤ ∑ lst, paramLaw (E lst ∪ Nul lst) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _lst : (Fin q → Fin (3 ^ r) × (Fin (2 ^ l) × Fin (2 ^ l))), ENNReal.ofReal Y ^ q :=
        Finset.sum_le_sum fun lst _ =>
          (measure_union_le _ _).trans (by rw [hNul, add_zero]; exact hE lst)
    _ = ENNReal.ofReal (((3 : ℝ) ^ r * (2 ^ l * 2 ^ l) * Y) ^ q) := by
        have e1 : (((3 ^ r * (2 ^ l * 2 ^ l)) ^ q : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal (((3 : ℝ) ^ r * (2 ^ l * 2 ^ l)) ^ q) := by
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, e1,
          ← ENNReal.ofReal_pow hY0, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    _ ≤ ENNReal.ofReal (Real.exp (-(18 - θ) * T) ^ q) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ q)
        exact hcost
    _ = ENNReal.ofReal (Real.exp (-(18 - θ) * q * T)) := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring

end FactorScheme

end TorusEoA
