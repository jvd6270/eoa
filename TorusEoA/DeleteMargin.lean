import TorusEoA.SchemeDeletion

/-!
# The margin hypothesis of the pointwise `lem:delete` from positive endpoints

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L507–511
and L806–812. For a step with signed letter `h` from a point `y`, the *endpoint in the positive
direction* is `χ = h(y)` for a forward step and `χ = y` for an inverse step (`chiS`). The input
and output of a size-`s` factor along the step lie within `C a_s` of `χ` (L511), so if `χ` is
farther than `4s + C a_s` from the factor's centre, the factor acts as the identity near its
actual input (L513). In the paper, privacy of the designated visit gives this separation at
every other use of the generator (L806–812).

* **Forward steps** (`far_piece0_of_far`): the input to `K_i` is `piece₀ y`, within `C a_s`
  of `χ = sel y` by `FactorScheme.motion` (with `S = {i}`, `k = 0`).
* **Inverse steps** (`far_preS_false_of_far`): the input to `K_i⁻¹` is `piece₁⁻¹ y`, the
  output of `K_i` along the forward traversal ending at `χ = y`; it is within `2 C a_s` of
  `y` by `motion` and the displacement bound `FactorScheme.factor_disp`.
* **The hypothesis `hsafe`** of `delete_pointwise_signed` follows when every other use of
  `i`'s generator has its `χ` farther than `4s + 2 C a_s` from the centre
  (`hsafe_of_far_chiS`); `delete_pointwise_signed_of_far` is the corollary with this
  geometric hypothesis, and `delete_pointwise_of_far` is the same for forward words.
-/

namespace TorusEoA

namespace FactorScheme

variable (Sc : FactorScheme)

theorem ampA_pos (i : FactorIndex) : 0 < ampA Sc.ε Sc.κ i.size := by
  unfold ampA FactorIndex.size
  exact mul_pos Sc.hε (Real.rpow_pos_of_pos (pow_pos (by norm_num) _) _)

theorem motionC_nonneg : 0 ≤ Sc.motionC := by
  let i : FactorIndex := ⟨true, 0, (0, 0)⟩
  have h := (dist_nonneg).trans (Sc.factor_disp i 0 0)
  exact (mul_nonneg_iff_of_pos_right (Sc.ampA_pos i)).mp h

/-- `motion` for the single chosen factor `i` (`S = {i}`, `k = 0`): the input `piece₀ x` to
`K_i` is within `C a_s` of the image of `x` under `i`'s generator. -/
theorem dist_piece0_sel (i : FactorIndex) (ω : ParamSpace) (x : R2) :
    dist (tproj ((Sc.piece i.gen {i} 0 ω).toFun x)) (((Sc.pair ω).sel i.gen).torusMap (tproj x))
      ≤ Sc.motionC * ampA Sc.ε Sc.κ i.size := by
  have hk : 0 < (Sc.order i.gen {i}).length := by rw [order_singleton]; simp
  have hm := Sc.motion i.gen {i} (by simp) ω x 0 hk
  have hget : (Sc.order i.gen {i}).get ⟨0, hk⟩ = i := by
    simp only [List.get_eq_getElem]
    simp [order_singleton]
  rw [hget] at hm
  exact hm

/-- **Forward steps.** If the endpoint in the positive direction `χ = sel y` of a use of `i`'s
generator from `y` is farther than `4s + C a_s` from the centre of `i`, then the actual input
`piece₀ y` to `K_i` is farther than `4s`. -/
theorem far_piece0_of_far (i : FactorIndex) (ω : ParamSpace) (y : Torus)
    (h : 4 * i.size + Sc.motionC * ampA Sc.ε Sc.κ i.size <
      dist (((Sc.pair ω).sel i.gen).torusMap y) (tproj i.centre)) :
    4 * i.size < dist ((Sc.piece i.gen {i} 0 ω).torusMap y) (tproj i.centre) := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    have hm := Sc.dist_piece0_sel i ω x
    have htri := dist_triangle (((Sc.pair ω).sel i.gen).torusMap (tproj x))
      (tproj ((Sc.piece i.gen {i} 0 ω).toFun x)) (tproj i.centre)
    rw [dist_comm] at hm
    rw [ConservativeMap.torusMap_tproj]
    linarith

/-- **Inverse steps.** For an inverse use of `i`'s generator from `y`, the endpoint in the
positive direction is `χ = y` itself. If it is farther than `4s + 2 C a_s` from the centre of
`i`, then the actual input `piece₁⁻¹ y = preS i ω false y` to `K_i⁻¹` is farther than `4s`. -/
theorem far_preS_false_of_far (i : FactorIndex) (ω : ParamSpace) (y : Torus)
    (h : 4 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size < dist y (tproj i.centre)) :
    4 * i.size < dist ((Sc.preS i ω false).torusMap y) (tproj i.centre) := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    set p0 := Sc.piece i.gen {i} 0 ω
    set p1 := Sc.piece i.gen {i} 1 ω
    set K := Sc.factor i (ω i)
    -- `z` is the input to `K_i⁻¹`, `u = K_i⁻¹ z`, and `v` is the actual site.
    set z := p1.invFun x
    set u := K.invFun z
    set v := p0.invFun u
    have hd : tproj ∘ ((Sc.pair ω).sel i.gen).toFun =
        tproj ∘ (composeList (Sc.expandList i.gen {i} ω)).toFun :=
      Sc.decomp i.gen {i} (by simp) ω
    rw [expandList_singleton] at hd
    have hv : tproj (((Sc.pair ω).sel i.gen).toFun v) = tproj x := by
      have := congrFun hd v
      simp only [Function.comp_apply] at this
      rw [this]
      show tproj (p1.toFun (K.toFun (p0.toFun v))) = tproj x
      rw [p0.right_inv, K.right_inv, p1.right_inv]
    -- the input to `K_i` lies within `C a_s` of `χ = y`
    have hm := Sc.dist_piece0_sel i ω v
    rw [ConservativeMap.torusMap_tproj, hv, p0.right_inv] at hm
    -- `K_i` moves `u` to `z` by at most `C a_s`
    have hK := Sc.factor_disp i (ω i) u
    rw [K.right_inv] at hK
    have hpre : (Sc.preS i ω false).torusMap (tproj x) = tproj z := rfl
    rw [hpre]
    have h1 := dist_triangle (tproj x) (tproj z) (tproj i.centre)
    have h2 := dist_triangle (tproj z) (tproj u) (tproj x)
    rw [dist_comm (tproj x) (tproj z)] at h1
    linarith

/-- The endpoint in the positive direction (`χ_h`, L507–511) of a step with signed letter `a`
from the point `y`: the image `a.1(y)` for a forward letter, `y` itself for an inverse letter. -/
noncomputable def chiS (ω : ParamSpace) (a : Bool × Bool) (y : Torus) : Torus :=
  if a.2 then ((Sc.pair ω).sel a.1).torusMap y else y

/-- **Either sign.** If the endpoint in the positive direction of a use of `i`'s generator with
sign `s` from `y` is farther than `4s + 2 C a_s` from the centre of `i`, then the actual input
`preS i ω s y` to `K_i^{±1}` is farther than `4s`. -/
theorem far_preS_of_far_chiS (i : FactorIndex) (ω : ParamSpace) (s : Bool) (y : Torus)
    (h : 4 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size <
      dist (Sc.chiS ω (i.gen, s) y) (tproj i.centre)) :
    4 * i.size < dist ((Sc.preS i ω s).torusMap y) (tproj i.centre) := by
  cases s
  · exact Sc.far_preS_false_of_far i ω y h
  · refine Sc.far_piece0_of_far i ω y ?_
    have hC := mul_nonneg Sc.motionC_nonneg (Sc.ampA_pos i).le
    have : Sc.chiS ω (i.gen, true) y = ((Sc.pair ω).sel i.gen).torusMap y := rfl
    rw [this] at h
    linarith

/-- **The hypothesis `hsafe` of `delete_pointwise_signed` from positive endpoints.** If at every
other use `k ≠ t` of `i`'s generator along the signed word `w` from `q`, the endpoint in the
positive direction is farther than `4s + 2 C a_s` from the centre of `i`, then the actual input
to `K_i^{±1}` at that use is farther than `4s`. -/
theorem hsafe_of_far_chiS (i : FactorIndex) (ω : ParamSpace) (w : List (Bool × Bool)) (t : ℕ)
    (q : Torus)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → w[k].1 = i.gen →
      4 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size <
        dist (Sc.chiS ω w[k] (((Sc.pair ω).signedCM (w.take k)).torusMap q)) (tproj i.centre)) :
    ∀ k (hk : k < w.length), k ≠ t → w[k].1 = i.gen →
      4 * i.size < dist ((Sc.preS i ω w[k].2).torusMap
        (((Sc.pair ω).signedCM (w.take k)).torusMap q)) (tproj i.centre) := by
  intro k hk hkt hg
  have h := hfar k hk hkt hg
  have hw : w[k] = (i.gen, w[k].2) := by rw [← hg]
  rw [hw] at h
  exact Sc.far_preS_of_far_chiS i ω _ _ h

/-- **Pointwise `lem:delete` for signed words, with the margin hypothesis on positive
endpoints** (L511–513, L806–812). As `delete_pointwise_signed`, with `hsafe` replaced by: at
every other use `k ≠ t` of `i`'s generator, the endpoint in the positive direction `χ` is
farther than `4s + 2 C a_s` from the centre of `i`. -/
theorem delete_pointwise_signed_of_far (i : FactorIndex) (ω : ParamSpace)
    (w : List (Bool × Bool)) (t : ℕ) (s : Bool) (ht : t < w.length) (hti : w[t] = (i.gen, s))
    (j : TJet)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → w[k].1 = i.gen →
      4 * i.size + 2 * Sc.motionC * ampA Sc.ε Sc.κ i.size <
        dist (Sc.chiS ω w[k] (((Sc.pair ω).signedCM (w.take k)).torusMap j.1))
          (tproj i.centre)) :
    ((Sc.pair ω).signedCM w).toStep.act j =
      (Sc.frozenVS i ω w t s).toStep.act
        ((Sc.factorS i ω s).toStep.act ((Sc.frozenUS i ω w t s).toStep.act j)) :=
  Sc.delete_pointwise_signed i ω w t s ht hti j (Sc.hsafe_of_far_chiS i ω w t j.1 hfar)

/-- **Pointwise `lem:delete` for forward words, with the margin hypothesis on positive
endpoints.** As `delete_pointwise`, with `hsafe` replaced by: at every other use `k ≠ t` of
`i`'s generator, the image of the point before step `k` is farther than `4s + C a_s` from the
centre of `i`. -/
theorem delete_pointwise_of_far (i : FactorIndex) (ω : ParamSpace) (w : List Bool) (t : ℕ)
    (ht : t < w.length) (hti : w[t] = i.gen) (j : TJet)
    (hfar : ∀ k (hk : k < w.length), k ≠ t → w[k] = i.gen →
      4 * i.size + Sc.motionC * ampA Sc.ε Sc.κ i.size <
        dist (((Sc.pair ω).sel i.gen).torusMap (((Sc.pair ω).wordCM (w.take k)).torusMap j.1))
          (tproj i.centre)) :
    ((Sc.pair ω).wordCM w).toStep.act j =
      (Sc.frozenV i ω w t).toStep.act
        ((Sc.factor i (ω i)).toStep.act ((Sc.frozenU i ω w t).toStep.act j)) :=
  Sc.delete_pointwise i ω w t ht hti j fun k hk hkt hg =>
    Sc.far_piece0_of_far i ω _ (hfar k hk hkt hg)

end FactorScheme

end TorusEoA
