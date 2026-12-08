import TorusEoA.GraphNondeg

/-!
# The deterministic bridge of `lem:graph` (L593–603)

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`,
`lem:graph`, L565–622.

## Main results

* `derUnit`, `matHom`, `frameMat_frameOf`, `matHom_derUnit_inv`, `det_matHom_eq_zero`,
  `map_stepProd`, `stepProd_eq_prod`: derivatives as units of `End(ℝ²)` and their matrices.
* `ConservativePair.stepPos`, `stepPos_succ`, `derT_take_succ`, **`derT_take_eq_stepProd`**
  (the chain rule along a word), `letterUnit`, `letterUnit_letterInv`, `val_letterUnit`.
* **`ConservativePair.degenerate_bridge`** (L593–603): a degenerate fixed point of a nonempty
  reduced word gives an exact solution of its orbit graph on `Fin v` with `e > v`, or with
  `e ≥ v` and a cycle of distinct edges with `det(C^k − 1) = 0`, `k ≥ 1`
  (`exists_cancel_winding_edges`, `stepProd_eq_conj`, `stepProd_mul_eq_pow_of_lt`).
* `FactorScheme.degenerateBridge`, **`FactorScheme.graph_ae`**: `lem:graph`, first two claims.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

open OrbitGraph

/-! ### Derivatives as units, and their matrices -/

/-- The derivative `D_z h` as a unit of `End(ℝ²)`, with inverse `D_{h z} h⁻¹`. -/
def derUnit (h : ConservativeMap) (z : Torus) : (R2 →L[ℝ] R2)ˣ where
  val := h.derT z
  inv := h.inv.derT (h.torusMap z)
  val_inv := by
    ext1 u
    have := FactorScheme.derT_comp_derT_inv h (h.torusMap z) u
    rw [h.inv_torusMap_torusMap] at this
    exact this
  inv_val := by
    ext1 u
    exact FactorScheme.derT_inv_comp_derT h z u

/-- The standard matrix of a plane operator, as a monoid hom. -/
def matHom : (R2 →L[ℝ] R2) →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun X := LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2)
  map_one' := LinearMap.toMatrix'_id
  map_mul' _ _ := LinearMap.toMatrix'_comp _ _

theorem matHom_apply (X : PlaneOp) : matHom X = LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2) := rfl

theorem frameMat_frameOf (X : PlaneOp) : frameMat (frameOf X) = matHom X := by
  ext i j
  rw [matHom_apply, LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j <;> simp [frameMat, frameOf_apply]

theorem det_matHom (X : PlaneOp) : (matHom X).det = LinearMap.det (X : R2 →ₗ[ℝ] R2) :=
  LinearMap.det_toMatrix' _

theorem abs_det_matHom_derT (h : ConservativeMap) (z : Torus) :
    |(matHom (h.derT z)).det| = 1 := by
  rw [det_matHom]
  exact h.abs_det_derT z

theorem matHom_derUnit_inv (h : ConservativeMap) (z : Torus) :
    matHom ↑(derUnit h z)⁻¹ = invU (matHom (h.derT z)) := by
  have hA := abs_det_matHom_derT h z
  have h1 : matHom ↑(derUnit h z)⁻¹ * matHom (h.derT z) = 1 := by
    rw [← map_mul, show (h.derT z) = ↑(derUnit h z) from rfl, Units.inv_mul, map_one]
  calc matHom ↑(derUnit h z)⁻¹ = matHom ↑(derUnit h z)⁻¹ *
        (matHom (h.derT z) * invU (matHom (h.derT z))) := by rw [mul_invU hA, mul_one]
    _ = invU (matHom (h.derT z)) := by rw [← mul_assoc, h1, one_mul]

/-- A non-injective plane operator has a singular matrix. -/
theorem det_matHom_eq_zero {T : PlaneOp} (hT : ¬ Function.Injective T) : (matHom T).det = 0 := by
  rw [det_matHom, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hk
  exact hT (LinearMap.ker_eq_bot.1 hk)

theorem map_stepProd {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) (D : ℕ → G) (m k : ℕ) :
    φ (stepProd D m k) = stepProd (fun j => φ (D j)) m k := by
  induction k with
  | zero => simp [stepProd]
  | succ k ih => simp [stepProd, ih]

theorem stepProd_eq_prod {G : Type*} [Monoid G] (D : ℕ → G) (m k : ℕ) :
    stepProd D m k = ((List.range k).reverse.map fun i => D (m + i)).prod := by
  induction k with
  | zero => simp [stepProd]
  | succ k ih => simp [stepProd, ih, List.range_succ]

/-! ### Positions and the chain rule along a word -/

namespace ConservativePair

open ConservativeMap

variable (F : ConservativePair)

theorem derT_signedCM_append_single (l : List (Bool × Bool)) (c : Bool × Bool) (x : Torus) :
    (F.signedCM (l ++ [c])).derT x =
      ((F.letterCM c).derT ((F.signedCM l).torusMap x)).comp ((F.signedCM l).derT x) := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append, signedCM, derT_comp_sd, derT_id_sd, torusMap_id_sd]
    rfl
  | cons d l ih =>
    rw [List.cons_append, signedCM, derT_comp_sd, ih, signedCM, derT_comp_sd,
      torusMap_comp_sd]
    rfl

/-- The `k`-th position of the orbit of `x` along `w` (letters applied from the end of `w`). -/
def stepPos (w : List (Bool × Bool)) (x : Torus) (k : ℕ) : Torus :=
  (F.signedCM (w.reverse.take k)).torusMap x

theorem letterAt_eq_getElem (w : List (Bool × Bool)) (k : ℕ) (hk : k < w.length) :
    letterAt w k = w.reverse[k]'(by simpa using hk) := by
  simp [letterAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk :
    k < w.reverse.length)]

theorem stepPos_succ (w : List (Bool × Bool)) (x : Torus) (k : ℕ) (hk : k < w.length) :
    F.stepPos w x (k + 1) = (F.letterCM (letterAt w k)).torusMap (F.stepPos w x k) := by
  have hk' : k < w.reverse.length := by simpa using hk
  rw [stepPos, stepPos, List.take_succ_eq_append_getElem hk', torusMap_signedCM_append,
    torusMap_signedCM_cons, signedCM, torusMap_id_sd, letterAt_eq_getElem w k hk]

theorem derT_take_succ (w : List (Bool × Bool)) (x : Torus) (k : ℕ) (hk : k < w.length) :
    (F.signedCM (w.reverse.take (k + 1))).derT x =
      ((F.letterCM (letterAt w k)).derT (F.stepPos w x k)).comp
        ((F.signedCM (w.reverse.take k)).derT x) := by
  have hk' : k < w.reverse.length := by simpa using hk
  rw [List.take_succ_eq_append_getElem hk', derT_signedCM_append_single,
    letterAt_eq_getElem w k hk]
  rfl

/-- **The chain rule along a word** (L600–601): if the unit `D j` is the derivative of the
`j`-th letter at the `j`-th position, the derivative of the first `k` letters is the product
`D (k−1) ⋯ D 0`. -/
theorem derT_take_eq_stepProd (w : List (Bool × Bool)) (x : Torus) (D : ℕ → (R2 →L[ℝ] R2)ˣ)
    (hD : ∀ j < w.length, ((D j : R2 →L[ℝ] R2)) = (F.letterCM (letterAt w j)).derT (F.stepPos w x j))
    (k : ℕ) (hk : k ≤ w.length) :
    (F.signedCM (w.reverse.take k)).derT x = ↑(stepProd D 0 k) := by
  induction k with
  | zero =>
    simp only [List.take_zero, signedCM, derT_id_sd, stepProd, Units.val_one]
    rfl
  | succ k ih =>
    rw [derT_take_succ F w x k (by omega), ih (by omega), stepProd, Units.val_mul, zero_add,
      hD k (by omega)]
    rfl

/-- The derivative of a letter as a unit: `D_y h_b` forward, `(D_z h_b)⁻¹` backward (from `y`
to `z = h_b⁻¹ y`). -/
def letterUnit (a : Bool × Bool) (y z : Torus) : (R2 →L[ℝ] R2)ˣ :=
  if a.2 then derUnit (F.sel a.1) y else (derUnit (F.sel a.1) z)⁻¹

theorem letterUnit_letterInv (a : Bool × Bool) (y z : Torus) :
    F.letterUnit (letterInv a) z y = (F.letterUnit a y z)⁻¹ := by
  obtain ⟨b, s⟩ := a
  cases s <;> simp [letterUnit, letterInv]

theorem val_letterUnit (w : List (Bool × Bool)) (x : Torus) (j : ℕ) (hj : j < w.length) :
    ((F.letterUnit (letterAt w j) (F.stepPos w x j) (F.stepPos w x (j + 1)) : (R2 →L[ℝ] R2)ˣ) :
      R2 →L[ℝ] R2) = (F.letterCM (letterAt w j)).derT (F.stepPos w x j) := by
  have hs := F.stepPos_succ w x j hj
  generalize letterAt w j = a at hs ⊢
  obtain ⟨b, s⟩ := a
  cases s
  · have hl : F.letterCM (b, false) = (F.sel b).inv := by simp [letterCM]
    rw [hl] at hs ⊢
    simp only [letterUnit, Bool.false_eq_true, ↓reduceIte]
    show (F.sel b).inv.derT ((F.sel b).torusMap (F.stepPos w x (j + 1))) = _
    rw [hs, torusMap_inv_torusMap]
  · have hl : F.letterCM (b, true) = F.sel b := by simp [letterCM]
    rw [hl]
    rfl

end ConservativePair

/-! ### The bridge -/

namespace ConservativePair

open ConservativeMap

variable (F : ConservativePair)

theorem sel_torusMap_injective (b : Bool) : Function.Injective (F.sel b).torusMap :=
  fun y y' h => by
    rw [← (F.sel b).inv_torusMap_torusMap y, h, (F.sel b).inv_torusMap_torusMap]

/-- **The deterministic bridge of `lem:graph`** (L593–603). A degenerate fixed point of a
nonempty reduced word gives, on its finitely many orbit positions `pt` (numbered by `Fin v`),
a pattern graph `σ` solved exactly by `pt`, with either `e > v`, or `e ≥ v` and a cycle of
distinct edges whose matrix `C` satisfies `det(C^k − 1) = 0` for some `k ≥ 1`. -/
theorem degenerate_bridge (w : List (Bool × Bool)) (x : Torus) (hw : w ≠ [])
    (hred : IsReducedWord w) (hfix : F.wordLoc w x = x)
    (hdeg : ¬ Function.Injective ((F.signedCM w.reverse).derT x - ContinuousLinearMap.id ℝ R2)) :
    ∃ (v : ℕ) (σ : Bool → Fin v → Option (Fin v)) (pt : Fin v → Torus),
      Function.Injective pt ∧
      (∀ b i j, σ b i = some j → (F.sel b).torusMap (pt i) = pt j) ∧
      (Fintype.card (Fin v) < (edgeSet σ).card ∨
       ∃ (cyc : List (edgeSet σ × Bool)) (k : ℕ), Fintype.card (Fin v) ≤ (edgeSet σ).card ∧
         cyc ≠ [] ∧ (cyc.map Prod.fst).Nodup ∧ 1 ≤ k ∧
         ((cycleMat cyc (fun p => frameOf ((F.sel (p : Bool × Fin v).1).derT
           (pt (p : Bool × Fin v).2)))) ^ k - 1).det = 0) := by
  classical
  set n := w.length with hn_def
  have hn : 0 < n := List.length_pos_iff.2 hw
  set pos := F.stepPos w x with hpos_def
  set S : Finset Torus := (Finset.range (n + 1)).image pos
  have hmem : ∀ k ≤ n, pos k ∈ S := fun k hk =>
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
  set v := S.card
  let e : S ≃ Fin v := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let pt : Fin v → Torus := fun i => (e.symm i : Torus)
  have hpt_inj : Function.Injective pt := fun i j h => e.symm.injective (Subtype.ext h)
  let σ : Bool → Fin v → Option (Fin v) := fun b i =>
    if h : (F.sel b).torusMap (pt i) ∈ S then some (e ⟨_, h⟩) else none
  have hσ : ∀ b i j, σ b i = some j ↔ (F.sel b).torusMap (pt i) = pt j := by
    intro b i j
    simp only [σ]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        simp [pt]
      · intro hj
        rw [show (⟨_, h⟩ : S) = e.symm j from Subtype.ext hj]
        simp
    · simp only [false_iff]
      intro hj
      exact h (hj ▸ (e.symm j).2)
  have hσinj : ∀ b i i' j, σ b i = some j → σ b i' = some j → i = i' := by
    intro b i i' j h1 h2
    rw [hσ] at h1 h2
    exact hpt_inj (F.sel_torusMap_injective b (h1.trans h2.symm))
  let xs : ℕ → Fin v := fun k => e ⟨pos (min k n), hmem _ (min_le_right _ _)⟩
  have hxs : ∀ k ≤ n, pt (xs k) = pos k := by
    intro k hk
    simp [pt, xs, min_eq_left hk]
  set a := letterAt w with ha_def
  have hstep : ∀ k < n, GStep σ (a k) (xs k) (xs (k + 1)) := by
    intro k hk
    have hs := F.stepPos_succ w x k hk
    have h1 := hxs k hk.le
    have h2 := hxs (k + 1) hk
    rw [← hpos_def, ← ha_def] at hs
    generalize a k = c at hs ⊢
    obtain ⟨b, s⟩ := c
    cases s
    · show σ b (xs (k + 1)) = some (xs k)
      rw [hσ, h1, h2, hs]
      show (F.sel b).torusMap ((F.sel b).inv.torusMap (pos k)) = pos k
      exact torusMap_inv_torusMap _ _
    · show σ b (xs k) = some (xs (k + 1))
      rw [hσ, h1, h2, hs]
      rfl
  have hwalk : IsWalk σ w xs := hstep
  have hclosed : xs n = xs 0 := by
    have h1 : pos n = x := by
      rw [← hfix]
      simp only [pos, stepPos]
      rw [List.take_of_length_le (by simp [hn_def])]
      rfl
    have h0 : pos 0 = x := by simp [pos, stepPos, signedCM, torusMap_id_sd]
    apply hpt_inj
    rw [hxs n le_rfl, hxs 0 (Nat.zero_le _), h1, h0]
  have hred' : ∀ k, k + 1 < n → a (k + 1) ≠ letterInv (a k) := fun k hk =>
    letterAt_succ_ne_of_isReducedWord hred k hk
  have hvis : visited w xs = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 (e.symm i).2
    refine Finset.mem_image.2 ⟨k, hk, ?_⟩
    apply hpt_inj
    rw [hxs k (by have := Finset.mem_range.1 hk; omega)]
    exact hki
  have hve : Fintype.card (Fin v) ≤ (edgeSet σ).card := by
    have h1 := card_visited_le_card_usedEdges σ hred hw hwalk hclosed
    have h2 := Finset.card_le_card (usedEdges_subset_edgeSet σ hwalk)
    rw [hvis, Finset.card_univ] at h1
    omega
  refine ⟨v, σ, pt, hpt_inj, fun b i j h => (hσ b i j).1 h, ?_⟩
  by_cases hlt : Fintype.card (Fin v) < (edgeSet σ).card
  · exact Or.inl hlt
  right
  have hev : ((Finset.range n).image fun k => stepEdge (a k) (xs k) (xs (k + 1))).card ≤
      ((Finset.range (n + 1)).image xs).card := by
    have h2 := Finset.card_le_card (usedEdges_subset_edgeSet σ hwalk)
    have e1 : ((Finset.range (n + 1)).image xs) = visited w xs := rfl
    have e2 : ((Finset.range n).image fun k => stepEdge (a k) (xs k) (xs (k + 1))) =
      usedEdges w xs := rfl
    rw [e1, e2, hvis, Finset.card_univ]
    exact h2.trans (not_lt.1 hlt)
  obtain ⟨c, L, k, hc, hinv, hx, hL, hk, hmk, ha, hxL, hdist, -⟩ :=
    exists_cancel_winding_edges σ hσinj n hn a xs hstep hred' hclosed hev
  -- the units along the walk
  let D : ℕ → (R2 →L[ℝ] R2)ˣ := fun j => F.letterUnit (a j) (pt (xs j)) (pt (xs (j + 1)))
  have hD : ∀ j < w.length, (D j : R2 →L[ℝ] R2) =
      (F.letterCM (letterAt w j)).derT (F.stepPos w x j) := by
    intro j hj
    simp only [D, hxs j hj.le, hxs (j + 1) hj]
    exact F.val_letterUnit w x j hj
  have hchain : (F.signedCM w.reverse).derT x = ↑(stepProd D 0 n) := by
    have := F.derT_take_eq_stepProd w x D hD n le_rfl
    rwa [List.take_of_length_le (by simp [hn_def])] at this
  have hprod : stepProd D 0 n = (stepProd D 0 c)⁻¹ * stepProd D c L ^ k * stepProd D 0 c := by
    rw [stepProd_eq_conj _ n c hc.le fun i hi => ?_, hmk]
    · rw [stepProd_mul_eq_pow_of_lt]
      intro i hi
      rw [← hmk] at hi
      simp only [D]
      rw [ha i hi, hxL i hi.le, show c + L + i + 1 = c + L + (i + 1) by ring,
        hxL (i + 1) (by omega), add_assoc]
    · simp only [D]
      have e' : n - 1 - i + 1 = n - i := by omega
      rw [e', hinv i hi, hx i hi.le, show n - 1 - i = n - (i + 1) by omega,
        hx (i + 1) (by omega), F.letterUnit_letterInv]
  -- the matrices
  have hT : (matHom ((F.signedCM w.reverse).derT x) - 1).det = 0 := by
    have h0 := det_matHom_eq_zero hdeg
    have e1 : matHom ((F.signedCM w.reverse).derT x - ContinuousLinearMap.id ℝ R2) =
        matHom ((F.signedCM w.reverse).derT x) - 1 := by
      rw [matHom_apply, matHom_apply, ContinuousLinearMap.toLinearMap_sub, map_sub,
        ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
    rwa [e1] at h0
  set P := stepProd D 0 c
  set Cu := stepProd D c L
  have hPP : matHom ↑P⁻¹ * matHom ↑P = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hres : ((matHom ↑Cu) ^ k - 1).det = 0 := by
    rw [hchain, hprod, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_mul,
      map_pow] at hT
    have e2 : matHom ↑P⁻¹ * matHom ↑Cu ^ k * matHom ↑P - 1 =
        matHom ↑P⁻¹ * (matHom ↑Cu ^ k - 1) * matHom ↑P := by
      rw [mul_sub, sub_mul, mul_one, hPP]
    rw [e2, Matrix.det_mul, Matrix.det_mul] at hT
    have hdP : (matHom ↑P⁻¹).det * (matHom ↑P).det = 1 := by
      rw [← Matrix.det_mul, hPP, Matrix.det_one]
    have h1 : (matHom ↑P⁻¹).det ≠ 0 := left_ne_zero_of_mul_eq_one hdP
    have h2 : (matHom ↑P).det ≠ 0 := right_ne_zero_of_mul_eq_one hdP
    rcases mul_eq_zero.1 hT with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h1
      · exact h
    · exact absurd h h2
  -- the cycle
  have hedge : ∀ j < n, stepEdge (a j) (xs j) (xs (j + 1)) ∈ edgeSet σ := fun j hj =>
    usedEdges_subset_edgeSet σ hwalk (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
  let edgeOf : ℕ → edgeSet σ := fun j =>
    if hj : j < n then ⟨_, hedge j hj⟩ else ⟨_, hedge 0 hn⟩
  have hedgeOf : ∀ j (hj : j < n), (edgeOf j : Bool × Fin v) = stepEdge (a j) (xs j) (xs (j + 1)) :=
    fun j hj => by simp [edgeOf, hj]
  let E : edgeSet σ → RowFrame := fun p =>
    frameOf ((F.sel (p : Bool × Fin v).1).derT (pt (p : Bool × Fin v).2))
  have hmatch : ∀ j < n, useMat (E (edgeOf j)) (a j).2 = matHom ↑(D j) := by
    intro j hj
    have he := hedgeOf j hj
    simp only [E, D, he]
    generalize a j = c' at he ⊢
    obtain ⟨b, s⟩ := c'
    cases s
    · simp only [stepEdge, Bool.false_eq_true, ↓reduceIte, letterUnit]
      rw [matHom_derUnit_inv, ← frameMat_frameOf]
      rfl
    · simp only [stepEdge, ↓reduceIte, letterUnit, useMat]
      rw [frameMat_frameOf]
      rfl
  have hcL : c + L ≤ n := by
    have := Nat.le_mul_of_pos_left L hk
    omega
  let cyc : List (edgeSet σ × Bool) :=
    (List.range L).reverse.map fun i => (edgeOf (c + i), (a (c + i)).2)
  refine ⟨cyc, k, hve, ?_, ?_, hk, ?_⟩
  · simp only [cyc, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff, List.range_eq_nil]
    omega
  · have e3 : cyc.map Prod.fst = (List.range L).reverse.map fun i => edgeOf (c + i) := by
      simp [cyc, Function.comp_def]
    rw [e3]
    refine List.Nodup.map_on (fun i hi i' hi' hii' => ?_) (List.nodup_reverse.2 List.nodup_range)
    rw [List.mem_reverse, List.mem_range] at hi hi'
    have h1 := hedgeOf (c + i) (by omega)
    have h2 := hedgeOf (c + i') (by omega)
    have hval := congrArg Subtype.val hii'
    rw [h1, h2] at hval
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd hval (hdist i i' h hi')
    · exact h
    · exact absurd hval.symm (hdist i' i h hi)
  · have e4 : cycleMat cyc E = matHom ↑Cu := by
      have e5 := map_stepProd (matHom.comp (Units.coeHom _)) D c L
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply] at e5
      rw [e5, stepProd_eq_prod, cycleMat, List.map_map]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_reverse, List.mem_range] at hi
      exact hmatch (c + i) (by omega)
    show ((cycleMat cyc E) ^ k - 1).det = 0
    rw [e4]
    exact hres

end ConservativePair

namespace FactorScheme

variable (Sc : FactorScheme)

/-- **The deterministic bridge for the scheme.** -/
theorem degenerateBridge : Sc.DegenerateBridge := by
  classical
  intro ω w x hw hred hfix hdeg
  obtain ⟨v, σ, pt, hinj, hσ, h⟩ := (Sc.pair ω).degenerate_bridge w x hw hred hfix hdeg
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_finset (Finset.univ.image pt)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hsep' : ∀ i j, i ≠ j → 1 / ((m : ℝ) + 1) ≤ dist (pt i) (pt j) := fun i j hij =>
    hm.le.trans (hsep _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hinj.ne hij))
  refine ⟨v, σ, m, ?_⟩
  rcases h with h | ⟨cyc, k, hc, hne, hnd, hk, hdet⟩
  · exact Or.inl ⟨h, pt, hsep', hσ⟩
  · exact Or.inr ⟨cyc, k, hc, hne, hnd, hk, pt, hsep', hσ, hdet⟩

/-- **`lem:graph`, first two claims** (L567–615): almost surely, the fixed points of every
nonempty reduced word are finitely many and nondegenerate, and there is no finite joint
orbit. -/
theorem graph_ae :
    ∀ᵐ ω ∂paramLaw, (Sc.pair ω).FixNondegenerate ∧ ¬ (Sc.pair ω).HasFiniteJointOrbit :=
  Sc.graph_ae_of_bridge Sc.degenerateBridge

end FactorScheme

end TorusEoA
