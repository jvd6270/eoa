import TorusEoA.TupleLemmaMain
import TorusEoA.SlowProp
import TorusEoA.ContractNet
import TorusEoA.DerivLipschitz
import TorusEoA.PackReturn
import TorusEoA.Rivals

/-!
# `prop:box` (eq:jet): statement and probabilistic half

Torus paper `full proof on the torus/expansion-and-stiffness-on-the-two-torus.tex`, L1011–1073,
with the scales of eq:n: `n = 3^r`, `k = K r`, `T = n^{3/4}`, `M = exp(n^{2/3})`, `τ = δ_k/16`,
and `q = 200`.

* `boxT`, `boxN`, `boxW`: the scales `T_r`, `N_r = ⌈e^{6T}⌉` (cells of side `1/N_r`) and the
  matrix width `e^{−2T}`.
* `FineBox`, `FineBox.mem`: fine boxes (L1013): half-open position cells of the periodic grid of
  side `1/⌈e^{6T}⌉`, half-open cells of width `e^{−2T}` in the four matrix entries (rows of the
  frame), and the sign of the determinant.
* `FineBox.triple`: the box `3D` (closed, without the determinant sign: a superset of the paper's
  `3D`, harmless for the upper bound).
* `ConservativePair.GoodW`: the good words `𝒢_r(x)` of `SlowProp.lean` (slow at `x`, at least
  `n/8` marks); `FactorScheme.BoxBound`: the inequality (eq:jet) at one scale for all `x`, `D`.
* `FactorScheme.Zval`: the random variable `Z(y, D)` of L1048–1052 for the signed law, as the
  normalized count of tuples of `q = 200` reduced words, admissible at `y` with all jets in `3D`.
* `FactorScheme.paramLaw_Z_ge_le`: `lem:tuple` (with `θ = 1/40`) and Markov at `e^{−(71/4)qT}`:
  `𝐐{Z(y, D) ≥ e^{−(71/4)qT}} ≤ e^{−45T}` for all large `r`, uniformly in `y` and boxes `D` in
  the matrix range (`FineBox.InRange`).
* **`FactorScheme.Z_ae`**: union over finite families of sources and boxes with
  `#Y_r · #B_r ≤ e^{40T}` eventually (the paper has `e^{34T + o(T)}`) and Borel–Cantelli.
* `netY`, `boxSet`, `eventually_card_le`: the net of mesh `1/⌈e^{7T}⌉` and the boxes with
  position indices in `[0, N)` meeting the matrix range; their counts multiply to `≤ e^{40T}`.
* `FactorScheme.BridgeAt`: the deterministic bridge (eq:bridge) as a hypothesis;
  `eventually_bridge_arith` and **`FactorScheme.box_ae_of_bridge`** / `box_ae_of_netBridge`: the
  `q`-th root, giving (eq:jet) a.e. once the bridge holds a.e.
* **`FactorScheme.bridgeAt_of`**: the bridge itself, for every pair and all large `r`, from two
  explicit hypotheses: `SignedRivals` (signed `lem:rivals`, `b = 1/8`, `q = 200`, rate
  `200 e^{−cn}`) and `LocalNet` (`lem:local` at the net scale). It moves all tuples to the same
  net point (`exists_netY`), reduces the box modulo the lattice (`FineBox.red`,
  `FineBox.mem_triple_red`, `red_mem_boxSet` via `frame_entry_le`), and counts tuples.
  **`FactorScheme.box_ae_of_rivals_local`** combines everything.
* **Signed `lem:rivals`** (`FactorScheme.signedRivals`, `c = log 9/(16K)`, `K ≥ 4`): `HitX`,
  `hitX_unique`, `pow_mul_card_le_of_inj_cond`, `card_hitX_cond_le` (one conditional step,
  `3^{−k}`), `card_many_hitsX_le` (many hits against fixed targets via `measure_many_hits_le`
  for the uniform law on reduced words), `vtx_reverse_eq_wpos`, `hit_of_nonprivate_mark`,
  `card_hits_path_le`, `card_badTup_le` (the tuple count) and `eventually_rivals_decay`
  (`k 2^{n/k+1} (200(n+1) 3^{−k})^{⌈n/8⌉/k} ≤ e^{−cn}`).
* **`FactorScheme.box_ae_of_local`**: (eq:jet) for a.e. pair and all large `r`, assuming only
  `LocalNet`.

`LocalNet` (`lem:local` for signed slow paths on the torus, at the net scale) is proved in
`LocalNet.lean` (`FactorScheme.localNet`), which also states the unconditional
`FactorScheme.box_ae`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TorusEoA

/-! ### Scales and fine boxes -/

/-- `T_r = n^{3/4}` with `n = 3^r`. -/
def boxT (r : ℕ) : ℝ := ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4)

/-- `M_r = exp(n^{2/3})`. -/
def boxM (r : ℕ) : ℝ := Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3))

/-- Number of position cells per side, `⌈e^{6T}⌉`. -/
def boxN (r : ℕ) : ℕ := ⌈Real.exp (6 * boxT r)⌉₊

/-- Width `e^{−2T}` of the matrix cells. -/
def boxW (r : ℕ) : ℝ := Real.exp (-2 * boxT r)

/-- Indices of a fine box (L1013): a position cell, the cells of the two rows of the derivative
matrix, and the sign of the determinant. -/
structure FineBox where
  pos : Fin 2 → ℤ
  row0 : Fin 2 → ℤ
  row1 : Fin 2 → ℤ
  sgn : Bool

namespace FineBox

/-- Membership of a jet `(z, P)` (`P` by rows) in the fine box `D` at scale `r` (half-open
cells). -/
def mem (r : ℕ) (D : FineBox) (Jt : Torus × RowFrame) : Prop :=
  (∃ x : R2, tproj x = Jt.1 ∧
      ∀ i, (D.pos i : ℝ) / boxN r ≤ x i ∧ x i < ((D.pos i : ℝ) + 1) / boxN r) ∧
    (∀ j, (D.row0 j : ℝ) * boxW r ≤ Jt.2.1 j ∧ Jt.2.1 j < ((D.row0 j : ℝ) + 1) * boxW r) ∧
    (∀ j, (D.row1 j : ℝ) * boxW r ≤ Jt.2.2 j ∧ Jt.2.2 j < ((D.row1 j : ℝ) + 1) * boxW r) ∧
    (0 < rowCross Jt.2.1 Jt.2.2 ↔ D.sgn = true)

/-- Lower corner of the tripled position cell. -/
def lo (r : ℕ) (D : FineBox) : R2 := fun i => ((D.pos i : ℝ) - 1) / boxN r

/-- Lower corner of the tripled first-row cell. -/
def c₁ (r : ℕ) (D : FineBox) : R2 := fun j => ((D.row0 j : ℝ) - 1) * boxW r

/-- Lower corner of the tripled second-row cell. -/
def c₂ (r : ℕ) (D : FineBox) : R2 := fun j => ((D.row1 j : ℝ) - 1) * boxW r

/-- The box `3D`: every width tripled about the same centre (closed cells; the determinant sign
is dropped, which only enlarges the box). -/
def triple (r : ℕ) (D : FineBox) : Set (Torus × RowFrame) :=
  (tproj '' Icc (D.lo r) (D.lo r + fun _ => 3 / (boxN r : ℝ))) ×ˢ
    (Icc (D.c₁ r) (D.c₁ r + fun _ => 3 * boxW r) ×ˢ Icc (D.c₂ r) (D.c₂ r + fun _ => 3 * boxW r))

/-- The box meets the matrix range `|P_{ij}| ≤ M` of slow words (up to one cell). -/
def InRange (r : ℕ) (D : FineBox) : Prop :=
  ∀ j, |(D.row0 j : ℝ)| ≤ boxM r / boxW r + 1 ∧ |(D.row1 j : ℝ)| ≤ boxM r / boxW r + 1

lemma measurableSet_triple (r : ℕ) (D : FineBox) : MeasurableSet (D.triple r) :=
  ((isCompact_Icc.image continuous_tproj).isClosed.measurableSet).prod
    (measurableSet_Icc.prod measurableSet_Icc)

end FineBox

/-! ### Scale facts -/

lemma one_le_boxT (r : ℕ) : 1 ≤ boxT r :=
  Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)

lemma boxT_ge (r : ℕ) : (r : ℝ) ≤ 5 * boxT r := by
  have h3 : (0 : ℝ) < 3 ^ r := by positivity
  have hl : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have e : boxT r = Real.exp (r * Real.log 3 * (3 / 4)) := by
    rw [boxT, Real.rpow_def_of_pos h3, Real.log_pow]
  have := Real.add_one_le_exp (r * Real.log 3 * (3 / 4))
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

lemma boxW_le (r : ℕ) : boxW r ≤ 1 / 3 := by
  have h := one_le_boxT r
  rw [boxW]
  calc Real.exp (-2 * boxT r) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith

lemma boxN_pos (r : ℕ) : 0 < boxN r :=
  Nat.ceil_pos.2 (Real.exp_pos _)

lemma inv_boxN_le (r : ℕ) : 1 / (boxN r : ℝ) ≤ Real.exp (-6 * boxT r) := by
  have h : Real.exp (6 * boxT r) ≤ boxN r := Nat.le_ceil _
  rw [div_le_iff₀ (by exact_mod_cast boxN_pos r)]
  calc (1 : ℝ) = Real.exp (-6 * boxT r) * Real.exp (6 * boxT r) := by
        rw [← Real.exp_add]; simp
    _ ≤ Real.exp (-6 * boxT r) * boxN r := by gcongr

/-! ### The net and the boxes (L1046) -/

/-- Net size per side, `⌈e^{7T}⌉`. -/
def netN (r : ℕ) : ℕ := ⌈Real.exp (7 * boxT r)⌉₊

open Classical in
/-- The torus net of mesh `1/⌈e^{7T}⌉ ≤ e^{−7T}` (L1046). -/
def netY (r : ℕ) : Finset Torus :=
  (Finset.univ : Finset (Fin (netN r) × Fin (netN r))).image fun c =>
    tproj (fun i => ((if i = 0 then c.1 else c.2 : Fin (netN r)) : ℕ) / (netN r : ℝ))

/-- The matrix index bound `⌊M/W⌋ + 1`. -/
def boxL (r : ℕ) : ℕ := ⌊boxM r / boxW r⌋₊ + 1

open Classical in
/-- The fine boxes with position indices in `[0, N)` meeting the matrix range (L1046). -/
def boxSet (r : ℕ) : Finset FineBox :=
  ((Fintype.piFinset fun _ : Fin 2 => Finset.Ico (0 : ℤ) (boxN r)) ×ˢ
    ((Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(boxL r : ℤ)) (boxL r)) ×ˢ
      ((Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(boxL r : ℤ)) (boxL r)) ×ˢ
        (Finset.univ : Finset Bool)))).image fun d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩

lemma inRange_of_mem_boxSet {r : ℕ} {D : FineBox} (h : D ∈ boxSet r) : D.InRange r := by
  simp only [boxSet, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc] at h
  obtain ⟨d, ⟨-, h0, h1, -⟩, rfl⟩ := h
  have hL : (boxL r : ℝ) ≤ boxM r / boxW r + 1 := by
    rw [boxL]; push_cast
    have := Nat.floor_le (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le :
      0 ≤ boxM r / boxW r)
    linarith
  intro j
  have a0 : (-(boxL r : ℝ)) ≤ (d.2.1 j : ℝ) := by exact_mod_cast (h0 j).1
  have b0 : (d.2.1 j : ℝ) ≤ (boxL r : ℝ) := by exact_mod_cast (h0 j).2
  have a1 : (-(boxL r : ℝ)) ≤ (d.2.2.1 j : ℝ) := by exact_mod_cast (h1 j).1
  have b1 : (d.2.2.1 j : ℝ) ≤ (boxL r : ℝ) := by exact_mod_cast (h1 j).2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

open Classical in
lemma card_boxSet_le (r : ℕ) :
    (boxSet r).card ≤ boxN r ^ 2 * ((2 * boxL r + 1) ^ 2 * ((2 * boxL r + 1) ^ 2 * 2)) := by
  refine (Finset.card_image_le).trans (le_of_eq ?_)
  have e2 : ((boxL r : ℤ) + 1 + (boxL r : ℤ)).toNat = 2 * boxL r + 1 := by omega
  simp [Finset.card_product, Fintype.card_piFinset, Int.card_Ico, Int.card_Icc]
  left
  rw [e2]

open Classical in
lemma card_netY_le (r : ℕ) : (netY r).card ≤ netN r ^ 2 := by
  refine (Finset.card_image_le).trans (le_of_eq ?_)
  simp [Finset.card_univ, sq]

lemma ceil_exp_le (a : ℝ) (ha : 0 ≤ a) : (⌈Real.exp a⌉₊ : ℝ) ≤ 2 * Real.exp a := by
  have h1 := Nat.ceil_lt_add_one (Real.exp_pos a).le
  have h2 : 1 ≤ Real.exp a := Real.one_le_exp ha
  linarith

/-- **The union is affordable** (L1046, L1055–1059): `#net · #boxes ≤ e^{40T}` for all large
`r` (the paper's count is `e^{34T + o(T)}`). -/
lemma eventually_card_le :
    ∀ᶠ r : ℕ in atTop, ((netY r).card : ℝ) * (boxSet r).card ≤ Real.exp (40 * boxT r) := by
  set b : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 12) with hb
  have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt hb1
  filter_upwards [ht.eventually (eventually_ge_atTop 20000)] with r hr
  obtain ⟨-, -, e8, e9⟩ := tuple_scales r
  rw [← hb] at e8 e9
  have hT : boxT r = (b ^ r) ^ 9 := e9
  have hM : boxM r = Real.exp ((b ^ r) ^ 8) := by rw [boxM, e8]
  set ρ := b ^ r with hρ
  have hT1 := one_le_boxT r
  have hW0 : 0 < boxW r := Real.exp_pos _
  have hW1 : boxW r ≤ 1 := (boxW_le r).trans (by norm_num)
  have hM1 : 1 ≤ boxM r := Real.one_le_exp (by positivity)
  have hMW : 1 ≤ boxM r / boxW r := by rw [le_div_iff₀ hW0]; linarith
  have hY : ((netY r).card : ℝ) ≤ (2 * Real.exp (7 * boxT r)) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 (card_netY_le r)
    push_cast at this
    refine this.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_exp_le _ (by linarith)) 2)
  have hL : (2 * (boxL r : ℝ) + 1) ≤ 5 * (boxM r / boxW r) := by
    rw [boxL]; push_cast
    have := Nat.floor_le (by linarith : 0 ≤ boxM r / boxW r)
    linarith
  have hN : (boxN r : ℝ) ≤ 2 * Real.exp (6 * boxT r) := ceil_exp_le _ (by linarith)
  have hB : ((boxSet r).card : ℝ) ≤ (2 * Real.exp (6 * boxT r)) ^ 2 *
      ((5 * (boxM r / boxW r)) ^ 2 * ((5 * (boxM r / boxW r)) ^ 2 * 2)) := by
    have := (Nat.cast_le (α := ℝ)).2 (card_boxSet_le r)
    push_cast at this
    refine this.trans ?_
    gcongr
  have hMW' : boxM r / boxW r = Real.exp ((b ^ r) ^ 8 + 2 * boxT r) := by
    rw [hM, boxW, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h20 : (20000 : ℝ) ≤ Real.exp 19999 := by
    have := Real.add_one_le_exp (19999 : ℝ); linarith
  calc ((netY r).card : ℝ) * (boxSet r).card
      ≤ (2 * Real.exp (7 * boxT r)) ^ 2 * ((2 * Real.exp (6 * boxT r)) ^ 2 *
        ((5 * (boxM r / boxW r)) ^ 2 * ((5 * (boxM r / boxW r)) ^ 2 * 2))) := by gcongr
    _ = 20000 * Real.exp (4 * ρ ^ 8 + 34 * boxT r) := by
        rw [hMW']
        simp only [mul_pow, ← Real.exp_nat_mul]
        rw [show (2 : ℝ) ^ 2 * Real.exp (((2 : ℕ) : ℝ) * (7 * boxT r)) * ((2 : ℝ) ^ 2 *
          Real.exp (((2 : ℕ) : ℝ) * (6 * boxT r)) * ((5 : ℝ) ^ 2 * Real.exp (((2 : ℕ) : ℝ) *
          (ρ ^ 8 + 2 * boxT r)) * ((5 : ℝ) ^ 2 * Real.exp (((2 : ℕ) : ℝ) *
          (ρ ^ 8 + 2 * boxT r)) * 2))) = 20000 * (Real.exp (((2 : ℕ) : ℝ) * (7 * boxT r)) *
          Real.exp (((2 : ℕ) : ℝ) * (6 * boxT r)) * Real.exp (((2 : ℕ) : ℝ) *
          (ρ ^ 8 + 2 * boxT r)) * Real.exp (((2 : ℕ) : ℝ) * (ρ ^ 8 + 2 * boxT r))) by ring]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        push_cast
        ring
    _ ≤ Real.exp 19999 * Real.exp (4 * ρ ^ 8 + 34 * boxT r) := by gcongr
    _ ≤ Real.exp (40 * boxT r) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        rw [hT]
        have hρ1 : 1 ≤ ρ := by linarith
        have h8 : 1 ≤ ρ ^ 8 := one_le_pow₀ hρ1
        have : ρ ^ 9 = ρ ^ 8 * ρ := by ring
        nlinarith

/-! ### Reduced words read in the path order -/

lemma reverse_reduced {w : List (Bool × Bool)} (hw : StoppedWord.IsReduced w) (k : ℕ)
    (hk : k + 1 < w.reverse.length) :
    w.reverse[k + 1] ≠ ((w.reverse[k]'(by omega)).1, !(w.reverse[k]'(by omega)).2) := by
  have h : w.reverse.IsChain (fun x y => x ≠ invLetter y) := List.isChain_reverse.2 hw
  have h2 := List.isChain_iff_getElem.1 h k hk
  intro he
  apply h2
  rw [he]
  simp [invLetter]

/-! ### Good words and the statement of `prop:box` -/

namespace ConservativePair

open Classical in
/-- The good words `𝒢_r(x)` (L914–918, as in `tendsto_integral_good`): slow at `x` with
`M = exp(n^{2/3})`, and at least `n/8` marks, `n = 3^r`, `k = K r`, `τ = δ_k/16`. -/
def GoodW (F : ConservativePair) (B : ℝ) (J K r : ℕ) (x : Torus) (w : List (Bool × Bool)) :
    Prop :=
  F.SlowAt w x (Real.exp (((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) ∧
    (3 ^ r : ℝ) / 8 ≤ (((Finset.range (3 ^ r)).filter fun t =>
      F.IsMarkW B J r x w (3 ^ r) (K * r) (treeDelta B J r (K * r) / 16) t).card : ℝ)

end ConservativePair

namespace FactorScheme

variable (Sc : FactorScheme)

open Classical in
/-- `p_D(x)` (L1062): the signed law `𝐏_n` (uniform on `reducedWords n`, `n = 3^r`) of the good
words at `x` whose first jet `J_x w = (w(x), D_x w)` lies in the fine box `D`. The word `w`
(head = last letter) acts as the path `w.reverse`. -/
def pD (B : ℝ) (J K : ℕ) (ω : ParamSpace) (r : ℕ) (x : Torus) (D : FineBox) : ℝ :=
  (((ConservativePair.reducedWords (3 ^ r)).filter fun w =>
      (Sc.pair ω).GoodW B J K r x w ∧ D.mem r (Sc.pathJet ω w.reverse x)).card : ℝ) /
    (ConservativePair.reducedWords (3 ^ r)).card

/-- **(eq:jet) at scale `r`** (L1015–1019): for every source `x` and every fine box `D`,
`p_D(x) ≤ e^{−35T/2}`. -/
def BoxBound (B : ℝ) (J K : ℕ) (ω : ParamSpace) (r : ℕ) : Prop :=
  ∀ (x : Torus) (D : FineBox), Sc.pD B J K ω r x D ≤ Real.exp (-(35 / 2) * boxT r)

/-! ### The random variable `Z(y, D)` -/

/-- The event of `lem:tuple` for a tuple `u` of `200` reduced words (paths `(u p).reverse`):
admissibility at `y` (every path has a vertex `t < n` private in the tuple at radius `τ/2`) and
all jets at `y` in `3D`. -/
def boxTupleEvent (B : ℝ) (J K r : ℕ) (y : Torus) (D : FineBox)
    (u : Fin 200 → ConservativePair.reducedWords (3 ^ r)) : Set ParamSpace :=
  {ω | ∀ p, ∃ t < (u p).1.reverse.length, ∀ p' k, k ≤ (u p').1.reverse.length →
      (p', k) ≠ (p, t) → ConservativePair.treeDelta B J r (K * r) / 16 / 2 <
        dist (Sc.vtx ω (u p).1.reverse y t) (Sc.vtx ω (u p').1.reverse y k)} ∩
    {ω | ∀ p, Sc.pathJet ω (u p).1.reverse y ∈ D.triple r}

open Classical in
/-- The tuples of `boxTupleEvent` realized at `ω`. -/
def boxGoodTup (B : ℝ) (J K r : ℕ) (y : Torus) (D : FineBox) (ω : ParamSpace) :
    Finset (Fin 200 → ConservativePair.reducedWords (3 ^ r)) :=
  Finset.univ.filter fun u => ω ∈ Sc.boxTupleEvent B J K r y D u

/-- **`Z(y, D)`** (L1048–1052): the `𝐏_n^{⊗q}`-probability, `q = 200`, that the tuple is
admissible at `y` and all its jets at `y` lie in `3D`. -/
def Zval (B : ℝ) (J K r : ℕ) (y : Torus) (D : FineBox) (ω : ParamSpace) : ℝ≥0∞ :=
  ((ConservativePair.reducedWords (3 ^ r)).card : ℝ≥0∞)⁻¹ ^ 200 *
    ((Sc.boxGoodTup B J K r y D ω).card : ℝ≥0∞)

/-- **`lem:tuple` and Markov** (L1053–1059) at one scale: for all large `r`, every source `y` and
every fine box `D` in the matrix range,
`𝐐{Z(y, D) ≥ e^{−(71/4)qT}} ≤ e^{−(18−θ)qT} e^{(71/4)qT} = e^{−45T}` (`q = 200`, `θ = 1/40`). -/
theorem paramLaw_Z_ge_le {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (y : Torus) (D : FineBox), D.InRange r →
      paramLaw {ω | ENNReal.ofReal (Real.exp (-(71 / 4) * 200 * boxT r)) ≤
        Sc.Zval B J K r y D ω} ≤ ENNReal.ofReal (Real.exp (-45 * boxT r)) := by
  obtain ⟨r₀, hr₀⟩ := Sc.tuple_lemma hB hJ hBKJ 200 (θ := 1 / 40) (by norm_num)
  refine ⟨r₀, fun r hr y D hD => ?_⟩
  set R := ConservativePair.reducedWords (3 ^ r) with hR
  set c := ENNReal.ofReal (Real.exp (-(71 / 4) * 200 * boxT r)) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have hc' : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set E := ENNReal.ofReal (Real.exp (-(18 - 1 / 40) * (200 : ℕ) * boxT r)) with hEdef
  -- `lem:tuple` for one tuple
  have hone : ∀ u : Fin 200 → R, paramLaw (Sc.boxTupleEvent B J K r y D u) ≤ E := by
    intro u
    have hlen : ∀ p, (u p).1.reverse.length = 3 ^ r := fun p => by
      rw [List.length_reverse]
      exact (ConservativePair.mem_reducedWords.1 (u p).2).1
    have hred : ∀ p k (hk : k + 1 < (u p).1.reverse.length),
        (u p).1.reverse[k + 1] ≠ (((u p).1.reverse[k]'(by omega)).1,
          !((u p).1.reverse[k]'(by omega)).2) :=
      fun p k hk => reverse_reduced (ConservativePair.mem_reducedWords.1 (u p).2).2 k hk
    have hW := boxW_le r
    have hW0 : 0 < boxW r := Real.exp_pos _
    have hrange : ∀ v ∈ Icc (D.c₂ r) (D.c₂ r + fun _ => 3 * Real.exp (-2 * ((3 : ℝ) ^ r) ^
        ((3 : ℝ) / 4))), ∀ j, |v j| ≤ Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3)) + 1 := by
      intro v hv j
      have h1 := hv.1 j
      have h2 := hv.2 j
      have hDj := (hD j).2
      simp only [FineBox.c₂, Pi.add_apply] at h1 h2
      change ((D.row1 j : ℝ) - 1) * boxW r + 3 * boxW r ≥ v j at h2
      rw [abs_le] at hDj ⊢
      have hM : boxM r / boxW r * boxW r = boxM r := div_mul_cancel₀ _ hW0.ne'
      rw [show Real.exp (((3 : ℝ) ^ r) ^ ((2 : ℝ) / 3)) = boxM r from rfl]
      constructor <;> nlinarith
    have hsub : ∀ z P, (z, P) ∈ D.triple r →
        (∃ x ∈ Icc (D.lo r) (D.lo r + fun _ => 3 * Real.exp (-6 * ((3 : ℝ) ^ r) ^
          ((3 : ℝ) / 4))), tproj x = z) ∧
        P ∈ Icc (D.c₁ r) (D.c₁ r + fun _ => 3 * Real.exp (-2 * ((3 : ℝ) ^ r) ^ ((3 : ℝ) / 4)))
          ×ˢ Icc (D.c₂ r) (D.c₂ r + fun _ => 3 * Real.exp (-2 * ((3 : ℝ) ^ r) ^
            ((3 : ℝ) / 4))) := by
      rintro z P ⟨⟨x, hx, rfl⟩, hP⟩
      refine ⟨⟨x, ⟨hx.1, fun i => (hx.2 i).trans ?_⟩, rfl⟩, hP⟩
      simp only [Pi.add_apply]
      have := inv_boxN_le r
      rw [boxT] at this
      gcongr
      linarith [show 3 / (boxN r : ℝ) = 3 * (1 / boxN r) by ring]
    have := hr₀ r hr y (fun p => (u p).1.reverse) hlen hred (D.lo r) (D.c₁ r) (D.c₂ r)
      (D.triple r) (D.measurableSet_triple r) hrange hsub
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rfl
    · rw [hEdef, boxT]
  -- Markov over the tuples
  have hcard : ((Fintype.card (Fin 200 → R) : ℕ) : ℝ≥0∞) * ((R.card : ℝ≥0∞)⁻¹ ^ 200) = 1 := by
    have h0 : (R.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (ConservativePair.card_reducedWords_pos (3 ^ r)).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    push_cast
    rw [← mul_pow, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_pow]
  refine (measure_count_ge_le paramLaw (Sc.boxTupleEvent B J K r y D) (Sc.boxGoodTup B J K r y D)
    (fun ω u hu => by simpa [boxGoodTup] using hu) _ hc hc').trans ?_
  have hsum : ∑ u, paramLaw (Sc.boxTupleEvent B J K r y D u) ≤ ∑ _u : Fin 200 → R, E :=
    Finset.sum_le_sum fun u _ => hone u
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  calc ((R.card : ℝ≥0∞)⁻¹ ^ 200 * ∑ u, paramLaw (Sc.boxTupleEvent B J K r y D u)) / c
      ≤ ((R.card : ℝ≥0∞)⁻¹ ^ 200 * ((Fintype.card (Fin 200 → R) : ℝ≥0∞) * E)) / c := by
        gcongr
    _ = E / c := by rw [← mul_assoc, mul_comm ((R.card : ℝ≥0∞)⁻¹ ^ 200), hcard, one_mul]
    _ = ENNReal.ofReal (Real.exp (-45 * boxT r)) := by
      rw [hEdef, hcdef, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2
      push_cast
      ring

/-- **The probabilistic half of `prop:box`** (L1045–1060): union over finite families of grid
sources `Y r` and fine boxes `Bx r` in the matrix range, with `#Y_r · #B_r ≤ e^{40T}` for all
large `r`, and Borel–Cantelli. For `paramLaw`-a.e. pair, for all large `r`, every grid test
satisfies `Z(y, D) < e^{−(71/4)qT}`. -/
theorem Z_ae {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J) (hBKJ : B ^ (2 * K) ≤ 3 ^ J)
    (Y : ℕ → Finset Torus) (Bx : ℕ → Finset FineBox) (hBx : ∀ r, ∀ D ∈ Bx r, D.InRange r)
    (hcard : ∀ᶠ r in atTop, ((Y r).card : ℝ) * (Bx r).card ≤ Real.exp (40 * boxT r)) :
    ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, ∀ y ∈ Y r, ∀ D ∈ Bx r,
      Sc.Zval B J K r y D ω < ENNReal.ofReal (Real.exp (-(71 / 4) * 200 * boxT r)) := by
  obtain ⟨r₀, hr₀⟩ := Sc.paramLaw_Z_ge_le hB hJ hBKJ
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 hcard
  set Bad : ℕ → Set ParamSpace := fun r => if max r₀ r₁ ≤ r then
    {ω | ∃ y ∈ Y r, ∃ D ∈ Bx r, ENNReal.ofReal (Real.exp (-(71 / 4) * 200 * boxT r)) ≤
      Sc.Zval B J K r y D ω} else ∅ with hBaddef
  have hBad : ∀ r, paramLaw (Bad r) ≤ ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
    intro r
    by_cases hr : max r₀ r₁ ≤ r
    · simp only [Bad, hr, ↓reduceIte]
      have hU : {ω | ∃ y ∈ Y r, ∃ D ∈ Bx r, ENNReal.ofReal (Real.exp (-(71 / 4) * 200 *
          boxT r)) ≤ Sc.Zval B J K r y D ω} = ⋃ y ∈ Y r, ⋃ D ∈ Bx r,
          {ω | ENNReal.ofReal (Real.exp (-(71 / 4) * 200 * boxT r)) ≤ Sc.Zval B J K r y D ω} := by
        ext ω; simp
      rw [hU]
      have h1 : paramLaw (⋃ y ∈ Y r, ⋃ D ∈ Bx r,
          {ω | ENNReal.ofReal (Real.exp (-(71 / 4) * 200 * boxT r)) ≤ Sc.Zval B J K r y D ω}) ≤
          ∑ _y ∈ Y r, ∑ _D ∈ Bx r, ENNReal.ofReal (Real.exp (-45 * boxT r)) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun D hD => ?_)
        exact hr₀ r (le_of_max_le_left hr) y D (hBx r D hD)
      refine h1.trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hc := hr₁ r (le_of_max_le_right hr)
      have hT := boxT_ge r
      calc ((Y r).card : ℝ) * (Bx r).card * Real.exp (-45 * boxT r)
          ≤ Real.exp (40 * boxT r) * Real.exp (-45 * boxT r) := by gcongr
        _ = Real.exp (-(5 * boxT r)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(r : ℝ)) := Real.exp_le_exp.2 (by linarith)
    · simp only [Bad, hr, ↓reduceIte, measure_empty]
      exact zero_le
  have hsum : ∑' r, paramLaw (Bad r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hBad)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) Real.summable_exp_neg_nat]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop (max r₀ r₁)] with r hr hr0
  intro y hy D hD
  have hnot : ω ∉ Bad r := hr
  simp only [Bad, hr0, ↓reduceIte, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
  exact hnot y hy D hD


/-! ### The `q`-th root (end of the proof of `prop:box`, L1062–1069) -/

/-- Eventually `q e^{−c n} + e^{−(71/4) q T} ≤ (e^{−35T/2})^q` (`q = 200`, `n = 3^r`, `c > 0`). -/
lemma eventually_bridge_arith {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop, 200 * Real.exp (-c * 3 ^ r) + Real.exp (-(71 / 4) * 200 * boxT r) ≤
      Real.exp (-(35 / 2) * boxT r) ^ 200 := by
  set b : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 12) with hb
  have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hb3 : 1 < b ^ 3 := one_lt_pow₀ hb1 (by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt hb3
  filter_upwards [ht.eventually (eventually_ge_atTop (3899 / c))] with r hr
  obtain ⟨e12, -, -, e9⟩ := tuple_scales r
  rw [← hb] at e12 e9
  have hT : boxT r = (b ^ r) ^ 9 := e9
  set ρ := b ^ r with hρ
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hb1.le
  have hρ3 : (b ^ 3) ^ r = ρ ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
  rw [hρ3, div_le_iff₀ hc] at hr
  rw [← Real.exp_nat_mul]
  have hT1 := one_le_boxT r
  set A := Real.exp ((200 : ℕ) * (-(35 / 2) * boxT r)) with hA
  have h1 : Real.exp (-(71 / 4) * 200 * boxT r) ≤ A / 2 := by
    have e : Real.exp (-(71 / 4) * 200 * boxT r) = A * Real.exp (-50 * boxT r) := by
      rw [hA, ← Real.exp_add]; push_cast; ring_nf
    rw [e]
    have h50 : Real.exp (-50 * boxT r) ≤ 1 / 2 := by
      rw [show -50 * boxT r = -(50 * boxT r) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (50 * boxT r)
      linarith
    have hA0 : 0 < A := Real.exp_pos _
    nlinarith
  have h2 : 200 * Real.exp (-c * 3 ^ r) ≤ A / 2 := by
    have h400 : (400 : ℝ) ≤ Real.exp 399 := by
      have := Real.add_one_le_exp (399 : ℝ)
      linarith
    have hρ9 : ρ ^ 9 ≤ ρ ^ 9 * ρ ^ 3 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hρ1)
    have hρ9' : 1 ≤ ρ ^ 9 := one_le_pow₀ hρ1
    have key : 399 + (-c * 3 ^ r) ≤ (200 : ℕ) * (-(35 / 2) * boxT r) := by
      rw [e12, hT]
      push_cast
      have : c * (ρ ^ 9 * ρ ^ 3) ≥ 3899 * ρ ^ 9 := by nlinarith
      nlinarith
    have := Real.exp_le_exp.2 key
    rw [Real.exp_add] at this
    have hE := Real.exp_pos (-c * 3 ^ r)
    nlinarith
  linarith

/-- **The deterministic bridge** (eq:bridge, L1062–1068) at scale `r`, with the net `Y r` and
the boxes `Bx r`: for every `x` and fine box `D` there are a grid source `y` and a grid box `D'`
with `p_D(x)^q ≤ q e^{−c n} + Z(y, D')` (`q = 200`, `n = 3^r`). -/
def BridgeAt (B : ℝ) (J K : ℕ) (Y : ℕ → Finset Torus) (Bx : ℕ → Finset FineBox) (c : ℝ)
    (ω : ParamSpace) (r : ℕ) : Prop :=
  ∀ (x : Torus) (D : FineBox), ∃ y ∈ Y r, ∃ D' ∈ Bx r,
    Sc.pD B J K ω r x D ^ 200 ≤ 200 * Real.exp (-c * 3 ^ r) + (Sc.Zval B J K r y D' ω).toReal

/-- **`prop:box` from the bridge** (L1045–1069): the probabilistic half `Z_ae` together with
the deterministic bridge (eq:bridge) and the `q`-th root give (eq:jet) for almost every pair and
all large `r`. -/
theorem box_ae_of_bridge {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) (Y : ℕ → Finset Torus) (Bx : ℕ → Finset FineBox)
    (hBx : ∀ r, ∀ D ∈ Bx r, D.InRange r)
    (hcard : ∀ᶠ r in atTop, ((Y r).card : ℝ) * (Bx r).card ≤ Real.exp (40 * boxT r))
    {c : ℝ} (hc : 0 < c)
    (hbridge : ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, Sc.BridgeAt B J K Y Bx c ω r) :
    ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, Sc.BoxBound B J K ω r := by
  filter_upwards [Sc.Z_ae hB hJ hBKJ Y Bx hBx hcard, hbridge] with ω hZ hb
  filter_upwards [hZ, hb, eventually_bridge_arith hc] with r hZr hbr har
  intro x D
  obtain ⟨y, hy, D', hD', hle⟩ := hbr x D
  have hz := hZr y hy D' hD'
  have hz' : (Sc.Zval B J K r y D' ω).toReal ≤ Real.exp (-(71 / 4) * 200 * boxT r) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz.le
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hp0 : 0 ≤ Sc.pD B J K ω r x D := by unfold pD; positivity
  exact (pow_le_pow_iff_left₀ hp0 (Real.exp_pos _).le (by norm_num : (200 : ℕ) ≠ 0)).1
    (hle.trans (by linarith))

/-- **`prop:box` from the bridge, concrete grids**: with the torus net `netY` (mesh
`1/⌈e^{7T}⌉`) and the boxes `boxSet` (positions in `[0, N)`, matrix range), the bridge
(eq:bridge) for almost every pair gives (eq:jet) for almost every pair and all large `r`. -/
theorem box_ae_of_netBridge {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) {c : ℝ} (hc : 0 < c)
    (hbridge : ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, Sc.BridgeAt B J K netY boxSet c ω r) :
    ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, Sc.BoxBound B J K ω r :=
  Sc.box_ae_of_bridge hB hJ hBKJ netY boxSet (fun _ _ hD => inRange_of_mem_boxSet hD)
    eventually_card_le hc hbridge

-- The unconditional `prop:box` (L1015–1020) is `FactorScheme.box_ae` in `LocalNet.lean`.

end FactorScheme

/-! ### The deterministic bridge from `lem:rivals` and `lem:local` (L1062–1068) -/
namespace FineBox

/-- Reduction of the position indices modulo `N` (the same set of jets). -/
def red (r : ℕ) (D : FineBox) : FineBox :=
  ⟨fun i => D.pos i % (boxN r : ℤ), D.row0, D.row1, D.sgn⟩

lemma lat_sub (m d : Fin 2 → ℤ) : lat m - lat d = lat (m - d) := by
  funext i; simp [lat]

/-- **Jets near a jet in `D` lie in `3D`** (L1064): a position change `≤ 1/N` and entry changes
`≤ e^{−2T}`. -/
lemma mem_triple_red {r : ℕ} {D : FineBox} {Jt Jt' : Torus × RowFrame}
    (h : D.mem r Jt) (hz : dist Jt.1 Jt'.1 ≤ 1 / (boxN r : ℝ))
    (h1 : ∀ j, |Jt.2.1 j - Jt'.2.1 j| ≤ boxW r) (h2 : ∀ j, |Jt.2.2 j - Jt'.2.2 j| ≤ boxW r) :
    Jt' ∈ (D.red r).triple r := by
  obtain ⟨z, P⟩ := Jt
  obtain ⟨z', P'⟩ := Jt'
  simp only at hz h1 h2
  obtain ⟨⟨a, ha0, ha⟩, hr0, hr1, -⟩ := h
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z'
  obtain ⟨m, hm⟩ := exists_rep_dist_eq a b
  have hN : (0 : ℝ) < boxN r := by exact_mod_cast boxN_pos r
  set d : Fin 2 → ℤ := fun i => D.pos i / (boxN r : ℤ) with hd
  have hz' : dist a (b + lat m) ≤ 1 / (boxN r : ℝ) := by
    rw [hm]; simp only at ha0; rw [← ha0] at hz; exact hz
  refine ⟨⟨b + lat (m - d), ⟨fun i => ?_, fun i => ?_⟩, tproj_add_lat b _⟩, ⟨fun j => ?_, fun j => ?_⟩,
    ⟨fun j => ?_, fun j => ?_⟩⟩
  · have hi := (dist_le_pi_dist a (b + lat m) i).trans hz'
    rw [Real.dist_eq, abs_le] at hi
    have hl := (le_div_iff₀ hN).1 hi.2
    obtain ⟨hai1, -⟩ := ha i
    rw [div_le_iff₀ hN] at hai1
    have e : (((D.pos i % (boxN r : ℤ) : ℤ)) : ℝ) = D.pos i - (boxN r : ℝ) * (d i) := by
      rw [Int.emod_def]; push_cast; ring
    simp only [FineBox.lo, FineBox.red, Pi.add_apply, lat, Pi.sub_apply, e]
    push_cast
    rw [div_le_iff₀ hN]
    simp only [Pi.add_apply, lat] at hl
    nlinarith
  · have hi := (dist_le_pi_dist a (b + lat m) i).trans hz'
    rw [Real.dist_eq, abs_le] at hi
    have hl := (le_div_iff₀ hN).1 (neg_le.1 hi.1)
    obtain ⟨-, hai2⟩ := ha i
    rw [lt_div_iff₀ hN] at hai2
    have e : (((D.pos i % (boxN r : ℤ) : ℤ)) : ℝ) = D.pos i - (boxN r : ℝ) * (d i) := by
      rw [Int.emod_def]; push_cast; ring
    simp only [FineBox.lo, FineBox.red, Pi.add_apply, lat, Pi.sub_apply, e]
    push_cast
    have e3 : ((D.pos i : ℝ) - (boxN r : ℝ) * d i - 1) / (boxN r : ℝ) + 3 / (boxN r : ℝ) =
        ((D.pos i : ℝ) - (boxN r : ℝ) * d i + 2) / (boxN r : ℝ) := by
      ring
    rw [e3, le_div_iff₀ hN]
    simp only [Pi.add_apply, lat] at hl
    nlinarith
  · have := abs_le.1 (h1 j); have := (hr0 j).1
    simp only [FineBox.c₁, FineBox.red]; nlinarith
  · have := abs_le.1 (h1 j); have := (hr0 j).2
    simp only [FineBox.c₁, FineBox.red, Pi.add_apply]; nlinarith
  · have := abs_le.1 (h2 j); have := (hr1 j).1
    simp only [FineBox.c₂, FineBox.red]; nlinarith
  · have := abs_le.1 (h2 j); have := (hr1 j).2
    simp only [FineBox.c₂, FineBox.red, Pi.add_apply]; nlinarith

end FineBox

lemma exists_netY (r : ℕ) (x : Torus) : ∃ y ∈ netY r, dist x y ≤ 1 / (netN r : ℝ) := by
  classical
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hN0 : 0 < netN r := Nat.ceil_pos.2 (Real.exp_pos _)
  have hN : (0 : ℝ) < netN r := by exact_mod_cast hN0
  have hNz : (0 : ℤ) < netN r := by exact_mod_cast hN0
  set mm : Fin 2 → ℤ := fun i => ⌊a i * netN r⌋ with hmm
  set c : Fin 2 → ℤ := fun i => mm i % (netN r : ℤ) with hc
  set dd : Fin 2 → ℤ := fun i => mm i / (netN r : ℤ) with hdd
  have hc0 : ∀ i, 0 ≤ c i := fun i => Int.emod_nonneg _ hNz.ne'
  have hcN : ∀ i, c i < netN r := fun i => Int.emod_lt_of_pos _ hNz
  set f : Fin 2 → Fin (netN r) := fun i => ⟨(c i).toNat, by have := hc0 i; have := hcN i; omega⟩
    with hf
  refine ⟨tproj (fun i => ((if i = 0 then f 0 else f 1 : Fin (netN r)) : ℕ) / (netN r : ℝ)),
    Finset.mem_image.2 ⟨(f 0, f 1), Finset.mem_univ _, rfl⟩, ?_⟩
  have hg : (fun i : Fin 2 => ((if i = 0 then f 0 else f 1 : Fin (netN r)) : ℕ) / (netN r : ℝ)) =
      fun i => (c i : ℝ) / netN r := by
    funext i
    have e : ∀ i, (((c i).toNat : ℕ) : ℝ) = (c i : ℝ) := fun i => by
      have := hc0 i
      exact_mod_cast Int.toNat_of_nonneg this
    fin_cases i <;> simp [hf, e]
  rw [hg, ← tproj_add_lat _ dd]
  refine (dist_tproj_le_dist _ _).trans ?_
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  simp only [Pi.add_apply, lat, Real.dist_eq]
  have e : (c i : ℝ) / netN r + dd i = (mm i : ℝ) / netN r := by
    have h : (c i : ℝ) = mm i - netN r * dd i := by
      simp only [hc, hdd]; rw [Int.emod_def]; push_cast; ring
    rw [h]; field_simp; ring
  have h1 := Int.floor_le (a i * netN r)
  have h2 := Int.lt_floor_add_one (a i * netN r)
  rw [e, show a i - (mm i : ℝ) / netN r = (a i * netN r - mm i) / netN r by field_simp,
    abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN, abs_le]
  simp only [hmm] at h1 h2 ⊢
  constructor <;> linarith

lemma frame_entry_le (X : R2 →L[ℝ] R2) (i j : Fin 2) :
    |LinearMap.toMatrix' (X : R2 →ₗ[ℝ] R2) i j| ≤ ‖X‖ := by
  classical
  rw [LinearMap.toMatrix'_apply]
  calc |(X : R2 →ₗ[ℝ] R2) (Pi.single j 1) i| = ‖X (Pi.single j 1) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖X (Pi.single j 1)‖ := norm_le_pi_norm _ i
    _ ≤ ‖X‖ * ‖(Pi.single j 1 : R2)‖ := X.le_opNorm _
    _ = ‖X‖ := by rw [Pi.norm_single, norm_one, mul_one]

namespace FactorScheme

variable (Sc : FactorScheme)

/-- Privacy at radius `v`, at the source `x`, of the vertex `t` of path `p` in the tuple `u`
(L785): farther than `v` from every other vertex occurrence `(p', k)`, `k ≤ n`. -/
def TPriv (ω : ParamSpace) (r : ℕ) (x : Torus)
    (u : Fin 200 → ConservativePair.reducedWords (3 ^ r)) (v : ℝ) (p : Fin 200) (t : ℕ) : Prop :=
  ∀ (p' : Fin 200) (k : ℕ), k ≤ 3 ^ r → (p', k) ≠ (p, t) →
    v < dist (Sc.vtx ω (u p).1.reverse x t) (Sc.vtx ω (u p').1.reverse x k)

open Classical in
/-- The tuples of `200` reduced words in which some path has at least `n/8` marks that are not
private at radius `τ` (the event of `lem:rivals` with `b = 1/8`). -/
def badTup (B : ℝ) (J K : ℕ) (ω : ParamSpace) (r : ℕ) (x : Torus) :
    Finset (Fin 200 → ConservativePair.reducedWords (3 ^ r)) :=
  Finset.univ.filter fun u => ∃ p, (3 ^ r : ℝ) / 8 ≤ (((Finset.range (3 ^ r)).filter fun t =>
      (Sc.pair ω).IsMarkW B J r x (u p).1 (3 ^ r) (K * r)
        (ConservativePair.treeDelta B J r (K * r) / 16) t ∧
      ¬ Sc.TPriv ω r x u (ConservativePair.treeDelta B J r (K * r) / 16) p t).card : ℝ)

/-- **Signed `lem:rivals`** (L787–806) with `b = 1/8` and `q = 200` words uniform on the reduced
words: the fraction of bad tuples is at most `q e^{−c n}` for all large `r`, uniformly in the
pair and the root. -/
def SignedRivals (B : ℝ) (J K : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ r in atTop, ∀ (ω : ParamSpace) (x : Torus), ((Sc.badTup B J K ω r x).card : ℝ) ≤
    200 * Real.exp (-c * 3 ^ r) * ((ConservativePair.reducedWords (3 ^ r)).card : ℝ) ^ 200

/-- **`lem:local` at the net scale** (L985–991, L1064): for all large `r`, moving the source of
a slow path by at most the mesh `1/⌈e^{7T}⌉` moves every vertex by at most `τ/4`, the endpoint
by at most `1/⌈e^{6T}⌉`, and every entry of the final derivative by at most `e^{−2T}`. -/
def LocalNet (B : ℝ) (J K : ℕ) : Prop :=
  ∀ᶠ r in atTop, ∀ (ω : ParamSpace) (x y : Torus), dist x y ≤ 1 / (netN r : ℝ) →
    ∀ w ∈ ConservativePair.reducedWords (3 ^ r),
      (Sc.pair ω).SlowAt w x (Real.exp (((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) →
      (∀ t ≤ 3 ^ r, dist (Sc.vtx ω w.reverse x t) (Sc.vtx ω w.reverse y t) ≤
          ConservativePair.treeDelta B J r (K * r) / 16 / 4) ∧
      dist (Sc.pathJet ω w.reverse x).1 (Sc.pathJet ω w.reverse y).1 ≤ 1 / (boxN r : ℝ) ∧
      (∀ j, |(Sc.pathJet ω w.reverse x).2.1 j - (Sc.pathJet ω w.reverse y).2.1 j| ≤ boxW r) ∧
      (∀ j, |(Sc.pathJet ω w.reverse x).2.2 j - (Sc.pathJet ω w.reverse y).2.2 j| ≤ boxW r)

lemma zero_mem_boxSet (r : ℕ) : (⟨0, 0, 0, true⟩ : FineBox) ∈ boxSet r := by
  classical
  simp only [boxSet, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_Ico, Finset.mem_univ, and_true]
  refine ⟨(0, 0, 0, true), ⟨fun _ => ⟨le_rfl, show (0 : ℤ) < (boxN r : ℤ) by exact_mod_cast boxN_pos r⟩,
    fun _ => ⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp⟩⟩, rfl⟩

lemma row_mem_of {r : ℕ} {m : ℤ} {v : ℝ} (hv : |v| ≤ boxM r)
    (h : (m : ℝ) * boxW r ≤ v ∧ v < ((m : ℝ) + 1) * boxW r) :
    m ∈ Finset.Icc (-(boxL r : ℤ)) (boxL r) := by
  have hW0 : 0 < boxW r := Real.exp_pos _
  have hMW : 0 ≤ boxM r / boxW r := div_nonneg (Real.exp_pos _).le hW0.le
  have hfl := Nat.lt_floor_add_one (boxM r / boxW r)
  rw [abs_le] at hv
  have h1 : (m : ℝ) ≤ boxM r / boxW r := by rw [le_div_iff₀ hW0]; linarith
  have h2 : -(boxM r / boxW r) < (m : ℝ) + 1 := by
    rw [← neg_div, div_lt_iff₀ hW0]; linarith
  have h1' : (m : ℝ) < (⌊boxM r / boxW r⌋₊ : ℝ) + 1 := by linarith
  have h2' : -((⌊boxM r / boxW r⌋₊ : ℝ) + 1) < (m : ℝ) + 1 := by linarith
  have i1 : m < (⌊boxM r / boxW r⌋₊ : ℤ) + 1 := by exact_mod_cast h1'
  have i2 : -((⌊boxM r / boxW r⌋₊ : ℤ) + 1) < m + 1 := by exact_mod_cast h2'
  rw [Finset.mem_Icc, boxL]
  push_cast
  constructor <;> omega

lemma red_mem_boxSet {r : ℕ} {D : FineBox} {P : RowFrame}
    (hP : ∀ j, |P.1 j| ≤ boxM r ∧ |P.2 j| ≤ boxM r)
    (h0 : ∀ j, (D.row0 j : ℝ) * boxW r ≤ P.1 j ∧ P.1 j < ((D.row0 j : ℝ) + 1) * boxW r)
    (h1 : ∀ j, (D.row1 j : ℝ) * boxW r ≤ P.2 j ∧ P.2 j < ((D.row1 j : ℝ) + 1) * boxW r) :
    D.red r ∈ boxSet r := by
  classical
  have hNz : (0 : ℤ) < boxN r := by exact_mod_cast boxN_pos r
  simp only [boxSet, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Ico, Finset.mem_univ, and_true]
  refine ⟨((D.red r).pos, D.row0, D.row1, D.sgn), ⟨fun i => ⟨Int.emod_nonneg _ hNz.ne',
    Int.emod_lt_of_pos _ hNz⟩, fun j => row_mem_of (hP j).1 (h0 j),
    fun j => row_mem_of (hP j).2 (h1 j)⟩, rfl⟩

set_option maxRecDepth 20000 in
/-- **The deterministic bridge** (eq:bridge, L1062–1068) from the signed `lem:rivals` and
`lem:local` at the net scale. -/
theorem bridgeAt_of {B : ℝ} {J K : ℕ} {c : ℝ} (hR : Sc.SignedRivals B J K c)
    (hL : Sc.LocalNet B J K) (ω : ParamSpace) :
    ∀ᶠ r in atTop, Sc.BridgeAt B J K netY boxSet c ω r := by
  classical
  filter_upwards [hR, hL] with r hRr hLr
  intro x D
  obtain ⟨y, hy, hxy⟩ := exists_netY r x
  set R := ConservativePair.reducedWords (3 ^ r) with hRdef
  set τ := ConservativePair.treeDelta B J r (K * r) / 16 with hτ
  set S := R.filter fun w => (Sc.pair ω).GoodW B J K r x w ∧ D.mem r (Sc.pathJet ω w.reverse x)
    with hSdef
  have hR0 : (0 : ℝ) < R.card := by exact_mod_cast ConservativePair.card_reducedWords_pos _
  have hpD : Sc.pD B J K ω r x D = (S.card : ℝ) / R.card := rfl
  by_cases hS : S = ∅
  · refine ⟨y, hy, ⟨0, 0, 0, true⟩, zero_mem_boxSet r, ?_⟩
    rw [hpD, hS, Finset.card_empty, Nat.cast_zero, zero_div, zero_pow (by norm_num)]
    positivity
  obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.2 hS
  -- the box meets the matrix range
  have hslowM : ∀ w ∈ S, ∀ j, |(Sc.pathJet ω w.reverse x).2.1 j| ≤ boxM r ∧
      |(Sc.pathJet ω w.reverse x).2.2 j| ≤ boxM r := by
    intro w hw j
    have hs := ((Finset.mem_filter.1 hw).2.1.1) 0 (Nat.zero_le _)
    rw [List.drop_zero] at hs
    have hM : Real.exp (((3 ^ r : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) = boxM r := by
      rw [boxM]; push_cast; rfl
    rw [hM] at hs
    exact ⟨(frame_entry_le _ 0 j).trans hs, (frame_entry_le _ 1 j).trans hs⟩
  have hDmem := (Finset.mem_filter.1 hw0).2.2
  refine ⟨y, hy, D.red r, red_mem_boxSet (hslowM w0 hw0) hDmem.2.1 hDmem.2.2.1, ?_⟩
  -- the tuples of good words with jets in `D`
  set T : Finset (Fin 200 → R) := Fintype.piFinset fun _ => S.subtype (· ∈ R) with hT
  have hTcard : (T.card : ℝ) = (S.card : ℝ) ^ 200 := by
    have : (S.subtype (· ∈ R)).card = S.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun w hw => Finset.mem_of_mem_filter _ hw]
    rw [hT, Fintype.card_piFinset, Finset.prod_const, this, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hsub : T ⊆ Sc.badTup B J K ω r x ∪ Sc.boxGoodTup B J K r y (D.red r) ω := by
    intro u hu
    rw [Finset.mem_union]
    by_cases hb : u ∈ Sc.badTup B J K ω r x
    · exact Or.inl hb
    right
    have huS : ∀ p, (u p).1 ∈ S := fun p => by
      have := Fintype.mem_piFinset.1 hu p
      exact (Finset.mem_subtype.1 this)
    have hloc : ∀ p, _ := fun p => hLr ω x y hxy (u p).1 (u p).2
      (Finset.mem_filter.1 (huS p)).2.1.1
    have hlen : ∀ p, (u p).1.reverse.length = 3 ^ r := fun p => by
      rw [List.length_reverse]; exact (ConservativePair.mem_reducedWords.1 (u p).2).1
    unfold boxGoodTup
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun p => ?_, fun p => ?_⟩⟩
    · -- a private mark
      have hgood := (Finset.mem_filter.1 (huS p)).2.1.2
      have hnb : ¬ (3 ^ r : ℝ) / 8 ≤ (((Finset.range (3 ^ r)).filter fun t =>
          (Sc.pair ω).IsMarkW B J r x (u p).1 (3 ^ r) (K * r) τ t ∧
          ¬ Sc.TPriv ω r x u τ p t).card : ℝ) := fun h =>
        hb (by simp only [badTup, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨p, h⟩)
      obtain ⟨t, ht, hmk, hpriv⟩ : ∃ t ∈ Finset.range (3 ^ r),
          (Sc.pair ω).IsMarkW B J r x (u p).1 (3 ^ r) (K * r) τ t ∧ Sc.TPriv ω r x u τ p t := by
        by_contra hne
        push Not at hne
        apply hnb
        refine hgood.trans (Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_))
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, ht.2, hne t ht.1 ht.2⟩
      have htn := Finset.mem_range.1 ht
      refine ⟨t, by rw [hlen]; exact htn, fun p' k hk hne => ?_⟩
      rw [hlen] at hk
      have h1 := hpriv p' k hk hne
      have h2 := (hloc p).1 t htn.le
      have h3 := (hloc p').1 k hk
      have tri := dist_triangle4 (Sc.vtx ω (u p).1.reverse x t) (Sc.vtx ω (u p).1.reverse y t)
        (Sc.vtx ω (u p').1.reverse y k) (Sc.vtx ω (u p').1.reverse x k)
      rw [dist_comm (Sc.vtx ω (u p').1.reverse y k)] at tri
      linarith
    · exact FineBox.mem_triple_red (Finset.mem_filter.1 (huS p)).2.2 (hloc p).2.1
        (hloc p).2.2.1 (hloc p).2.2.2
  have hcount := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans
    (Finset.card_union_le _ _))
  push_cast at hcount
  have hbad := hRr ω x
  have hZ : (Sc.Zval B J K r y (D.red r) ω).toReal =
      ((R.card : ℝ)⁻¹) ^ 200 * (Sc.boxGoodTup B J K r y (D.red r) ω).card := by
    rw [Zval, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [hpD, hZ, div_pow, ← hTcard]
  have hRp : (0 : ℝ) < (R.card : ℝ) ^ 200 := by positivity
  refine (div_le_iff₀ hRp).2 ?_
  have e : ((R.card : ℝ)⁻¹) ^ 200 * (Sc.boxGoodTup B J K r y (D.red r) ω).card *
      (R.card : ℝ) ^ 200 = (Sc.boxGoodTup B J K r y (D.red r) ω).card := by
    rw [inv_pow, mul_comm, ← mul_assoc, mul_inv_cancel₀ hRp.ne', one_mul]
  rw [add_mul, e]
  linarith

/-- **`prop:box` from the signed `lem:rivals` and `lem:local`**: if, for some `c > 0`,
`SignedRivals` and `LocalNet` hold, then (eq:jet) holds for almost every pair and all large
`r`. -/
theorem box_ae_of_rivals_local {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hBKJ : B ^ (2 * K) ≤ 3 ^ J) {c : ℝ} (hc : 0 < c) (hR : Sc.SignedRivals B J K c)
    (hL : Sc.LocalNet B J K) :
    ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, Sc.BoxBound B J K ω r :=
  Sc.box_ae_of_netBridge hB hJ hBKJ hc (Eventually.of_forall fun ω => Sc.bridgeAt_of hR hL ω)

end FactorScheme


/-! ### Toward the signed `lem:rivals`: one conditional step (L792–795) -/

namespace ConservativePair

variable (F : ConservativePair)

/-- **A hit of an external target** (L792–794) for the signed law, in terms of the time-prefix
`p` of length `s + k` (head = last letter): the incoming `k`-block is retained from
`X_s = wordLoc (p.drop k) x` and `X_{s+k} = wordLoc p x` is within `ρ` of the target `z`. -/
def HitX (B : ℝ) (J r k : ℕ) (ρ : ℝ) (x z : Torus) (p : List (Bool × Bool)) : Prop :=
  F.RetL B J r k (F.wordLoc (p.drop k) x) (p.take k) ∧ dist (F.wordLoc p x) z ≤ ρ

/-- Two hits of the same target with the same history coincide (one retained block per
`ρ`-ball, `2ρ < δ_k`). -/
lemma hitX_unique (B : ℝ) (J r k : ℕ) (hk : 1 ≤ k) (ρ : ℝ) (hρ : 2 * ρ < treeDelta B J r k)
    (x z : Torus) {p p' : List (Bool × Bool)} (h : F.HitX B J r k ρ x z p)
    (h' : F.HitX B J r k ρ x z p') (e : p.drop k = p'.drop k) : p = p' := by
  have ht : p.take k = p'.take k := by
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hc := h.1 (j + 1) le_rfl
    have hc' := h'.1 (j + 1) le_rfl
    rw [Nat.sub_self, List.drop_zero] at hc hc'
    rw [← e] at hc'
    have hsep := F.dist_retained_sibling B J r _ j hc hc' hne
    have h1 := h.2
    have h2 := h'.2
    have e1 : F.wordLoc p x = F.wordLoc (p.take (j + 1)) (F.wordLoc (p.drop (j + 1)) x) := by
      rw [← wordLoc_append, List.take_append_drop]
    have e2 : F.wordLoc p' x = F.wordLoc (p'.take (j + 1)) (F.wordLoc (p.drop (j + 1)) x) := by
      rw [e, ← wordLoc_append, List.take_append_drop]
    rw [e1] at h1
    rw [e2] at h2
    have := dist_triangle_right (F.wordLoc (p.take (j + 1)) (F.wordLoc (p.drop (j + 1)) x))
      (F.wordLoc (p'.take (j + 1)) (F.wordLoc (p.drop (j + 1)) x)) z
    linarith
  rw [← List.take_append_drop k p, ← List.take_append_drop k p', ht, e]

open Classical in
/-- **Conditional counting for the signed law**: if a property `P` of time-prefixes of length
`s + k` determines the last `k` letters from the first `s` and implies a property `A` of the
first `s`, then `3^k #{P} ≤ #{A}` among the reduced words of length `n`. Thus
`𝐏_n(P | history A) ≤ 3^{−k}`. -/
lemma pow_mul_card_le_of_inj_cond (P A : List (Bool × Bool) → Prop) {s k n : ℕ} (hk : 1 ≤ k)
    (h : s + k ≤ n)
    (hP : ∀ p ∈ reducedWords (s + k), ∀ p' ∈ reducedWords (s + k), P p → P p' →
      p.drop k = p'.drop k → p = p')
    (hPA : ∀ p, P p → A (p.drop k)) :
    3 ^ k * ((reducedWords n).filter fun w => P (w.drop (n - (s + k)))).card ≤
      ((reducedWords n).filter fun w => A (w.drop (n - s))).card := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · by_cases hA : A []
    · have hall : ((reducedWords n).filter fun w => A (w.drop (n - 0))) = reducedWords n := by
        refine Finset.filter_true_of_mem fun w hw => ?_
        rw [Nat.sub_zero, ← (mem_reducedWords.1 hw).1, List.drop_length]
        exact hA
      rw [hall]
      exact pow_mul_card_le_of_inj P hk h hP
    · have hnone : ((reducedWords n).filter fun w => P (w.drop (n - (0 + k)))) = ∅ := by
        refine Finset.filter_false_of_mem fun w hw hPw => hA ?_
        have := hPA _ hPw
        rwa [List.drop_drop, show n - (0 + k) + k = n by omega,
          ← (mem_reducedWords.1 hw).1, List.drop_length] at this
      rw [hnone, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  rw [card_filter_drop_reducedWords' P (by omega) h, card_filter_drop_reducedWords' A hs (by omega)]
  have hinj : ((reducedWords (s + k)).filter P).card ≤ ((reducedWords s).filter A).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.drop k) (fun p hp => ?_)
      (fun p hp p' hp' e => ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_reducedWords] at hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_reducedWords]
      exact ⟨⟨by simp [hp.1.1], hp.1.2.drop k⟩, hPA _ hp.2⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
      exact hP p hp.1 p' hp'.1 hp.2 hp'.2 e
  calc 3 ^ k * (3 ^ (n - (s + k)) * ((reducedWords (s + k)).filter P).card)
      ≤ 3 ^ k * (3 ^ (n - (s + k)) * ((reducedWords s).filter A).card) := by gcongr
    _ = 3 ^ (n - s) * ((reducedWords s).filter A).card := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega

open Classical in
/-- **One step of the signed `lem:rivals`** (L792–795): given any history `A` up to time `s`,
the reduced words whose incoming block at time `s + k` is retained and ends within `ρ` of a
fixed target `z` have conditional probability at most `3^{−k}`. -/
lemma card_hitX_cond_le (B : ℝ) (J r k s n : ℕ) (hk : 1 ≤ k) (h : s + k ≤ n) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (x z : Torus) (A : List (Bool × Bool) → Prop) :
    3 ^ k * ((reducedWords n).filter fun w =>
        F.HitX B J r k ρ x z (w.drop (n - (s + k))) ∧ A (w.drop (n - s))).card ≤
      ((reducedWords n).filter fun w => A (w.drop (n - s))).card := by
  have e : ∀ w : List (Bool × Bool), (w.drop (n - (s + k))).drop k = w.drop (n - s) := fun w => by
    rw [List.drop_drop]; congr 1; omega
  have := pow_mul_card_le_of_inj_cond (fun p => F.HitX B J r k ρ x z p ∧ A (p.drop k)) A hk h
    (fun p _ p' _ hp hp' e => F.hitX_unique B J r k hk ρ hρ x z hp.1 hp'.1 e) (fun p hp => hp.2)
  simpa only [e] using this

end ConservativePair


namespace FactorScheme

/-- The vertices of the path `w.reverse` are the positions `X_t` of `MarksSigned.lean`. -/
lemma vtx_reverse_eq_wpos (Sc : FactorScheme) (ω : ParamSpace) (w : List (Bool × Bool))
    (x : Torus) (t : ℕ) : Sc.vtx ω w.reverse x t = (Sc.pair ω).wpos x w w.length t := by
  rw [vtx, ConservativePair.wpos, ConservativePair.wordLoc, List.take_reverse]

end FactorScheme

namespace ConservativePair

variable (F : ConservativePair)

open Classical in
/-- **`lem:rivals` against fixed targets, signed law** (L787–806): among the reduced words of
length `n`, the fraction of those whose path from `x` hits the finite target set `Y` (retained
incoming `k`-block ending within `ρ` of a target) at `m` or more times `k ≤ t < n` is at most
`k 2^{n/k+1} (#Y 3^{−k})^{m/k}`. -/
theorem card_many_hitsX_le (B : ℝ) (J r k : ℕ) (hk : 1 ≤ k) (ρ : ℝ)
    (hρ : 2 * ρ < treeDelta B J r k) (Y : Finset Torus) (x : Torus) (n m : ℕ) :
    ((((reducedWords n).filter fun w => m ≤ ((Finset.range n).filter fun t =>
        k ≤ t ∧ ∃ z ∈ Y, F.HitX B J r k ρ x z (w.drop (n - t))).card).card : ℕ) : ℝ≥0∞) ≤
      k * 2 ^ (n / k + 1) * (Y.card * (3⁻¹ : ℝ≥0∞) ^ k) ^ (m / k) * (reducedWords n).card := by
  set R := reducedWords n with hR
  let mΩ : MeasurableSpace (List (Bool × Bool)) := ⊤
  have hR0 : (R.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_reducedWords_pos n).ne'
  have hRt : (R.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set μ : Measure (List (Bool × Bool)) := (R.card : ℝ≥0∞)⁻¹ • Measure.count.restrict (R : Set _)
    with hμdef
  have hμ : ∀ (S : Set (List (Bool × Bool))) [DecidablePred (· ∈ S)],
      μ S = (R.card : ℝ≥0∞)⁻¹ * ((R.filter (· ∈ S)).card : ℝ≥0∞) := by
    intro S _
    rw [hμdef, smul_apply, Measure.restrict_apply (MeasurableSpace.measurableSet_top),
      smul_eq_mul]
    congr 1
    have : S ∩ (R : Set _) = ((R.filter (· ∈ S) : Finset _) : Set _) := by
      ext w; simp [and_comm]
    rw [this, Measure.count_apply_finset' (MeasurableSpace.measurableSet_top)]
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ]
    have e : (R.filter (· ∈ (Set.univ : Set (List (Bool × Bool))))).card = R.card :=
      congrArg Finset.card (Finset.filter_true_of_mem fun _ _ => Set.mem_univ _)
    rw [e, ENNReal.inv_mul_cancel hR0 hRt]⟩
  set 𝓕 : ℕ → MeasurableSpace (List (Bool × Bool)) :=
    fun s => MeasurableSpace.comap (fun w => w.drop (n - s)) ⊤ with h𝓕
  have hmono : Monotone 𝓕 := by
    intro s s' hss
    simp only [h𝓕]
    have e : (fun w : List (Bool × Bool) => w.drop (n - s)) =
        (fun w => w.drop ((n - s) - (n - s'))) ∘ fun w => w.drop (n - s') := by
      funext w; simp only [Function.comp, List.drop_drop]; congr 1; omega
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  set H : ℕ → Set (List (Bool × Bool)) :=
    fun t => {w | t ≤ n ∧ ∃ z ∈ Y, F.HitX B J r k ρ x z (w.drop (n - t))} with hH
  have hHm : ∀ t, MeasurableSet[𝓕 t] (H t) := fun t =>
    MeasurableSpace.measurableSet_comap.2 ⟨{p | t ≤ n ∧ ∃ z ∈ Y, F.HitX B J r k ρ x z p},
      MeasurableSpace.measurableSet_top, rfl⟩
  have h3 : (3⁻¹ : ℝ≥0∞) ^ k * 3 ^ k = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hp : ∀ t, k ≤ t → ∀ A, MeasurableSet[𝓕 (t - k)] A →
      μ (H t ∩ A) ≤ (Y.card * (3⁻¹ : ℝ≥0∞) ^ k) * μ A := by
    intro t hkt A hA
    obtain ⟨A', -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
    rw [hμ, hμ]
    by_cases htn : t ≤ n
    · -- one target at a time
      have hone : ∀ z ∈ Y, ((R.filter fun w =>
            F.HitX B J r k ρ x z (w.drop (n - (t - k + k))) ∧ w.drop (n - (t - k)) ∈ A').card :
              ℝ≥0∞) ≤ (3⁻¹ : ℝ≥0∞) ^ k *
                ((R.filter (· ∈ (fun w => w.drop (n - (t - k))) ⁻¹' A')).card) := by
        intro z _
        have h := F.card_hitX_cond_le B J r k (t - k) n hk (by omega) ρ hρ x z (· ∈ A')
        have h' : ((3 : ℝ≥0∞) ^ k) * ((R.filter fun w =>
            F.HitX B J r k ρ x z (w.drop (n - (t - k + k))) ∧ w.drop (n - (t - k)) ∈ A').card) ≤
            ((R.filter (· ∈ (fun w => w.drop (n - (t - k))) ⁻¹' A')).card) := by
          have h2 : ((reducedWords n).filter fun w => w.drop (n - (t - k)) ∈ A').card ≤
              (R.filter (· ∈ (fun w => w.drop (n - (t - k))) ⁻¹' A')).card :=
            Finset.card_le_card fun w hw => by
              rw [Finset.mem_filter] at hw ⊢; exact hw
          exact_mod_cast h.trans h2
        calc ((R.filter fun w =>
              F.HitX B J r k ρ x z (w.drop (n - (t - k + k))) ∧ w.drop (n - (t - k)) ∈ A').card :
                ℝ≥0∞)
            = (3⁻¹ : ℝ≥0∞) ^ k * (3 ^ k * ((R.filter fun w =>
              F.HitX B J r k ρ x z (w.drop (n - (t - k + k))) ∧
                w.drop (n - (t - k)) ∈ A').card)) := by rw [← mul_assoc, h3, one_mul]
          _ ≤ _ := by gcongr
      have hsub : R.filter (· ∈ H t ∩ (fun w => w.drop (n - (t - k))) ⁻¹' A') ⊆
          Y.biUnion fun z => R.filter fun w =>
            F.HitX B J r k ρ x z (w.drop (n - (t - k + k))) ∧ w.drop (n - (t - k)) ∈ A' := by
        intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨hwR, ⟨-, z, hz, hhit⟩, hA'⟩ := hw
        refine Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨hwR, ?_, hA'⟩⟩
        rwa [Nat.sub_add_cancel hkt]
      have hc := (Nat.cast_le (α := ℝ≥0∞)).2 ((Finset.card_le_card hsub).trans
        Finset.card_biUnion_le)
      push_cast at hc
      calc (R.card : ℝ≥0∞)⁻¹ * ((R.filter (· ∈ H t ∩
            (fun w => w.drop (n - (t - k))) ⁻¹' A')).card : ℝ≥0∞)
          ≤ (R.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Y, ((R.filter fun w =>
            F.HitX B J r k ρ x z (w.drop (n - (t - k + k))) ∧
              w.drop (n - (t - k)) ∈ A').card : ℝ≥0∞) := by gcongr
        _ ≤ (R.card : ℝ≥0∞)⁻¹ * ∑ _z ∈ Y, (3⁻¹ : ℝ≥0∞) ^ k *
            ((R.filter (· ∈ (fun w => w.drop (n - (t - k))) ⁻¹' A')).card) := by
          gcongr with z hz; exact hone z hz
        _ = (Y.card * (3⁻¹ : ℝ≥0∞) ^ k) * ((R.card : ℝ≥0∞)⁻¹ *
            ((R.filter (· ∈ (fun w => w.drop (n - (t - k))) ⁻¹' A')).card)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    · have : R.filter (· ∈ H t ∩ (fun w => w.drop (n - (t - k))) ⁻¹' A') = ∅ :=
        Finset.filter_false_of_mem fun w _ hw => htn hw.1.1
      rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact zero_le
  have key := measure_many_hits_le μ 𝓕 hmono n k hk H hHm _ hp m
  rw [hμ] at key
  have key2 : (R.card : ℝ≥0∞)⁻¹ * (((R.filter fun w => m ≤ ((Finset.range n).filter fun t =>
        k ≤ t ∧ ∃ z ∈ Y, F.HitX B J r k ρ x z (w.drop (n - t))).card).card : ℕ) : ℝ≥0∞) ≤
      k * 2 ^ (n / k + 1) * (Y.card * (3⁻¹ : ℝ≥0∞) ^ k) ^ (m / k) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)) zero_le) key
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hw ⊢
    refine ⟨hw.1, le_trans hw.2 (Finset.card_le_card fun t ht => ?_)⟩
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨ht.1, ht.2.1, ht.1.le, ht.2.2⟩
  calc _ = (R.card : ℝ≥0∞) * ((R.card : ℝ≥0∞)⁻¹ * (((R.filter fun w => m ≤
          ((Finset.range n).filter fun t => k ≤ t ∧
            ∃ z ∈ Y, F.HitX B J r k ρ x z (w.drop (n - t))).card).card : ℕ) : ℝ≥0∞)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hR0 hRt, one_mul]
    _ ≤ R.card * (k * 2 ^ (n / k + 1) * (Y.card * (3⁻¹ : ℝ≥0∞) ^ k) ^ (m / k)) :=
        mul_le_mul_of_nonneg_left key2 zero_le
    _ = _ := by ring

end ConservativePair

/-! ### Signed `lem:rivals` for tuples (L787–806) -/

namespace FactorScheme

variable (Sc : FactorScheme)

open Classical in
/-- The vertices `X_{p'}(k)`, `p' ≠ p`, `k ≤ n`, of the other paths of the tuple. -/
noncomputable def otherVtx (ω : ParamSpace) (r : ℕ) (x : Torus)
    (u : Fin 200 → ConservativePair.reducedWords (3 ^ r)) (p : Fin 200) : Finset Torus :=
  ((Finset.univ.filter (· ≠ p)) ×ˢ Finset.range (3 ^ r + 1)).image
    fun pk => Sc.vtx ω (u pk.1).1.reverse x pk.2

lemma card_otherVtx_le (ω : ParamSpace) (r : ℕ) (x : Torus)
    (u : Fin 200 → ConservativePair.reducedWords (3 ^ r)) (p : Fin 200) :
    (Sc.otherVtx ω r x u p).card ≤ 200 * (3 ^ r + 1) := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]
  gcongr
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **A non-private mark is a hit of another path** (L792–795): a mark of path `p` at time
`t < n` that is not private in the tuple at radius `τ` has a retained incoming block ending
within `τ` of a vertex of another path (marks are isolated along their own path). -/
lemma hit_of_nonprivate_mark {B : ℝ} {J K : ℕ} (ω : ParamSpace) (r : ℕ) (x : Torus)
    (u : Fin 200 → ConservativePair.reducedWords (3 ^ r)) (p : Fin 200) (t : ℕ)
    (htn : t < 3 ^ r)
    (hmk : (Sc.pair ω).IsMarkW B J r x (u p).1 (3 ^ r) (K * r)
      (ConservativePair.treeDelta B J r (K * r) / 16) t)
    (hnp : ¬ Sc.TPriv ω r x u (ConservativePair.treeDelta B J r (K * r) / 16) p t) :
    K * r ≤ t ∧ ∃ z ∈ Sc.otherVtx ω r x u p, (Sc.pair ω).HitX B J r (K * r)
      (ConservativePair.treeDelta B J r (K * r) / 16) x z ((u p).1.drop (3 ^ r - t)) := by
  classical
  have hlen : ∀ q, (u q).1.length = 3 ^ r := fun q =>
    (ConservativePair.mem_reducedWords.1 (u q).2).1
  obtain ⟨hkt, hret, hiso⟩ := hmk
  unfold TPriv at hnp
  push Not at hnp
  obtain ⟨p', k', hk', hne, hd⟩ := hnp
  refine ⟨hkt, ?_⟩
  by_cases hpp : p' = p
  · subst hpp
    have hkt' : k' ≠ t := fun h => hne (by rw [h])
    have := hiso k' hk' hkt'
    rw [Sc.vtx_reverse_eq_wpos, Sc.vtx_reverse_eq_wpos, hlen] at hd
    linarith
  · refine ⟨Sc.vtx ω (u p').1.reverse x k', ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨(p', k'), Finset.mem_product.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, hpp⟩, Finset.mem_range.2 (by omega)⟩, rfl⟩
    · have e1 : t = (t - K * r) + K * r := by omega
      have h2 := hret
      rw [e1, ConservativePair.blockRetainedW_iff] at h2
      rw [← e1] at h2
      have e2 : ((u p).1.drop (3 ^ r - t)).drop (K * r) =
          (u p).1.drop (3 ^ r - (t - K * r)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [e2]
      exact h2
    · rw [Sc.vtx_reverse_eq_wpos, hlen] at hd
      exact hd

open Classical in
/-- **Signed `lem:rivals` for one path of the tuple** (L787–806): conditioning on the other
`199` words (whose vertices are at most `200 (n+1)` targets), the tuples in which path `p` has
at least `m` hits of the other paths number at most
`|R|^{199} · k 2^{n/k+1} (200 (n+1) 3^{−k})^{m/k} · |R|`. -/
lemma card_hits_path_le {B : ℝ} {J K : ℕ} (ω : ParamSpace) (r : ℕ) (x : Torus) (p : Fin 200)
    (m : ℕ) (hk : 1 ≤ K * r)
    (hρ : 2 * (ConservativePair.treeDelta B J r (K * r) / 16) <
      ConservativePair.treeDelta B J r (K * r)) :
    (((Finset.univ.filter fun u : Fin 200 → ConservativePair.reducedWords (3 ^ r) =>
        m ≤ ((Finset.range (3 ^ r)).filter fun t => K * r ≤ t ∧
          ∃ z ∈ Sc.otherVtx ω r x u p, (Sc.pair ω).HitX B J r (K * r)
            (ConservativePair.treeDelta B J r (K * r) / 16) x z
            ((u p).1.drop (3 ^ r - t))).card).card : ℕ) : ℝ≥0∞) ≤
      ((ConservativePair.reducedWords (3 ^ r)).card : ℝ≥0∞) ^ 199 *
        ((K * r : ℕ) * 2 ^ (3 ^ r / (K * r) + 1) *
          (((200 * (3 ^ r + 1) : ℕ) : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ (K * r)) ^ (m / (K * r)) *
          (ConservativePair.reducedWords (3 ^ r)).card) := by
  set R := ConservativePair.reducedWords (3 ^ r) with hR
  set τ := ConservativePair.treeDelta B J r (K * r) / 16 with hτ
  set s := Finset.univ.filter fun u : Fin 200 → R =>
    m ≤ ((Finset.range (3 ^ r)).filter fun t => K * r ≤ t ∧
      ∃ z ∈ Sc.otherVtx ω r x u p, (Sc.pair ω).HitX B J r (K * r) τ x z
        ((u p).1.drop (3 ^ r - t))).card with hs
  set f : (Fin 200 → R) → (Fin 199 → R) := fun u i => u (p.succAbove i) with hf
  set bd : ℝ≥0∞ := (K * r : ℕ) * 2 ^ (3 ^ r / (K * r) + 1) *
    (((200 * (3 ^ r + 1) : ℕ) : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ (K * r)) ^ (m / (K * r)) * R.card
    with hbd
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  push_cast
  have hfib : ∀ v : Fin 199 → R, ((s.filter fun u => f u = v).card : ℝ≥0∞) ≤ bd := by
    intro v
    by_cases hne : (s.filter fun u => f u = v).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have hagree : ∀ u ∈ s.filter (fun u => f u = v), ∀ p', p' ≠ p → u p' = u₀ p' := by
        intro u hu p' hp'
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp'
        have h1 := (Finset.mem_filter.1 hu).2
        have h2 := (Finset.mem_filter.1 hu₀).2
        exact congrFun (h1.trans h2.symm) i
      have hY : ∀ u ∈ s.filter (fun u => f u = v), Sc.otherVtx ω r x u p =
          Sc.otherVtx ω r x u₀ p := by
        intro u hu
        unfold otherVtx
        refine Finset.image_congr fun pk hpk => ?_
        have hp' : pk.1 ≠ p := by
          simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ,
            true_and, Set.mem_ofPred_eq] at hpk
          exact hpk.1
        simp only [hagree u hu pk.1 hp']
      set Y := Sc.otherVtx ω r x u₀ p with hYdef
      have hcard : (s.filter fun u => f u = v).card ≤ (R.filter fun w => m ≤
          ((Finset.range (3 ^ r)).filter fun t => K * r ≤ t ∧
            ∃ z ∈ Y, (Sc.pair ω).HitX B J r (K * r) τ x z (w.drop (3 ^ r - t))).card).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u p).1) (fun u hu => ?_)
          (fun u hu u' hu' e => ?_)
        · have hu' := Finset.mem_coe.1 hu
          have hus := (Finset.mem_filter.1 (Finset.mem_filter.1 hu').1).2
          rw [hY u hu'] at hus
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(u p).2, hus⟩)
        · funext p'
          by_cases hpp : p' = p
          · subst hpp; exact Subtype.ext e
          · rw [hagree u (Finset.mem_coe.1 hu) p' hpp, hagree u' (Finset.mem_coe.1 hu') p' hpp]
      have hY0 : (Y.card : ℝ≥0∞) ≤ ((200 * (3 ^ r + 1) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Sc.card_otherVtx_le ω r x u₀ p
      calc ((s.filter fun u => f u = v).card : ℝ≥0∞)
          ≤ ((R.filter fun w => m ≤ ((Finset.range (3 ^ r)).filter fun t => K * r ≤ t ∧
            ∃ z ∈ Y, (Sc.pair ω).HitX B J r (K * r) τ x z
              (w.drop (3 ^ r - t))).card).card : ℝ≥0∞) := by exact_mod_cast hcard
        _ ≤ (K * r : ℕ) * 2 ^ (3 ^ r / (K * r) + 1) * (Y.card * (3⁻¹ : ℝ≥0∞) ^ (K * r)) ^
              (m / (K * r)) * R.card :=
            (Sc.pair ω).card_many_hitsX_le B J r (K * r) hk τ hρ Y x (3 ^ r) m
        _ ≤ bd := by rw [hbd]; gcongr
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  calc ∑ v : Fin 199 → R, ((s.filter fun u => f u = v).card : ℝ≥0∞)
      ≤ ∑ _v : Fin 199 → R, bd := Finset.sum_le_sum fun v _ => hfib v
    _ = (R.card : ℝ≥0∞) ^ 199 * bd := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_fin]
        push_cast
        rfl

open Classical in
/-- **Signed `lem:rivals` for tuples, at one scale** (L787–806), `b = 1/8`, `q = 200`: the bad
tuples number at most `200 |R|^{200} k 2^{n/k+1} (200 (n+1) 3^{−k})^{⌈n/8⌉/k}`. -/
lemma card_badTup_le {B : ℝ} {J K : ℕ} (ω : ParamSpace) (r : ℕ) (x : Torus) (hk : 1 ≤ K * r)
    (hρ : 2 * (ConservativePair.treeDelta B J r (K * r) / 16) <
      ConservativePair.treeDelta B J r (K * r)) :
    ((Sc.badTup B J K ω r x).card : ℝ≥0∞) ≤
      200 * (((ConservativePair.reducedWords (3 ^ r)).card : ℝ≥0∞) ^ 199 *
        ((K * r : ℕ) * 2 ^ (3 ^ r / (K * r) + 1) *
          (((200 * (3 ^ r + 1) : ℕ) : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ (K * r)) ^
            (⌈(3 ^ r : ℝ) / 8⌉₊ / (K * r)) *
          (ConservativePair.reducedWords (3 ^ r)).card)) := by
  set m := ⌈(3 ^ r : ℝ) / 8⌉₊ with hm
  have hsub : Sc.badTup B J K ω r x ⊆ Finset.univ.biUnion fun p =>
      Finset.univ.filter fun u : Fin 200 → ConservativePair.reducedWords (3 ^ r) =>
        m ≤ ((Finset.range (3 ^ r)).filter fun t => K * r ≤ t ∧
          ∃ z ∈ Sc.otherVtx ω r x u p, (Sc.pair ω).HitX B J r (K * r)
            (ConservativePair.treeDelta B J r (K * r) / 16) x z
            ((u p).1.drop (3 ^ r - t))).card := by
    intro u hu
    obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hu).2
    refine Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    refine (Nat.ceil_le.2 hp).trans (Finset.card_le_card fun t ht => ?_)
    have ht' := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨ht'.1, Sc.hit_of_nonprivate_mark ω r x u p t
      (Finset.mem_range.1 ht'.1) ht'.2.1 ht'.2.2⟩
  calc ((Sc.badTup B J K ω r x).card : ℝ≥0∞)
      ≤ ∑ p : Fin 200, (((Finset.univ.filter fun u : Fin 200 →
          ConservativePair.reducedWords (3 ^ r) =>
        m ≤ ((Finset.range (3 ^ r)).filter fun t => K * r ≤ t ∧
          ∃ z ∈ Sc.otherVtx ω r x u p, (Sc.pair ω).HitX B J r (K * r)
            (ConservativePair.treeDelta B J r (K * r) / 16) x z
            ((u p).1.drop (3 ^ r - t))).card).card : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin 200, ((ConservativePair.reducedWords (3 ^ r)).card : ℝ≥0∞) ^ 199 *
        ((K * r : ℕ) * 2 ^ (3 ^ r / (K * r) + 1) *
          (((200 * (3 ^ r + 1) : ℕ) : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ (K * r)) ^ (m / (K * r)) *
          (ConservativePair.reducedWords (3 ^ r)).card) :=
        Finset.sum_le_sum fun p _ => Sc.card_hits_path_le ω r x p m hk hρ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

end FactorScheme

/-! ### Exponential decay and the signed `lem:rivals` -/

/-- **Exponential decay of the signed rivals bound** (real form): with `n = 3^r`, `k = K r`,
`K ≥ 4`, `L = ⌈n/8⌉/k`, for all large `r`,
`k 2^{n/k+1} (200 (n+1) 3^{−k})^L ≤ e^{−c n}`, `c = log 9/(16 K)`. -/
lemma eventually_rivals_decay (K : ℕ) (hK : 4 ≤ K) :
    ∀ᶠ r : ℕ in atTop, ((K * r : ℕ) : ℝ) * 2 ^ (3 ^ r / (K * r) + 1) *
      (((200 * (3 ^ r + 1) : ℕ) : ℝ) * (3⁻¹ : ℝ) ^ (K * r)) ^ (⌈(3 ^ r : ℝ) / 8⌉₊ / (K * r)) ≤
      Real.exp (-(Real.log 9 / (16 * K)) * 3 ^ r) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hl9 : 2 ≤ Real.log 9 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hl9' : Real.log 9 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hl2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- `r / 3^r → 0`
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity :
      (0 : ℝ) < 1 / (16 * K * (2 * K + 3)))), eventually_ge_atTop 16] with r hr hr16
  simp only [pow_one] at hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr16' : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  set n : ℕ := 3 ^ r with hn
  have hnR : (n : ℝ) = (3 : ℝ) ^ r := by rw [hn]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by rw [hnR]; positivity
  have hX : (0 : ℝ) < 16 * K * (2 * K + 3) := by positivity
  have hr' : (r : ℝ) ≤ 1 / (16 * K * (2 * K + 3)) * 3 ^ r := by
    rw [div_le_iff₀ (by positivity)] at hr; linarith
  have hrn : (r : ℝ) * (16 * K * (2 * K + 3)) ≤ n := by
    rw [hnR]
    calc (r : ℝ) * (16 * K * (2 * K + 3)) ≤ (1 / (16 * K * (2 * K + 3)) * 3 ^ r) *
          (16 * K * (2 * K + 3)) := by gcongr
      _ = 3 ^ r := by field_simp
  set k : ℕ := K * r with hk
  have hkR : (k : ℝ) = K * r := by rw [hk]; push_cast; ring
  have hk0 : (0 : ℝ) < k := by rw [hkR]; positivity
  set L : ℕ := ⌈(3 ^ r : ℝ) / 8⌉₊ / k with hL
  -- `L ≥ n/(8k) − 1`
  have hLlow : (n : ℝ) / (8 * k) - 1 ≤ L := by
    have h1 : (3 ^ r : ℝ) / 8 ≤ ⌈(3 ^ r : ℝ) / 8⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(3 ^ r : ℝ) / 8⌉₊ : ℕ) : ℝ) < (L + 1) * k := by
      have := Nat.lt_div_mul_add (a := ⌈(3 ^ r : ℝ) / 8⌉₊) (show 0 < K * r from Nat.mul_pos (by omega) (by omega))
      have h3 : ⌈(3 ^ r : ℝ) / 8⌉₊ < (L + 1) * k := by
        rw [hL, hk, add_mul, one_mul]; exact this
      exact_mod_cast h3
    rw [hnR, div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  -- the base is at most `9^{-r}`
  set a : ℝ := ((200 * (3 ^ r + 1) : ℕ) : ℝ) * (3⁻¹ : ℝ) ^ k with ha
  have ha0 : 0 ≤ a := by positivity
  have ha9 : a ≤ Real.exp (-(r * Real.log 9)) := by
    have e9 : Real.exp (-(r * Real.log 9)) = ((3 : ℝ) ^ (2 * r))⁻¹ := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), pow_mul]; norm_num
    have h3r : (729 : ℝ) ≤ 3 ^ r := by
      have : (3 : ℝ) ^ 6 ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith
    have hk4 : (3 : ℝ) ^ (2 * r) * 3 ^ (2 * r) ≤ 3 ^ k := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by rw [hk]; nlinarith)
    have hsq : (3 : ℝ) ^ (2 * r) = (3 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
    have hA : ((200 * (3 ^ r + 1) : ℕ) : ℝ) ≤ 3 ^ (2 * r) := by push_cast; rw [hsq]; nlinarith
    rw [e9]
    calc a = ((200 * (3 ^ r + 1) : ℕ) : ℝ) / 3 ^ k := by rw [ha, inv_pow, div_eq_mul_inv]
      _ ≤ 3 ^ (2 * r) / (3 ^ (2 * r) * 3 ^ (2 * r)) := by gcongr
      _ = ((3 : ℝ) ^ (2 * r))⁻¹ := by field_simp
  -- exponent bookkeeping
  have F1 : (n : ℝ) * Real.log 9 / (8 * K) - r * Real.log 9 ≤ r * L * Real.log 9 := by
    have h := mul_le_mul_of_nonneg_right hLlow (by positivity : (0 : ℝ) ≤ r * Real.log 9)
    have e : ((n : ℝ) / (8 * k) - 1) * (r * Real.log 9) =
        (n : ℝ) * Real.log 9 / (8 * K) - r * Real.log 9 := by
      rw [hkR]; field_simp
    rw [e] at h; linarith
  have F2 : (((n / k : ℕ) : ℝ)) * Real.log 2 ≤ n / (16 * K) := by
    have h1 : (((n / k : ℕ) : ℝ)) ≤ n / k := Nat.cast_div_le
    have h2 : (n : ℝ) / k ≤ n / (16 * K) := by
      rw [hkR]
      exact div_le_div_of_nonneg_left hn0.le (by positivity)
        (by have := mul_le_mul_of_nonneg_left hr16' hK0.le; linarith)
    have h0 : (0 : ℝ) ≤ ((n / k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have F3 : 2 * K * r + 3 * r ≤ (n : ℝ) / (16 * K) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have F4 : (n : ℝ) * 2 / (16 * K) ≤ n * Real.log 9 / (16 * K) := by gcongr
  have F5 : (n : ℝ) * Real.log 9 / (8 * K) = 2 * (n * Real.log 9 / (16 * K)) := by
    field_simp; ring
  have F6 : (n : ℝ) * 2 / (16 * K) = 2 * (n / (16 * K)) := by ring
  have F7 : (r : ℝ) * Real.log 9 ≤ 3 * r := by
    have := mul_le_mul_of_nonneg_left hl9' hr0.le; linarith
  -- assemble
  have hk2 : (k : ℝ) * 2 ≤ Real.exp (2 * K * r) := by
    have := Real.add_one_le_exp (2 * K * r); rw [hkR]; linarith
  have hpow2 : (2 : ℝ) ^ (n / k + 1) = 2 * Real.exp (((n / k : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ, mul_comm]
  have haL : a ^ L ≤ Real.exp (-(r * Real.log 9) * L) := by
    rw [show -(r * Real.log 9) * (L : ℝ) = (L : ℝ) * -(r * Real.log 9) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha0 ha9 L
  have hE := Real.exp_pos (((n / k : ℕ) : ℝ) * Real.log 2)
  have hE' := Real.exp_pos (-(r * Real.log 9) * L)
  calc (k : ℝ) * 2 ^ (n / k + 1) * a ^ L
      ≤ (k : ℝ) * (2 * Real.exp (((n / k : ℕ) : ℝ) * Real.log 2)) *
          Real.exp (-(r * Real.log 9) * L) := by
        rw [hpow2]; gcongr
    _ = ((k : ℝ) * 2) * Real.exp (((n / k : ℕ) : ℝ) * Real.log 2) *
          Real.exp (-(r * Real.log 9) * L) := by ring
    _ ≤ Real.exp (2 * K * r) * Real.exp (((n / k : ℕ) : ℝ) * Real.log 2) *
          Real.exp (-(r * Real.log 9) * L) := by gcongr
    _ = Real.exp (2 * K * r + ((n / k : ℕ) : ℝ) * Real.log 2 - r * L * Real.log 9) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(Real.log 9 / (16 * K)) * 3 ^ r) := by
        apply Real.exp_le_exp.2
        rw [← hnR]
        have e : -(Real.log 9 / (16 * K)) * (n : ℝ) = -(n * Real.log 9 / (16 * K)) := by ring
        rw [e]
        linarith

namespace FactorScheme

/-- **Signed `lem:rivals`** (L787–806) with `b = 1/8`, `q = 200` and `c = log 9/(16 K)`. -/
theorem signedRivals (Sc : FactorScheme) {B : ℝ} {J K : ℕ} (hK : 4 ≤ K) :
    Sc.SignedRivals B J K (Real.log 9 / (16 * K)) := by
  filter_upwards [eventually_rivals_decay K hK, eventually_ge_atTop 1] with r hr hr1
  intro ω x
  have hk : 1 ≤ K * r := Nat.mul_pos (by omega) (by omega)
  have hρ : 2 * (ConservativePair.treeDelta B J r (K * r) / 16) <
      ConservativePair.treeDelta B J r (K * r) := by
    have := shortDelta_pos B J r (K * r); linarith
  have h := Sc.card_badTup_le ω r x hk hρ
  have hfin : (200 : ℝ≥0∞) * (((ConservativePair.reducedWords (3 ^ r)).card : ℝ≥0∞) ^ 199 *
        ((K * r : ℕ) * 2 ^ (3 ^ r / (K * r) + 1) *
          (((200 * (3 ^ r + 1) : ℕ) : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ (K * r)) ^
            (⌈(3 ^ r : ℝ) / 8⌉₊ / (K * r)) *
          (ConservativePair.reducedWords (3 ^ r)).card)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by simp)
    apply ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    apply ENNReal.mul_ne_top _ (ENNReal.natCast_ne_top _)
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (by simp)))
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (by simp)))
  have h2 := ENNReal.toReal_mono hfin h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h2
  set Rc := ((ConservativePair.reducedWords (3 ^ r)).card : ℝ)
  have hRc : 0 ≤ Rc := Nat.cast_nonneg _
  have hb0 : 0 ≤ ((K * r : ℕ) : ℝ) * 2 ^ (3 ^ r / (K * r) + 1) *
      (((200 * (3 ^ r + 1) : ℕ) : ℝ) * (3⁻¹ : ℝ) ^ (K * r)) ^ (⌈(3 ^ r : ℝ) / 8⌉₊ / (K * r)) := by
    positivity
  calc ((Sc.badTup B J K ω r x).card : ℝ)
      ≤ 200 * (Rc ^ 199 * (((K * r : ℕ) : ℝ) * 2 ^ (3 ^ r / (K * r) + 1) *
          (((200 * (3 ^ r + 1) : ℕ) : ℝ) * (3⁻¹ : ℝ) ^ (K * r)) ^
            (⌈(3 ^ r : ℝ) / 8⌉₊ / (K * r)) * Rc)) := h2
    _ ≤ 200 * (Rc ^ 199 * (Real.exp (-(Real.log 9 / (16 * K)) * 3 ^ r) * Rc)) := by gcongr
    _ = 200 * Real.exp (-(Real.log 9 / (16 * K)) * 3 ^ r) * Rc ^ 200 := by ring

end FactorScheme


namespace FactorScheme

/-- **`prop:box` from `lem:local`** (L1015–1070): with the signed `lem:rivals` proved
(`signedRivals`), (eq:jet) holds for almost every pair and all large `r` as soon as `LocalNet`
(`lem:local` at the net scale) holds. -/
theorem box_ae_of_local (Sc : FactorScheme) {B : ℝ} (hB : 1 ≤ B) {K J : ℕ} (hJ : 1 ≤ J)
    (hK : 4 ≤ K) (hBKJ : B ^ (2 * K) ≤ 3 ^ J) (hL : Sc.LocalNet B J K) :
    ∀ᵐ ω ∂paramLaw, ∀ᶠ r in atTop, Sc.BoxBound B J K ω r := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hc : 0 < Real.log 9 / (16 * K) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  exact Sc.box_ae_of_rivals_local hB hJ hBKJ hc (Sc.signedRivals hK) hL

end FactorScheme

end TorusEoA
