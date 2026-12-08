import TorusEoA.SignedWord
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The random pair at the level of factors (T5 ↔ T6 interface, draft)

This file states the interface between the probabilistic core (T5) and the construction (T6),
following `T5_DESIGN.md`, "Decision".

* **Factors.** For each generator `g : Bool`, size exponent `l ≥ 5` (size `s = 2^{-l}`) and centre
  index `c : Fin (2^l) × Fin (2^l)`, there is a factor with five uniform coordinates in `[−1,1]`:
  `b ∈ [−1,1]²` and `e ∈ [−1,1]³`, where `E(e) = [[e₀, e₁], [e₂, −e₀]]` (L465).
* **Parameter law.** `Q` is the product of the uniform laws over all factors.
* **Factor axioms** (eq:K, L469–478).
  - `factor i θ` is a conservative map.
  - It is the identity outside the radius-`4s` disks about the lifts of the centre.
  - It is affine, `u ↦ exp(d_s E) u + a_s b` in coordinates centred at the centre, on the
    radius-`2s` disks.
  - Its inverse is affine on the radius-`2s` disks, as `exp(−d_s E)(u − a_s b)`.
* **Generator independence.** Each generator depends only on the parameters of its own
  factors (`sel_frozen`, modulo `ℤ²`).
* **Decomposition axiom** (L503–511, used by `lem:delete`). For every finite set `S` of factors
  of one generator, the generator splits as
  `W_m ∘ K_{i_m} ∘ W_{m−1} ∘ ⋯ ∘ K_{i_1} ∘ W_0`, where the `W`'s do not depend on the parameters
  of the factors in `S`.
* **Motion bound** (L535–539). Inputs and outputs of a size-`s` factor along an `h`-step from `x`
  lie within `C a_s` of `χ_h(x)`. The field `motion` bounds the input; the field `factor_disp`
  (a size-`s` factor moves points by at most `C a_s`) then bounds the output by `2 C a_s`.
* **Uniform bounds** (`lem:bounds`): one bi-Lipschitz constant `L` and uniform `C²` bounds.

**Draft status (round 7).** `FactorScheme` below is a first version. Fields will be added as
T5 lemmas are proved from it (C² bounds and bounds on the pieces, the inverse affine formula, measurability of pieces).
-/

open MeasureTheory

namespace TorusEoA

/-- A factor index: generator (`true ↦ f`), size exponent `l` (size `2^{-l}`), centre index. -/
structure FactorIndex where
  gen : Bool
  l : ℕ
  c : Fin (2 ^ l) × Fin (2 ^ l)
  deriving DecidableEq

/-- The size `s = 2^{-l}`. -/
noncomputable def FactorIndex.size (i : FactorIndex) : ℝ := (2 : ℝ)⁻¹ ^ i.l

/-- A factor of size `s < 1/16` has size exponent `l ≥ 5`. -/
theorem FactorIndex.five_le_l_of_size_lt (i : FactorIndex) (h : i.size < 1 / 16) : 5 ≤ i.l := by
  by_contra hl
  have h4 : (2 : ℝ)⁻¹ ^ 4 ≤ i.size :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at h4
  linarith

/-- A factor of size `s ≤ 1/32` has size exponent `l ≥ 5` (the sizes used in the paper, L463). -/
theorem FactorIndex.five_le_l_of_size_le (i : FactorIndex) (h : i.size ≤ 1 / 32) : 5 ≤ i.l :=
  i.five_le_l_of_size_lt (by linarith)

/-- The centre of the disk, a point of `ℝ²` in `[0,1)²` lifting the lattice point `s·c`. -/
noncomputable def FactorIndex.centre (i : FactorIndex) : R2 :=
  fun k => i.size * ((if k = 0 then i.c.1 else i.c.2 : Fin (2 ^ i.l)) : ℕ)

/-- The traceless matrix `E(e) = [[e₀, e₁], [e₂, −e₀]]` (L465). -/
def tracelessMat (e : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![e 0, e 1; e 2, -e 0]

/-- The five coordinates of a factor: `b ∈ ℝ²` (first two) and `e ∈ ℝ³` (last three). -/
abbrev FactorParam := Fin 5 → ℝ

def FactorParam.b (θ : FactorParam) : R2 := fun k => θ (Fin.castLE (by norm_num) k)
def FactorParam.e (θ : FactorParam) : Fin 3 → ℝ := fun k => θ (Fin.natAdd 2 k)

/-- The uniform law on `[−1,1]⁵`. -/
noncomputable def factorLaw : Measure FactorParam :=
  (2 ^ 5 : ENNReal)⁻¹ • (volume.restrict (Set.Icc (fun _ => -1) (fun _ => 1)))

/-- The amplitudes `a_s = ε s^κ` and `d_s = a_s / s` (L466). -/
noncomputable def ampA (ε κ s : ℝ) : ℝ := ε * s ^ κ
noncomputable def ampD (ε κ s : ℝ) : ℝ := ampA ε κ s / s

/-- The affine action of a factor near its centre (eq:K), in plane coordinates. -/
noncomputable def factorAffine (ε κ : ℝ) (i : FactorIndex) (θ : FactorParam) (x : R2) : R2 :=
  i.centre + (NormedSpace.exp ((ampD ε κ i.size) • tracelessMat θ.e)).mulVec (x - i.centre) +
    (ampA ε κ i.size) • θ.b

/-- Composition of a list of conservative maps, first element applied first. -/
def composeList : List ConservativeMap → ConservativeMap
  | [] => ConservativeMap.id
  | h :: rest => (composeList rest).comp h

/-- The parameter space: one five-tuple per factor. -/
abbrev ParamSpace := FactorIndex → FactorParam

/-- Two parameter points agree off a set of factors. -/
def AgreeOff (S : Set FactorIndex) (ω ω' : ParamSpace) : Prop := ∀ i ∉ S, ω i = ω' i

/-- Torus distance from a lifted point to the lifts of a factor centre. -/
noncomputable def distCentre (i : FactorIndex) (x : R2) : ℝ :=
  dist (tproj x) (tproj i.centre)

/-- **The factor-level interface** (T5 ↔ T6). See the module docstring and `T5_DESIGN.md`. -/
structure FactorScheme where
  /-- Amplitude parameters: `a_s = ε s^κ`, `d_s = ε s^{κ−1}`. -/
  ε : ℝ
  κ : ℝ
  hε : 0 < ε
  hκ : 3 ≤ κ
  /-- The factors. -/
  factor : FactorIndex → FactorParam → ConservativeMap
  /-- Support (eq:K): the identity at points farther than `4s` from the centre (on the torus). -/
  factor_eq_self : ∀ i θ x, 4 * i.size ≤ distCentre i x →
    tproj ((factor i θ).toFun x) = tproj x
  /-- Affine on the core region (eq:K), for parameters in the cube and size exponents `l ≥ 5`
  (the paper only uses factors with `l ≥ 5`, L463).

  The restriction `5 ≤ l` is necessary: for `l ≤ 2` the closed sup-ball of radius `2s` about
  the centre contains two points `x`, `x + n` differing by a lattice vector `n = (1, 0)` (for
  `l = 0`, the centre `c` and `c + (1, 0)`). A conservative lift satisfies
  `toFun (x + n) = toFun x + A n` with `A n ∈ ℤ²` (`toFun_add_lat`), so both points have the same
  image on the torus, and the affine formula at both would force `exp(d_s E(θ)) n ∈ ℤ²` for every
  `θ` in the cube, which is false. Without the restriction `FactorScheme` has no instances. -/
  factor_affine : ∀ i θ, 5 ≤ i.l → (∀ k, θ k ∈ Set.Icc (-1 : ℝ) 1) → ∀ x : R2,
    ‖x - i.centre‖ ≤ 2 * i.size →
      tproj ((factor i θ).toFun x) = tproj (factorAffine ε κ i θ x)
  /-- The pair as a function of the parameters (`f = P f₀`, `g = Q g₀`). -/
  pair : ParamSpace → ConservativePair
  /-- Each generator depends only on the parameters of its own factors (`f = P f₀` with `P` a
  product of `f`-factors, and likewise for `g`). Used by `lem:delete` to freeze the letters of
  the other generator. -/
  sel_frozen : ∀ g ω ω', (∀ i : FactorIndex, i.gen = g → ω i = ω' i) →
    tproj ∘ ((pair ω).sel g).toFun = tproj ∘ ((pair ω').sel g).toFun
  /-- Decomposition around finitely many factors of one generator (used by `lem:delete`):
  the order of the chosen factors along the product, and the frozen pieces between them. -/
  order : Bool → Finset FactorIndex → List FactorIndex
  piece : Bool → Finset FactorIndex → ℕ → ParamSpace → ConservativeMap
  order_perm : ∀ g S, (∀ i ∈ S, i.gen = g) → (order g S).Nodup ∧ (order g S).toFinset = S
  piece_frozen : ∀ g (S : Finset FactorIndex) k ω ω', AgreeOff (↑S : Set FactorIndex) ω ω' →
    piece g S k ω = piece g S k ω'
  /-- The pieces of generator `g` depend only on the parameters of `g`'s factors (they are
  products of `g`-factors). With `piece_frozen`, this freezes the pieces of `g` off any set of
  chosen factors of both generators (multi-factor `lem:delete`, `SchemeDeletionMulti.lean`). -/
  piece_gen : ∀ g (S : Finset FactorIndex) k ω ω', (∀ i : FactorIndex, i.gen = g → ω i = ω' i) →
    piece g S k ω = piece g S k ω'
  decomp : ∀ g S, (∀ i ∈ S, i.gen = g) → ∀ ω,
    tproj ∘ ((pair ω).sel g).toFun =
      tproj ∘ (composeList ((List.range ((order g S).length + 1)).flatMap fun k =>
        if h : k < (order g S).length then
          [piece g S k ω, factor ((order g S).get ⟨k, h⟩) (ω ((order g S).get ⟨k, h⟩))]
        else [piece g S k ω])).toFun
  /-- Motion bound (L535–539): the input to a chosen factor lies within `C a_s` of the image. -/
  motionC : ℝ
  motion : ∀ g S, (∀ i ∈ S, i.gen = g) → ∀ ω x k (hk : k < (order g S).length),
    dist (tproj ((composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [piece g S k' ω, factor ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [piece g S k' ω])).toFun x))
      (((pair ω).sel g).torusMap (tproj x)) ≤ motionC * ampA ε κ ((order g S).get ⟨k, hk⟩).size
  /-- Displacement bound for a single factor (L535–539): a size-`s` factor moves every point by
  at most `C a_s` on the torus. With `motion`, this puts the output of a factor within `2 C a_s`
  of `χ_h(x)`; it is used for the input of `K_i⁻¹` in an inverse step (`DeleteMargin.lean`). -/
  factor_disp : ∀ i θ x, dist (tproj ((factor i θ).toFun x)) (tproj x) ≤ motionC * ampA ε κ i.size
  /-- Uniform bi-Lipschitz bound (`lem:bounds`) for both generators and their inverses. -/
  L : ℝ
  hL : 2 ≤ L
  bound : ∀ ω g q, ‖((pair ω).sel g).derT q‖ ≤ L ∧ ‖((pair ω).sel g).inv.derT q‖ ≤ L
  /-- Uniform `C²` bound (`lem:bounds`): the derivative of each generator is `L`-Lipschitz for
  the torus distance. Used by `lem:contractnet` (`ContractNet.lean`) to move the contraction
  event between nearby bundle points. -/
  deriv_lip : ∀ ω g x y, ‖((pair ω).sel g).derT x - ((pair ω).sel g).derT y‖ ≤ L * dist x y
  /-- `lem:bounds` for partial products (L493): the part of a generator's expansion around `S`
  before its `k`-th chosen factor (pieces and factors) is `L`-bi-Lipschitz. The lower bound
  gives the length `≥ L^{-(t+1)}` of the vector at the input of a designated factor
  (`lem:short`, L851). -/
  partial_bound : ∀ g S, (∀ i ∈ S, i.gen = g) → ∀ ω k (hk : k < (order g S).length) q u,
    ‖(composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [piece g S k' ω, factor ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [piece g S k' ω])).derT q‖ ≤ L ∧
    ‖u‖ ≤ L * ‖(composeList ((List.range (k + 1)).flatMap fun k' =>
        if h : k' < k then
          [piece g S k' ω, factor ((order g S).get ⟨k', lt_trans h hk⟩)
            (ω ((order g S).get ⟨k', lt_trans h hk⟩))]
        else [piece g S k' ω])).derT q u‖
  /-- Measurability in the parameters (L1072). -/
  measurable_toFun : ∀ g x, Measurable fun ω => ((pair ω).sel g).toFun x
  /-- Measurability in the parameters of the derivative and of the inverse (L1072). With
  `measurable_toFun`, every jet along a signed word is measurable in the parameters
  (`SchemeDeletionMulti.lean`, `measurable_signedCM_torusMap`, `measurable_signedCM_derT`). -/
  measurable_derT : ∀ g x, Measurable fun ω => ((pair ω).sel g).derT (tproj x)
  measurable_inv_toFun : ∀ g x, Measurable fun ω => ((pair ω).sel g).inv.toFun x
  measurable_inv_derT : ∀ g x, Measurable fun ω => ((pair ω).sel g).inv.derT (tproj x)

end TorusEoA
