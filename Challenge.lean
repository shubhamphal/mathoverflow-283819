module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.ENat

@[expose] public section

namespace Mathoverflow283819

def shift {A : Type*} (x : ℤ → A) (n : ℤ) : A :=
  x (n - 1)

def IsCellularAutomaton {A : Type*} [TopologicalSpace A] (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  Continuous φ ∧ ∀ x : ℤ → A, φ (shift x) = shift (φ x)

def IsReversible {A : Type*} (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  Function.Bijective φ

def HasRadius {A : Type*} (R : ℕ) (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ F : (Fin (2 * R + 1) → A) → A,
    ∀ (x : ℤ → A) (n : ℤ),φ x n = F (fun i : Fin (2 * R + 1)=>x (n - (R : ℤ) + (i.1 : ℤ)))

def IsWeightFunction {A : Type*} [Zero A] (w : A → ℕ) : Prop :=
  w 0 = 0 ∧ ∀ a : A,a ≠ 0 → 0 < w a

def IsUnitWeightFunction {A : Type*} [Zero A] (w : A → ℕ) : Prop :=
  w 0 = 0 ∧ ∀ a : A,a ≠ 0 → w a = 1

noncomputable def totalWeight {A : Type*} (w : A → ℕ) (x : ℤ → A) : ℕ∞ :=
  ∑' n : ℤ,(w (x n) : ℕ∞)

def IsConservative {A : Type*} (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  ∀ x : ℤ → A,totalWeight w (φ x) = totalWeight w x

noncomputable def width {A : Type*} [Zero A] (x : ℤ → A) : ℕ :=
  sSup {d : ℕ | ∃ m n : ℤ,x m ≠ 0 ∧ x n ≠ 0 ∧ d = (m - n).toNat}

noncomputable def growth {A : Type*} [Zero A] (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A) (n : ℕ) : ℕ :=
  width ((φ^[n]) x)

def AsympEquiv (f g : ℕ → ℕ) : Prop :=
  ∃ r s : ℕ,0 < r ∧ 0 < s ∧ (∀ n : ℕ,f n ≤ r * g (r * n)) ∧ (∀ n : ℕ,g n ≤ s * f (s * n))

noncomputable def powerGrowth (r : ℝ) (n : ℕ) : ℕ :=
  ⌊1 + (n : ℝ) ^ r⌋₊

def IsRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧
    totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)

def IsReversibleRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧ IsReversible φ ∧
    totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)

def IsUnitWeightReversibleRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsUnitWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧ IsReversible φ ∧
    totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)

def IsRadiusOneReversibleRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ HasRadius 1 φ ∧ IsConservative w φ ∧
    IsReversible φ ∧ totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)

noncomputable def linLogGrowth (n : ℕ) : ℕ :=
  ⌊1 + ((n + 2 : ℕ) : ℝ) / Real.log ((n + 2 : ℕ) : ℝ)⌋₊

def IsRealizableGrowthWithWeight (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧
    totalWeight w x = (M : ℕ∞) ∧ AsympEquiv f (growth φ x)

def IsUnitWeightReversibleRealizableGrowthWithWeight (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsUnitWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧ IsReversible φ ∧
    totalWeight w x = (M : ℕ∞) ∧ AsympEquiv f (growth φ x)

def IsRealizableExponent (r : ℝ) : Prop :=
  IsRealizableGrowth (powerGrowth r)

def IsReversibleRealizableExponent (r : ℝ) : Prop :=
  IsReversibleRealizableGrowth (powerGrowth r)

def IsUnitWeightReversibleRealizableExponent (r : ℝ) : Prop :=
  IsUnitWeightReversibleRealizableGrowth (powerGrowth r)

def IsRadiusOneReversibleRealizableExponent (r : ℝ) : Prop :=
  IsRadiusOneReversibleRealizableGrowth (powerGrowth r)

inductive TapeMove : Type
  | left : TapeMove
  | stay : TapeMove
  | right : TapeMove

def TapeMove.moveHead : TapeMove → ℕ → ℕ
  | .left, h => h - 1
  | .stay, h => h
  | .right, h => h + 1

structure TuringMachine : Type where
  /-- Number of non-start, non-halt internal states. -/
  numStates : ℕ
  /-- Number of auxiliary work symbols beyond `{blank, bit0, bit1, endMarker}`. -/
  numSyms : ℕ
  /-- Deterministic local transition `(state, readSym) |-> (nextState, writeSym, headMove)`. -/
  trans :
    Fin (numStates + 2) → Fin (numSyms + 4) →
      Fin (numStates + 2) × Fin (numSyms + 4) × TapeMove

structure TMConfig (M : TuringMachine) : Type where
  /-- Current control state. -/
  state : Fin (M.numStates + 2)
  /-- Current tape-head position on `N`. -/
  head : ℕ
  /-- Current one-way infinite tape contents. -/
  tape : ℕ → Fin (M.numSyms + 4)

def tmStep (M : TuringMachine) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.1 = 1 then cfg
  else
    let res := M.trans cfg.state (cfg.tape cfg.head)
    { state := res.1
      head := res.2.2.moveHead cfg.head
      tape := Function.update cfg.tape cfg.head res.2.1 }

def tmInitTape (M : TuringMachine) (n : ℕ) : ℕ → Fin (M.numSyms + 4)
  | 0 => ⟨3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 M.numSyms)⟩
  | k + 1 =>
    if n < 2 ^ k then
      ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) (Nat.le_add_left 4 M.numSyms)⟩
    else if n.testBit k then
      ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ 2)) (Nat.le_add_left 4 M.numSyms)⟩
    else
      ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) (Nat.le_add_left 4 M.numSyms)⟩

def tmInitConfig (M : TuringMachine) (n : ℕ) : TMConfig M :=
  { state := ⟨0,Nat.zero_lt_succ (M.numStates + 1)⟩
    head := 0
    tape := tmInitTape M n }

def tmDecodePrefix {s : ℕ} (tape : ℕ → Fin (s + 4)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, pos =>
    if (tape pos).1 = 1 then 2 * tmDecodePrefix tape L (pos + 1)
    else if (tape pos).1 = 2 then 2 * tmDecodePrefix tape L (pos + 1) + 1
    else 0

def ComputesInSpace (M : TuringMachine) (n S out : ℕ) : Prop :=
  ∃ T : ℕ,
    (((tmStep M)^[T]) (tmInitConfig M n)).state.1 = 1 ∧
    (∀ t : ℕ,t ≤ T → (((tmStep M)^[t]) (tmInitConfig M n)).head ≤ S) ∧
    tmDecodePrefix (((tmStep M)^[T]) (tmInitConfig M n)).tape S 1 = out

def Computes (M : TuringMachine) (n out : ℕ) : Prop :=
  ∃ S : ℕ,ComputesInSpace M n S out

def IsExpSpaceReal (r : ℝ) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ),
    ∀ m : ℕ,∃ q : ℕ,ComputesInSpace M m (c * 2 ^ m) q ∧ |(q : ℝ) - r * (2 : ℝ) ^ m| ≤ 1

def IsComputableReal (r : ℝ) : Prop :=
  ∃ M : TuringMachine,
    ∀ m : ℕ,∃ q : ℕ,Computes M m q ∧ |(q : ℝ) - r * (2 : ℝ) ^ m| ≤ 1

section

open Finset Function

theorem isCellularAutomaton_iff_hasRadius {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (φ : (ℤ → A) → (ℤ → A)) :
    IsCellularAutomaton φ ↔ ∃ R : ℕ, HasRadius R φ := by
  sorry

theorem isReversible_iff_inverse_ca {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {φ : (ℤ → A) → (ℤ → A)} (hφ : IsCellularAutomaton φ) :
    IsReversible φ ↔ ∃ ψ : (ℤ → A) → (ℤ → A),
        IsCellularAutomaton ψ ∧ LeftInverse ψ φ ∧ RightInverse ψ φ := by
  sorry

theorem growth_linear_upper_bound {A : Type*} [Finite A] [Zero A] [TopologicalSpace A]
    [DiscreteTopology A] {w : A → ℕ} {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A}
    (hw : IsWeightFunction w) (hφ : IsCellularAutomaton φ) (hcons : IsConservative w φ)
    (hx : totalWeight w x ≠ ⊤) :
    ∃ R : ℕ, ∀ n : ℕ, growth φ x n ≤ width x + 2 * R * n := by
  sorry

theorem growth_eq_zero_of_weight_le_one {A : Type*} [Zero A] {w : A → ℕ}
    {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A} (hw : IsWeightFunction w)
    (hcons : IsConservative w φ) (hx : totalWeight w x ≤ 1) (n : ℕ) :
    growth φ x n = 0 := by
  sorry

theorem conservative_growth_dichotomy {A : Type*} [Finite A] [Zero A] [TopologicalSpace A]
    [DiscreteTopology A] {w : A → ℕ} {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A} {M : ℕ}
    (hw : IsWeightFunction w) (hφ : IsCellularAutomaton φ) (hcons : IsConservative w φ)
    (hM : totalWeight w x = (M : ℕ∞)) :
    (∃ n₀ p : ℕ, 0 < p ∧ ∀ n : ℕ, growth φ x (n₀ + n + p) = growth φ x (n₀ + n)) ∨
      (2 ≤ M ∧ ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n → c * (n : ℝ) ^ (1 / ((M - 1 : ℕ) : ℝ)) ≤
          (((range (n + 1)).sup (growth φ x) : ℕ) : ℝ)) := by
  sorry

theorem monotone_realizable_dichotomy {M : ℕ} {f : ℕ → ℕ} (hmono : Monotone f)
    (hpos : ∀ n : ℕ, 1 ≤ f n) (hreal : IsRealizableGrowthWithWeight M f) :
    AsympEquiv f (powerGrowth 0) ∨ (2 ≤ M ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
          c₁ * (n : ℝ) ^ (1 / ((M - 1 : ℕ) : ℝ)) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ c₂ * (n : ℝ)) := by
  sorry

theorem not_isRealizableGrowth_polylog {α : ℝ} (hα : 0 < α) :
    ¬ IsRealizableGrowth (fun n : ℕ => ⌊1 + (Real.log ((n : ℝ) + 2)) ^ α⌋₊) := by
  sorry

theorem weight_exponent_bounds {M : ℕ} {r : ℝ} (hr : 0 < r)
    (hreal : IsRealizableGrowthWithWeight M (powerGrowth r)) :
    2 ≤ M ∧ 1 / ((M - 1 : ℕ) : ℝ) ≤ r ∧ r ≤ 1 := by
  sorry

theorem weight_two_dichotomy {A : Type*} [Finite A] [Zero A] [TopologicalSpace A]
    [DiscreteTopology A] {w : A → ℕ} {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A}
    (hw : IsWeightFunction w) (hφ : IsCellularAutomaton φ) (hcons : IsConservative w φ)
    (hx : totalWeight w x = 2) :
    (∃ n₀ p : ℕ, 0 < p ∧ ∀ n : ℕ, growth φ x (n₀ + n + p) = growth φ x (n₀ + n)) ∨
      (∃ c₁ c₂ N₀ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧ (∀ n : ℕ, N₀ ≤ n → n ≤ c₁ * growth φ x n) ∧
        (∀ n : ℕ, growth φ x n ≤ c₂ * (n + 1)) ∧
        (1 ≤ width x → AsympEquiv (powerGrowth 1) (growth φ x))) := by
  sorry

theorem weight_two_realizableExponent_iff {r : ℝ} (hr : 0 ≤ r) :
    IsRealizableGrowthWithWeight 2 (powerGrowth r) ↔ r = 0 ∨ r = 1 := by
  sorry

theorem linear_div_log_reversibleRealizable :
    IsUnitWeightReversibleRealizableGrowthWithWeight 5 linLogGrowth ∧
      IsRadiusOneReversibleRealizableGrowth linLogGrowth := by
  sorry

theorem not_powerGrowth_asympEquiv_linear_div_log (r : ℝ) :
    ¬ AsympEquiv (powerGrowth r) linLogGrowth := by
  sorry

theorem sharp_weight_threshold (M : ℕ) (hM : 2 ≤ M) :
    IsUnitWeightReversibleRealizableGrowthWithWeight M
      (powerGrowth ((1 : ℝ) / ((M - 1 : ℕ) : ℝ))) ∧
    ∀ r : ℝ, 0 < r → IsRealizableGrowthWithWeight M (powerGrowth r) →
      (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ r ∧ r ≤ 1 := by
  sorry

theorem sharp_weight_threshold_radiusOne (M : ℕ) (hM : 2 ≤ M) :
    IsRadiusOneReversibleRealizableExponent ((1 : ℝ) / ((M - 1 : ℕ) : ℝ)) := by
  sorry

theorem realizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r := by
  sorry

theorem reversibleRealizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsReversibleRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r := by
  sorry

theorem unitWeightReversibleRealizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsUnitWeightReversibleRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r := by
  sorry

theorem radiusOneReversibleRealizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsRadiusOneReversibleRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r := by
  sorry

theorem realizableExponent_iff_reversible (r : ℝ) :
    (IsRealizableExponent r ↔ IsReversibleRealizableExponent r) ∧
    (IsRealizableExponent r ↔ IsUnitWeightReversibleRealizableExponent r) ∧
    (IsRealizableExponent r ↔ IsRadiusOneReversibleRealizableExponent r) := by
  sorry

theorem rational_subset_reversibleRealizable (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsUnitWeightReversibleRealizableExponent (q : ℝ) ∧
    IsRadiusOneReversibleRealizableExponent (q : ℝ) := by
  sorry

theorem algebraic_subset_reversibleRealizable {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (halg : IsAlgebraic ℚ r) :
    IsUnitWeightReversibleRealizableExponent r ∧ IsRadiusOneReversibleRealizableExponent r := by
  sorry

theorem inv_sqrt_two_reversibleRealizable :
    Irrational ((1 : ℝ) / Real.sqrt 2) ∧
    (1 : ℝ) / Real.sqrt 2 ∈ Set.Icc (0 : ℝ) 1 ∧
    IsUnitWeightReversibleRealizableExponent ((1 : ℝ) / Real.sqrt 2) ∧
    IsRadiusOneReversibleRealizableExponent ((1 : ℝ) / Real.sqrt 2) := by
  sorry

theorem exists_transcendental_reversibleRealizable :
    ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ Transcendental ℚ r ∧
      IsUnitWeightReversibleRealizableExponent r ∧ IsRadiusOneReversibleRealizableExponent r := by
  sorry

theorem exists_computable_not_realizableExponent :
    ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ IsComputableReal r ∧ ¬ IsRealizableExponent r := by
  sorry

theorem not_reversibleRealizableExponent_eq_rational :
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsReversibleRealizableExponent r} ≠
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = r} := by
  sorry

theorem mathoverflow_283819 :
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsRealizableExponent r} ≠
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = r} ∧
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsRealizableExponent r} =
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r} ∧
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsReversibleRealizableExponent r} =
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r} ∧
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsUnitWeightReversibleRealizableExponent r} =
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r} ∧
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsRadiusOneReversibleRealizableExponent r} =
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r} := by
  sorry

end

end Mathoverflow283819

end
