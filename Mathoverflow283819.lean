module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.ENat
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# At what rates can creatures in a conservative cellular automata expand?

On MathOverflow (https://mathoverflow.net/questions/283819, October 19, 2017), Joseph Van Name
studies one-dimensional cellular automata `φ : (ℤ → A) → (ℤ → A)` on a finite discrete pointed
alphabet `(A, 0)` with positive integer weights `w a > 0` for `a ≠ 0` (`w 0 = 0`) preserving
total weight `Σ(x) = ∑' n : ℤ, (w (x n) : ℕ∞)`. For finite-weight `x`, he defines spatial width
`W(x) = max {m - n | x m ≠ 0, x n ≠ 0}`, expansion `G(φ, x)(n) = W(φ^n(x))`, coarse equivalence
`f ≃ g`, and `f_r(n) = ⌊1 + n^r⌋₊`, asking whether the realizable exponents `r ∈ [0, 1]` equal
`ℚ ∩ [0, 1]` in the conservative or reversible conservative regimes and which general growth
functions occur. We refute equality with `ℚ ∩ [0, 1]` in both regimes, prove that conservative,
reversible conservative, unit-weight reversible, and radius-`1` reversible exponents in `[0, 1]`
all equal the `EXPSPACE`-computable reals in `[0, 1]`, establish the sharp weight-`M` threshold
`1 / (M - 1)` and impossibility of polylogarithmic expansion, and realize `n / log(n + 2)`.
-/

@[expose] public section

namespace Mathoverflow283819

/-- The right shift `tau(x)_n = x_{n - 1}` on bi-infinite configurations `Z -> A`. -/
def shift {A : Type*} (x : ℤ → A) (n : ℤ) : A :=
  x (n - 1)
/-- A one-dimensional cellular automaton on `A^Z`: a continuous self-map commuting with `shift`. -/
def IsCellularAutomaton {A : Type*} [TopologicalSpace A] (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  Continuous φ ∧ ∀ x : ℤ → A, φ (shift x) = shift (φ x)
/-- A cellular automaton is reversible if it is bijective as a self-map of `A^Z`. -/
def IsReversible {A : Type*} (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  Function.Bijective φ
/-- A map `phi : A^Z -> A^Z` has radius `R` if `(phi x)_n` depends only on `x_{n-R..n+R}`. -/
def HasRadius {A : Type*} (R : ℕ) (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ F : (Fin (2 * R + 1) → A) → A,
    ∀ (x : ℤ → A) (n : ℤ),φ x n = F (fun i : Fin (2 * R + 1)=>x (n - (R : ℤ) + (i.1 : ℤ)))
/-- Admissible weight on `(A, 0)`: `w 0 = 0` and `w a > 0` for all `a != 0`. -/
def IsWeightFunction {A : Type*} [Zero A] (w : A → ℕ) : Prop :=
  w 0 = 0 ∧ ∀ a : A,a ≠ 0 → 0 < w a
/-- The strictly number-conserving (unit) weight condition: `w 0 = 0` and `w a = 1` for `a != 0`. -/
def IsUnitWeightFunction {A : Type*} [Zero A] (w : A → ℕ) : Prop :=
  w 0 = 0 ∧ ∀ a : A,a ≠ 0 → w a = 1
/-- The total weight `Sigma(x) = sum_{n in Z} w(x_n)` valued in `ENat`. -/
noncomputable def totalWeight {A : Type*} (w : A → ℕ) (x : ℤ → A) : ℕ∞ :=
  ∑' n : ℤ,(w (x n) : ℕ∞)
/-- A map `phi : A^Z -> A^Z` is conservative for `w` if it preserves `totalWeight w` everywhere. -/
def IsConservative {A : Type*} (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  ∀ x : ℤ → A,totalWeight w (φ x) = totalWeight w x
/-- Spatial width `W(x) = sup {m - n | x_m != 0, x_n != 0}` of a configuration. -/
noncomputable def width {A : Type*} [Zero A] (x : ℤ → A) : ℕ :=
  sSup {d : ℕ | ∃ m n : ℤ,x m ≠ 0 ∧ x n ≠ 0 ∧ d = (m - n).toNat}
/-- The width-expansion function `G(phi, x)(n) = W(phi^n(x))`. -/
noncomputable def growth {A : Type*} [Zero A] (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A) (n : ℕ) : ℕ :=
  width ((φ^[n]) x)
/-- Coarse growth equivalence `f ~ g`: `f(n) <= r * g(r * n)` and `g(n) <= s * f(s * n)`. -/
def AsympEquiv (f g : ℕ → ℕ) : Prop :=
  ∃ r s : ℕ,0 < r ∧ 0 < s ∧ (∀ n : ℕ,f n ≤ r * g (r * n)) ∧ (∀ n : ℕ,g n ≤ s * f (s * n))
/-- The power-law test function `f_r(n) = floor(1 + n^r)`. -/
noncomputable def powerGrowth (r : ℝ) (n : ℕ) : ℕ :=
  ⌊1 + (n : ℝ) ^ r⌋₊
/-- Realizability of `f ~ G(phi, x)` by a weight-conservative 1D CA on finite weight. -/
def IsRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧
    totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)
/-- Realizability by a reversible weight-conservative 1D cellular automaton. -/
def IsReversibleRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧ IsReversible φ ∧
    totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)
/-- Realizability by a reversible strictly number-conserving (`w_a = 1`) 1D cellular automaton. -/
def IsUnitWeightReversibleRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsUnitWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧ IsReversible φ ∧
    totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)
/-- Realizability by a reversible radius-1 weight-conservative 1D cellular automaton. -/
def IsRadiusOneReversibleRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ HasRadius 1 φ ∧ IsConservative w φ ∧
    IsReversible φ ∧ totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)
/-- The canonical sublinear non-power-law test function `floor(1 + (n + 2) / log(n + 2))`. -/
noncomputable def linLogGrowth (n : ℕ) : ℕ :=
  ⌊1 + ((n + 2 : ℕ) : ℝ) / Real.log ((n + 2 : ℕ) : ℝ)⌋₊
/-- Realizability by a weight-conservative 1D CA on a configuration of exact total weight `M`. -/
def IsRealizableGrowthWithWeight (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧
    totalWeight w x = (M : ℕ∞) ∧ AsympEquiv f (growth φ x)
/-- Realizability by a reversible unit-weight 1D CA on a configuration of exact total weight `M`. -/
def IsUnitWeightReversibleRealizableGrowthWithWeight (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsUnitWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧ IsReversible φ ∧
    totalWeight w x = (M : ℕ∞) ∧ AsympEquiv f (growth φ x)
/-- Realizable power-law exponent `r` for conservative 1D cellular automata. -/
def IsRealizableExponent (r : ℝ) : Prop :=
  IsRealizableGrowth (powerGrowth r)
/-- Realizable power-law exponent `r` for reversible conservative 1D cellular automata. -/
def IsReversibleRealizableExponent (r : ℝ) : Prop :=
  IsReversibleRealizableGrowth (powerGrowth r)
/-- Realizable power-law exponent `r` for reversible unit-weight 1D cellular automata. -/
def IsUnitWeightReversibleRealizableExponent (r : ℝ) : Prop :=
  IsUnitWeightReversibleRealizableGrowth (powerGrowth r)
/-- Realizable power-law exponent `r` for reversible radius-1 conservative 1D cellular automata. -/
def IsRadiusOneReversibleRealizableExponent (r : ℝ) : Prop :=
  IsRadiusOneReversibleRealizableGrowth (powerGrowth r)
/-- Head movement of a standard single-tape deterministic Turing machine. -/
inductive TapeMove : Type
  | left : TapeMove
  | stay : TapeMove
  | right : TapeMove
/-- Apply a `TapeMove` to a head position on a one-way infinite tape `N` (clamping at `0`). -/
def TapeMove.moveHead : TapeMove → ℕ → ℕ
  | .left, h => h - 1
  | .stay, h => h
  | .right, h => h + 1
/-- Single-tape deterministic TM (`0` = start, `1` = halt; `0..3` = blank, bits, endmarker). -/
structure TuringMachine : Type where
  /-- Number of non-start, non-halt internal states. -/
  numStates : ℕ
  /-- Number of auxiliary work symbols beyond `{blank, bit0, bit1, endMarker}`. -/
  numSyms : ℕ
  /-- Deterministic local transition `(state, readSym) |-> (nextState, writeSym, headMove)`. -/
  trans :
    Fin (numStates + 2) → Fin (numSyms + 4) →
      Fin (numStates + 2) × Fin (numSyms + 4) × TapeMove
/-- Instantaneous configuration of a single-tape deterministic Turing machine `M`. -/
structure TMConfig (M : TuringMachine) : Type where
  /-- Current control state. -/
  state : Fin (M.numStates + 2)
  /-- Current tape-head position on `N`. -/
  head : ℕ
  /-- Current one-way infinite tape contents. -/
  tape : ℕ → Fin (M.numSyms + 4)
/-- Single deterministic transition step of `M` (fixing halting configurations with `state = 1`). -/
def tmStep (M : TuringMachine) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.1 = 1 then cfg
  else
    let res := M.trans cfg.state (cfg.tape cfg.head)
    { state := res.1
      head := res.2.2.moveHead cfg.head
      tape := Function.update cfg.tape cfg.head res.2.1 }
/-- LSB-first binary input tape for `n` with endmarker `3` at `0` and blanks elsewhere. -/
def tmInitTape (M : TuringMachine) (n : ℕ) : ℕ → Fin (M.numSyms + 4)
  | 0 => ⟨3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 M.numSyms)⟩
  | k + 1 =>
    if n < 2 ^ k then
      ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) (Nat.le_add_left 4 M.numSyms)⟩
    else if n.testBit k then
      ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ 2)) (Nat.le_add_left 4 M.numSyms)⟩
    else
      ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) (Nat.le_add_left 4 M.numSyms)⟩
/-- Initial configuration of `M` on input `n : N`: state `0`, head `0`, tape `tmInitTape M n`. -/
def tmInitConfig (M : TuringMachine) (n : ℕ) : TMConfig M :=
  { state := ⟨0,Nat.zero_lt_succ (M.numStates + 1)⟩
    head := 0
    tape := tmInitTape M n }
/-- LSB-first binary decoding of up to `L` tape cells from `pos` over digits `{1, 2}`. -/
def tmDecodePrefix {s : ℕ} (tape : ℕ → Fin (s + 4)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, pos =>
    if (tape pos).1 = 1 then 2 * tmDecodePrefix tape L (pos + 1)
    else if (tape pos).1 = 2 then 2 * tmDecodePrefix tape L (pos + 1) + 1
    else 0
/-- `M` on input `n` halts within head bound `S` with decoded output `out` in `1..S`. -/
def ComputesInSpace (M : TuringMachine) (n S out : ℕ) : Prop :=
  ∃ T : ℕ,
    (((tmStep M)^[T]) (tmInitConfig M n)).state.1 = 1 ∧
    (∀ t : ℕ,t ≤ T → (((tmStep M)^[t]) (tmInitConfig M n)).head ≤ S) ∧
    tmDecodePrefix (((tmStep M)^[T]) (tmInitConfig M n)).tape S 1 = out
/-- A machine `M` on input `n` computes output `out` (with unbounded finite workspace). -/
def Computes (M : TuringMachine) (n out : ℕ) : Prop :=
  ∃ S : ℕ,ComputesInSpace M n S out
/-- `DSPACE(O(2^m))`-computable real: `|q - r * 2^m| <= 1` computed in space `c * 2^m`. -/
def IsExpSpaceReal (r : ℝ) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ),
    ∀ m : ℕ,∃ q : ℕ,ComputesInSpace M m (c * 2 ^ m) q ∧ |(q : ℝ) - r * (2 : ℝ) ^ m| ≤ 1
/-- Turing-computable real: `M` computes `q : N` with `|q - r * 2^m| <= 1` for every `m`. -/
def IsComputableReal (r : ℝ) : Prop :=
  ∃ M : TuringMachine,
    ∀ m : ℕ,∃ q : ℕ,Computes M m q ∧ |(q : ℝ) - r * (2 : ℝ) ^ m| ≤ 1
section
open Finset Function
private def kC {A : Type*} (k : ℤ) (x : ℤ → A) (n : ℤ) : A:=x (n - k)
private lemma zZ {A : Type*} (x : ℤ → A) : kC 0 x = x:=funext fun n => by
 simp only[kC,sub_zero]
private lemma zY {A : Type*} (x : ℤ → A) : kC 1 x = shift x:=rfl
private lemma QH {A : Type*} (j k : ℤ) (x : ℤ → A) :
   kC (j + k) x = kC j (kC k x) :=
 funext fun _=>congrArg x (by omega)
private lemma zX {A : Type*} {φ : (ℤ → A) → (ℤ → A)}
   (hcomm : ∀ x : ℤ → A, φ (shift x) = shift (φ x)) (k : ℤ) :
   ∀ x : ℤ → A, φ (kC k x) = kC k (φ x):=by
 induction k using Int.induction_on with
 | zero=>exact fun x=>by simp only[zZ]
 | succ m ih =>
   exact fun x=>by rw[QH,ih,zY,hcomm,← zY,← QH]
 | pred m ih =>
   intro x;funext n
   have h1:shift (φ (kC (-(m:ℤ) - 1) x)) (n + 1) = kC (-(m : ℤ)) (φ x) (n + 1):=by
     rw[← hcomm,← zY,← QH,show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by omega,ih]
   simp only[shift,kC] at h1 ⊢
   exact (congrArg (φ _ ) (by omega)).trans (h1.trans (congrArg (φ x) (by omega)))
private lemma z0i {A : Type*} {φ : (ℤ → A) → (ℤ → A)}
   (hcomm : ∀ x : ℤ → A, φ (shift x) = shift (φ x)) (t : ℕ) (k : ℤ) (x : ℤ → A) :
   (φ^[t]) (kC k x) = kC k ((φ^[t]) x):=by
 induction t with
 | zero=>rfl
 | succ t ih=>simp only[iterate_succ_apply',ih,zX hcomm]
private lemma ko {A : Type*} [TopologicalSpace A]
   [DiscreteTopology A] {R : ℕ} {φ : (ℤ → A) → (ℤ → A)} (hR : HasRadius R φ) :
   IsCellularAutomaton φ:=by
 rcases hR with ⟨F,hF⟩
 refine ⟨continuous_pi fun n=>?_,fun x=>funext fun n=>?_⟩
 · rw[show (fun x : ℤ → A=>φ x n) = F ∘ fun x i=>x (n - R + i.1) from funext (hF · n)]
   exact continuous_of_discreteTopology.comp (continuous_pi fun _=>continuous_apply _)
 · simp only[shift,hF];exact congrArg F (funext fun _=>congrArg x (by omega))
/-- Curtis-Hedlund-Lyndon theorem: `phi` is a 1D CA iff it admits a finite radius `R`. -/
theorem isCellularAutomaton_iff_hasRadius {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (φ : (ℤ → A) → (ℤ → A)) :
    IsCellularAutomaton φ ↔ ∃ R : ℕ, HasRadius R φ := by
 refine ⟨fun ⟨hcont,hcomm⟩=>?_,fun ⟨_,hR⟩=>ko hR⟩
 by_cases hne : IsEmpty A
 · exact ⟨0,fun f=>f 0,fun x _=>hne.elim (x 0)⟩
 have hloc : ∀ x : ℤ → A,∃ S : Finset ℤ,∀ y : ℤ → A,(∀ i ∈ S,y i = x i) → φ y 0 = φ x 0:=by
   intro x
   have hm:=((isOpen_discrete {φ x 0}).preimage ((continuous_apply 0).comp hcont)).mem_nhds rfl
   rcases (Filter.mem_pi'.mp (nhds_pi (a:=x) ▸ hm)) with ⟨S,t,ht,hsub⟩
   exact ⟨S,fun y hy=>hsub fun i hi=>(hy i hi).symm ▸ mem_of_mem_nhds (ht i)⟩
 choose Sx hSx using hloc
 let U (x : ℤ → A) : Set (ℤ → A):={y | ∀ i ∈ Sx x,y i = x i}
 have hUo : ∀ x,IsOpen (U x):=fun x=>by
   have : U x = ⋂ i ∈ Sx x,(· i) ⁻¹' {x i}:=by ext;simp only[Set.mem_ofPred_eq,Set.mem_iInter,
     Set.mem_preimage,Set.mem_singleton_iff,U]
   exact this ▸ isOpen_biInter_finset fun i _=>(isOpen_discrete _).preimage (continuous_apply i)
 rcases isCompact_univ.elim_finite_subcover U hUo
   (fun x _=>Set.mem_iUnion.mpr ⟨x,fun _ _=>rfl⟩) with ⟨T,hT⟩
 let R : ℕ := (T.biUnion Sx).sup Int.natAbs
 have hSR : ∀ i ∈ T.biUnion Sx,-(R : ℤ) ≤ i ∧ i ≤ R:=fun i hi =>
   abs_le.mp (Int.natCast_natAbs i ▸ Nat.cast_le.mpr (Finset.le_sup hi))
 have hdet : ∀ y z : ℤ → A,
     (∀ i : Fin (2 * R + 1),y (-(R : ℤ) + i.1) = z (-(R : ℤ) + i.1)) → φ y 0 = φ z 0:=by
   intro y z hyz
   rcases Set.mem_iUnion₂.mp (hT (Set.mem_univ y)) with ⟨x,hxT,hyx⟩
   refine (hSx x y hyx).trans (hSx x z fun i hi=>?_).symm
   have:=hSR i (Finset.mem_biUnion.mpr ⟨x,hxT,hi⟩)
   have he:=hyz ⟨(i + R).toNat,by omega⟩
   rw[show -(R : ℤ) + ((i + R).toNat : ℤ) = i by omega] at he
   exact he.symm.trans (hyx i hi)
 have : Nonempty A:=not_isEmpty_iff.mp hne;let a0:=Classical.arbitrary A
 refine ⟨R,fun w=>φ (fun m=>if h : -(R : ℤ) ≤ m ∧ m ≤ R then
     w ⟨(m + R).toNat,by omega⟩ else a0) 0,fun x n=>?_⟩
 have hsh : φ x n = φ (kC (-n) x) 0:=by rw[zX hcomm (-n) x];simp only[kC,sub_neg_eq_add,
   zero_add]
 refine hsh.trans (hdet _ _ fun i=>?_)
 rw[dif_pos ⟨by omega,by omega⟩]
 simpa only [kC,show (-(R : ℤ) + i.1 + R).toNat = i.1 by omega] using congrArg x (by omega)
/-- A 1D CA over a finite discrete alphabet is reversible iff it has a two-sided CA inverse. -/
theorem isReversible_iff_inverse_ca {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {φ : (ℤ → A) → (ℤ → A)} (hφ : IsCellularAutomaton φ) :
    IsReversible φ ↔ ∃ ψ : (ℤ → A) → (ℤ → A),
        IsCellularAutomaton ψ ∧ LeftInverse ψ φ ∧ RightInverse ψ φ := by
 refine ⟨fun hbij=>?_,fun ⟨ψ,_,hL,hR⟩=>bijective_iff_has_inverse.mpr ⟨ψ,hL,hR⟩⟩
 let e:=Equiv.ofBijective φ hbij
 refine ⟨e.symm,⟨(hφ.1.homeoOfEquivCompactToT2 (f:=e)).symm.continuous,fun y=>hbij.1 ?_⟩,
   e.left_inv,e.right_inv⟩
 have hr : ∀ z,φ (e.symm z) = z:=e.apply_symm_apply;rw[hr,hφ.2,hr]
private lemma ze {A : Type*} [Zero A] {w : A → ℕ}
   (hw : IsWeightFunction w) {x : ℤ → A} (s : Finset ℤ)
   (hs : ∀ n : ℤ, x n ≠ 0 → n ∈ s) :
   totalWeight w x = ((∑ n ∈ s, w (x n) : ℕ) : ℕ∞):=by
 rw[totalWeight,tsum_eq_sum fun n hn=>by simp only[not_imp_comm.mp (hs n) hn,hw.1,
   CharP.cast_eq_zero],Nat.cast_sum]
private lemma kl {A : Type*} [Zero A] {w : A → ℕ}
   (hw : IsWeightFunction w) {x : ℤ → A} {M : ℕ} (hM : totalWeight w x = (M : ℕ∞)) :
   ∃ s : Finset ℤ, (∀ n : ℤ, n ∈ s ↔ x n ≠ 0) ∧ s.card ≤ M ∧ ∑ n ∈ s, w (x n) = M:=by
 have hbd : ∀ t : Finset ℤ,(∀ n ∈ t,x n ≠ 0) → t.card ≤ M:=fun t ht=>by
   have h1:(t.card:ℕ∞) ≤ ∑ n ∈ t,(w (x n) : ℕ∞):=by
     simpa using sum_le_sum fun n hn=>(Nat.cast_le (α:=ℕ∞)).mpr (hw.2 _ (ht n hn))
   have hi:totalWeight w x = ⨆ u:Finset ℤ,∑ n ∈ u,(w (x n) : ℕ∞) :=
     HasSum.tsum_eq (tendsto_atTop_iSup fun _ _ h=>sum_le_sum_of_subset h)
   exact_mod_cast h1.trans (hM ▸ hi ▸ le_iSup (fun u : Finset ℤ=>∑ n ∈ u,(w (x n) : ℕ∞)) t)
 have hfin : {n : ℤ | x n ≠ 0}.Finite:=by_contra fun hinf=>by
   rcases Set.Infinite.exists_subset_card_eq hinf (M + 1) with ⟨t,ht,hc⟩
   have:=hbd t fun n hn=>ht hn;omega
 refine ⟨hfin.toFinset,fun _=>hfin.mem_toFinset,hbd _ fun _ h=>hfin.mem_toFinset.mp h,?_⟩
 exact_mod_cast (hM.symm.trans
   (ze hw _ fun _=>hfin.mem_toFinset.mpr)).symm
private lemma j2 {A : Type*} [Zero A] {w : A → ℕ}
   (hw : IsWeightFunction w) {x : ℤ → A} (hx : totalWeight w x = 0) :
   x = fun _ : ℤ => (0 : A):=by
 rcases kl hw (M:=0) hx with ⟨s,hs,hc,_⟩
 have he:=card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
 funext n;exact not_not.mp fun h=>by simpa [he] using (hs n).mpr h
private lemma w3 {A : Type*} [Zero A] {w : A → ℕ}
   (hw : IsWeightFunction w) {φ : (ℤ → A) → (ℤ → A)} (hcons : IsConservative w φ) :
   φ (fun _ : ℤ => (0 : A)) = fun _ : ℤ => (0 : A):=funext fun n =>
 Classical.byContradiction fun h=>absurd (hcons 0) (ne_of_gt (by
   have hi:totalWeight w (φ 0) = ⨆ u:Finset ℤ,∑ k ∈ u,(w (φ 0 k) : ℕ∞) :=
     HasSum.tsum_eq (tendsto_atTop_iSup fun _ _ h=>sum_le_sum_of_subset h)
   have h0:totalWeight w (0:ℤ → A) = 0:=by simp only[totalWeight,Pi.zero_apply,hw.1,
     CharP.cast_eq_zero,tsum_zero]
   exact h0 ▸ hi ▸ lt_of_lt_of_le (by exact_mod_cast hw.2 _ h : (0 : ℕ∞) < w (φ 0 n))
     (by simpa using le_iSup (fun u : Finset ℤ=>∑ k ∈ u,(w (φ 0 k) : ℕ∞)) {n})))
private lemma kI {A : Type*} {w : A → ℕ} {φ : (ℤ → A) → (ℤ → A)}
   (hcons : IsConservative w φ) (t : ℕ) (x : ℤ → A) :
   totalWeight w ((φ^[t]) x) = totalWeight w x:=by
 induction t with | zero=>rfl | succ t ih=>rw[iterate_succ_apply',hcons,ih]
private lemma j1 {A : Type*} [Zero A] {w : A → ℕ} (hw : IsWeightFunction w)
   {R : ℕ} {F : (Fin (2 * R + 1) → A) → A} {φ : (ℤ → A) → (ℤ → A)}
   (hF : ∀ (x : ℤ → A) (n : ℤ), φ x n = F (fun i => x (n - (R : ℤ) + (i.1 : ℤ))))
   (hcons : IsConservative w φ) : F (fun _ => 0) = 0:=by
 have h0:=j2 hw
   ((hcons fun _=>0).trans (by simp only[totalWeight,hw.1,CharP.cast_eq_zero,tsum_zero]))
 exact (hF (fun _=>0) 0).symm.trans (congrFun h0 0)
private lemma kT {A : Type*} [Zero A] {x : ℤ → A} {s : Finset ℤ}
   (hs : ∀ n : ℤ, n ∈ s ↔ x n ≠ 0) (hne : s.Nonempty) :
   width x = (s.max' hne - s.min' hne).toNat:=by
 let D:=(s.max' hne - s.min' hne).toNat
 have hmem : D ∈ {d | ∃ m n : ℤ,x m ≠ 0 ∧ x n ≠ 0 ∧ d = (m - n).toNat} :=
   ⟨_,_,(hs _).mp (s.max'_mem hne),(hs _).mp (s.min'_mem hne),rfl⟩
 have hub : ∀ d ∈ {d | ∃ m n : ℤ,x m ≠ 0 ∧ x n ≠ 0 ∧ d = (m - n).toNat},d ≤ D:=by
   rintro _ ⟨m,n,hm,hn,rfl⟩
   have:=s.le_max' m ((hs m).mpr hm);have:=s.min'_le n ((hs n).mpr hn);omega
 exact le_antisymm (csSup_le ⟨D,hmem⟩ hub) (le_csSup ⟨D,hub⟩ hmem)
private lemma zd {A : Type*} [Zero A] {x : ℤ → A}
   (hsub : ∀ m n : ℤ, x m ≠ 0 → x n ≠ 0 → m = n) : width x = 0:=by
 apply Nat.eq_zero_of_le_zero;unfold width
 by_cases h : ∃ m,x m ≠ 0
 · rcases h with ⟨m0,hm0⟩
   exact csSup_le ⟨0,m0,m0,hm0,hm0,by simp only[sub_self,Int.toNat_zero]⟩ fun _ ⟨m,n,hm,hn,e⟩=>by
     simp only[e,hsub m n hm hn,sub_self,Int.toNat_zero,Std.le_refl]
 · have he : {d | ∃ m n : ℤ,x m ≠ 0 ∧ x n ≠ 0 ∧ d = (m - n).toNat} = ∅ :=
     Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨m,_,hm,_⟩=>h ⟨m,hm⟩
   rw[he,csSup_empty];exact bot_le
private lemma zW {A : Type*} [Zero A] {x : ℤ → A} {p q : ℤ} (hpq : p < q)
   (hs : ∀ n : ℤ, n ∈ ({p, q} : Finset ℤ) ↔ x n ≠ 0) : width x = (q - p).toNat:=by
 rw[kT hs ⟨p,by simp only[mem_insert,mem_singleton,true_or]⟩]
 have hmax : ({p,q} : Finset ℤ).max' ⟨p,by simp only[mem_insert,mem_singleton,
   true_or]⟩ = q:=le_antisymm
   (max'_le _ _ _ fun u hu=>by simp at hu;omega) (le_max' _ q (by simp))
 have hmin : ({p,q} : Finset ℤ).min' ⟨p,by simp only[mem_insert,mem_singleton,
   true_or]⟩ = p:=le_antisymm
   (min'_le _ p (by simp)) (le_min' _ _ _ fun u hu=>by simp at hu;omega)
 rw[hmax,hmin]
private lemma wx {A : Type*} [Zero A] (k : ℤ) (x : ℤ → A) :
   width (kC k x) = width x:=by
 unfold width;congr 1;ext d
 exact ⟨fun ⟨m,n,hm,hn,e⟩=>⟨m - k,n - k,hm,hn,by omega⟩,
   fun ⟨m,n,hm,hn,e⟩=>⟨m + k,n + k,by simpa [kC],by simpa [kC],by omega⟩⟩
private lemma ZZ {A : Type*} [Zero A] {w : A → ℕ} (hw : IsWeightFunction w)
   {R : ℕ} {φ : (ℤ → A) → (ℤ → A)} (hR : HasRadius R φ) (hcons : IsConservative w φ)
   {x : ℤ → A} {M : ℕ} (hM : totalWeight w x = (M : ℕ∞)) :
   width (φ x) ≤ width x + 2 * R:=by
 rcases hR with ⟨F,hF⟩
 have hF0:=j1 hw hF hcons
 rcases kl hw hM with ⟨sx,hsx,_,_⟩
 rcases kl hw ((hcons x).trans hM) with ⟨sy,hsy,_,_⟩
 by_cases hy : sy.Nonempty
 · have hrng : ∀ m ∈ sy,∃ u ∈ sx,|m - u| ≤ (R : ℤ):=fun m hm=>by
     have hex:∃ i:Fin (2 * R + 1),x (m - R + i.1) ≠ 0:=by_contra fun h =>
       (hsy m).mp hm ((hF x m).trans ((congrArg F (funext fun i =>
         not_not.mp fun hi=>h ⟨i,hi⟩)).trans hF0))
     exact let ⟨i,hi⟩:=hex;⟨_,(hsx _).mpr hi,abs_le.mpr ⟨by omega,by omega⟩⟩
   rcases hrng _ (sy.max'_mem hy) with ⟨u1,hu1,hd1⟩
   rcases hrng _ (sy.min'_mem hy) with ⟨u2,hu2,hd2⟩
   rw[kT hsy hy,kT hsx ⟨u1,hu1⟩]
   have:=sx.le_max' u1 hu1;have:=sx.min'_le u2 hu2;rw[abs_le] at hd1 hd2;omega
 · rw[zd fun m _ hm _=>(hy ⟨m,(hsy m).mpr hm⟩).elim];omega
private lemma ZY {A : Type*} [Zero A] {w : A → ℕ} (hw : IsWeightFunction w)
   {R M : ℕ} {φ : (ℤ → A) → (ℤ → A)} (hR : HasRadius R φ) (hcons : IsConservative w φ)
   {x : ℤ → A} (hM : totalWeight w x = (M : ℕ∞)) (n : ℕ) :
   growth φ x n ≤ width x + 2 * R * n:=by
 induction n with
 | zero=>simp only[growth,iterate_zero,id_eq,mul_zero,add_zero,Std.le_refl]
 | succ n ih =>
   have:=ZZ hw hR hcons ((kI hcons n x).trans hM)
   simp only[growth,iterate_succ_apply'] at ih ⊢;linarith
/-- Light-cone bound: `G(phi, x)(n) <= W(x) + 2 R n` for finite-weight conservative 1D CAs. -/
theorem growth_linear_upper_bound {A : Type*} [Finite A] [Zero A] [TopologicalSpace A]
    [DiscreteTopology A] {w : A → ℕ} {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A}
    (hw : IsWeightFunction w) (hφ : IsCellularAutomaton φ) (hcons : IsConservative w φ)
    (hx : totalWeight w x ≠ ⊤) :
    ∃ R : ℕ, ∀ n : ℕ, growth φ x n ≤ width x + 2 * R * n := by
 rcases (isCellularAutomaton_iff_hasRadius φ).mp hφ with ⟨R,hR⟩
 rcases ENat.ne_top_iff_exists.mp hx with ⟨M,hM⟩
 exact ⟨R,ZY hw hR hcons hM.symm⟩
private lemma Qo (n : ℕ) : powerGrowth 0 n = 2:=by simp [powerGrowth, show (1 : ℝ) + 1 = ((2 : ℕ)
  : ℝ) from one_add_one_eq_two]
private lemma QG (n : ℕ) : powerGrowth 1 n = n + 1:=by
 rw[powerGrowth,Real.rpow_one,show (1 : ℝ) + n = ((n + 1 : ℕ) : ℝ) from (by
   push_cast;exact add_comm (1 : ℝ) n),
   Nat.floor_natCast]
private lemma ZX (r : ℝ) (n : ℕ) : 1 ≤ powerGrowth r n:=Nat.floor_pos.mpr (le_add_of_nonneg_right
  (Real.rpow_nonneg n.cast_nonneg r))
private lemma zV (r : ℝ) (n : ℕ) : (n : ℝ) ^ r ≤ (powerGrowth r n : ℝ):=by
 linarith [show 1 + (n : ℝ) ^ r < (powerGrowth r n : ℝ) + 1 from Nat.lt_floor_add_one _]
private lemma QF {a b C : ℝ} (hab : a < b)
   (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b ≤ C * (n : ℝ) ^ a) : False:=by
 let B : ℝ:=max C 0 + 1;let n : ℕ:=max 1 ⌈B ^ (1 / (b - a))⌉₊
 have hn1 : 1 ≤ n:=le_max_left _ _;have hn : (0 : ℝ) < n:=Nat.cast_pos.mpr hn1
 have hd : B ≤ (n : ℝ) ^ (b - a):=by
   have hle:B ^ (1 / (b - a)) ≤ n:=(Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
   have hp:=Real.rpow_le_rpow (by positivity) hle (sub_pos.mpr hab).le
   rwa [← Real.rpow_mul (by positivity : 0 ≤ B),one_div_mul_cancel (sub_pos.mpr hab).ne',
     Real.rpow_one] at hp
 have hpa : 0 < (n : ℝ) ^ a:=Real.rpow_pos_of_pos hn a
 have h1 : B * (n : ℝ) ^ a ≤ (n : ℝ) ^ b:=by
   simpa [← Real.rpow_add hn] using mul_le_mul_of_nonneg_right hd hpa.le
 have:=mul_le_mul_of_nonneg_right (le_max_left C 0) hpa.le
 dsimp[B] at *;rw[add_mul,one_mul] at *;linarith [h n hn1]
private lemma ZW {A : Type*} [Fintype A] [Zero A] {w : A → ℕ}
   (hw : IsWeightFunction w) {M W N : ℕ} (hM : 1 ≤ M) (xs : Fin N → (ℤ → A))
   (hwt : ∀ i : Fin N, totalWeight w (xs i) = (M : ℕ∞))
   (hwd : ∀ i : Fin N, width (xs i) ≤ W)
   (hdist : ∀ i j : Fin N, (∃ k : ℤ, xs j = kC k (xs i)) → i = j) :
   N ≤ Fintype.card A ^ M * (W + 1) ^ (M - 1):=by
 classical
 have hsupp : ∀ i,∃ s : Finset ℤ,(∀ n,n ∈ s ↔ xs i n ≠ 0) ∧ s.Nonempty ∧ s.card ≤ M:=by
   intro i;rcases kl hw (hwt i) with ⟨s,hs,hc,hsum⟩
   exact ⟨s,hs,nonempty_iff_ne_empty.mpr fun e=>by simp only[e,sum_empty] at hsum;omega,hc⟩
 choose supp hmem hne hcard using hsupp
 let mp (i : Fin N):=(supp i).min' (hne i);let nc (i : Fin N):=kC (-mp i) (xs i)
 have hns : ∀ i m,nc i m ≠ 0 → 0 ≤ m ∧ m ≤ (W : ℤ):=fun i m hm=>by
   have hms:=(hmem i (m + mp i)).mpr (by simpa [nc,kC] using hm)
   have:=(supp i).min'_le _ hms;have:=(supp i).le_max' _ hms
   have:=kT (hmem i) (hne i);have:=hwd i;dsimp only[mp] at *;omega
 have henc : ∀ i,∃ c : (Fin M → A) × (Fin (M - 1) → Fin (W + 1)),c.1 ⟨0,hM⟩ = nc i 0 ∧
     (∀ m : ℤ,0 < m → nc i m ≠ 0 → ∃ j : Fin (M - 1),(c.2 j).1 = m.toNat ∧
       c.1 ⟨j.1 + 1,by omega⟩ = nc i m) ∧
     (∀ j : Fin (M - 1),c.1 ⟨j.1 + 1,by omega⟩ = nc i (c.2 j).1):=fun i=>by
   let ps:=((supp i).image (· - mp i)).erase 0;let ls:=ps.toList
   have hpc:ls.length ≤ M - 1:=by
     have h0:(0:ℤ) ∈ (supp i).image (· - mp i) :=
       mem_image.mpr ⟨mp i,(supp i).min'_mem _,sub_self _⟩
     have:((supp i).image (· - mp i)).card ≤ (supp i).card:=Finset.card_image_le
     have:(supp i).card ≤ M:=hcard i
     rw[Finset.length_toList,Finset.card_erase_of_mem h0];omega
   let pf (j : Fin (M - 1)) : Fin (W + 1):=if hj : j.1 < ls.length then ⟨ls[j.1].toNat,by
     rcases Finset.mem_erase.mp (Finset.mem_toList.mp (List.getElem_mem hj)) with ⟨_,hmi⟩
     rcases mem_image.mp hmi with ⟨u,hu,he⟩
     have:=hns i (u - mp i) (by simpa [nc,kC] using (hmem i u).mp hu);omega⟩
     else ⟨0,by omega⟩
   let sf (k : Fin M) : A:=if hk : k.1 = 0 then nc i 0 else nc i (pf ⟨k.1 - 1,by omega⟩).1
   refine ⟨(sf,pf),show sf ⟨0,hM⟩ = nc i 0 from dif_pos rfl,
     fun m hmp hmne=>?_,fun _=>by simp only[Nat.add_eq_zero_iff,one_ne_zero,and_false,
       ↓reduceDIte,add_tsub_cancel_right,Fin.eta,sf]⟩
   rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr (Finset.mem_erase.mpr
     ⟨hmp.ne',mem_image.mpr ⟨m + mp i,
       (hmem i _).mpr (by simpa [nc,kC] using hmne),by omega⟩⟩) : m ∈ ls) with ⟨k,hk,hkm⟩
   have hk':k < ps.card:=by simpa using hk
   exact ⟨⟨k,hk.trans_le hpc⟩,by simp only[length_toList,Fin.zero_eta,hk',↓reduceDIte,hkm,pf,ls],
     by simp[sf,pf,ls,hk',hkm,Int.toNat_of_nonneg hmp.le]⟩
 choose enc he0 hecov heval using henc
 have hst : ∀ {a b m},enc a = enc b → nc a m ≠ 0 → nc a m = nc b m:=fun {a b m} he h1 =>
   (eq_or_lt_of_le (hns a m h1).1).elim (fun e=>e ▸ (he0 a).symm.trans (he ▸ he0 b)) fun hp =>
     let ⟨j,hm,hv⟩:=hecov a m hp h1
     by rw[he] at hm;rw[← hv,he,heval b j,hm,Int.toNat_of_nonneg hp.le]
 have hinj : Injective enc:=fun a b he=>hdist a b ⟨mp b - mp a,by
   have hq:nc a = nc b:=funext fun m=>if h1:nc a m ≠ 0 then hst he h1
     else if h2 : nc b m ≠ 0 then (hst he.symm h2).symm
     else (not_not.mp h1).trans (not_not.mp h2).symm
   simpa [nc,← QH,zZ,sub_eq_add_neg] using congrArg (kC (mp b)) hq.symm⟩
 simpa using Fintype.card_le_of_injective enc hinj
private lemma ZV {A : Type*} [Zero A]
   {φ : (ℤ → A) → (ℤ → A)} (hcomm : ∀ x : ℤ → A, φ (shift x) = shift (φ x))
   {x : ℤ → A} {i j : ℕ} (hij : i < j) {k : ℤ} (hcol : (φ^[j]) x = kC k ((φ^[i]) x)) :
   ∀ n : ℕ, growth φ x (i + n + (j - i)) = growth φ x (i + n):=fun n => by
 rw[growth,show i + n + (j - i) = n + j by omega,iterate_add_apply,hcol,
   z0i hcomm,wx,← iterate_add_apply,Nat.add_comm n i,← growth]
private lemma ZU {g : ℕ → ℕ} {n₀ p : ℕ} (hp : 0 < p)
   (hper : ∀ n : ℕ, g (n₀ + n + p) = g (n₀ + n)) : ∃ U : ℕ, ∀ n : ℕ, g n ≤ U:=by
 refine ⟨(range (n₀ + p)).sup g,fun n=>?_⟩
 by_cases hn : n < n₀
 · exact Finset.le_sup (f:=g) (mem_range.mpr (by omega))
 · have hred : ∀ r q,g (n₀ + (r + p * q)) = g (n₀ + r):=fun r q=>by
     induction q with
     | zero=>simp only[mul_zero,add_zero]
     | succ q ih=>rw[show n₀ + (r + p * (q + 1)) = n₀ + (r + p * q) + p from
       by rw[Nat.mul_succ];omega,hper,ih]
   rw[show n = n₀ + ((n - n₀) % p + p * ((n - n₀) / p)) by
     have:=Nat.mod_add_div (n - n₀) p;omega,hred]
   exact Finset.le_sup (f:=g) (mem_range.mpr (Nat.add_lt_add_left (Nat.mod_lt _ hp) n₀))
private lemma ZT {A : Type*} [Zero A] {φ : (ℤ → A) → (ℤ → A)}
   (hcomm : ∀ x, φ (shift x) = shift (φ x)) {x : ℤ → A}
   (hno : ¬ ∃ n₀ p, 0 < p ∧ ∀ n, growth φ x (n₀ + n + p) = growth φ x (n₀ + n))
   {N : ℕ} (i j : Fin N) (h : ∃ k : ℤ, (φ^[j.1]) x = kC k ((φ^[i.1]) x)) : i = j:=by
 rcases h with ⟨k,hk⟩
 rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
 · exact (hno ⟨i.1,j.1 - i.1,by omega,ZV hcomm hlt hk⟩).elim
 · exact Fin.ext heq
 · have hk' : (φ^[i.1]) x = kC (-k) ((φ^[j.1]) x):=by
     rw[hk,← QH,neg_add_cancel,zZ]
   exact (hno ⟨j.1,i.1 - j.1,by omega,ZV hcomm hgt hk'⟩).elim
private lemma ZS {A : Type*} [Finite A] [Zero A]
   {w : A → ℕ} (hw : IsWeightFunction w) {φ : (ℤ → A) → (ℤ → A)}
   (hcomm : ∀ x : ℤ → A, φ (shift x) = shift (φ x)) (hcons : IsConservative w φ)
   {x : ℤ → A} {M W : ℕ} (hM : totalWeight w x = (M : ℕ∞))
   (hbd : ∀ n : ℕ, growth φ x n ≤ W) :
   ∃ n₀ p : ℕ, 0 < p ∧ ∀ n : ℕ, growth φ x (n₀ + n + p) = growth φ x (n₀ + n):=by
 cases nonempty_fintype A
 rcases Nat.eq_zero_or_pos M with rfl | hM1
 · refine ⟨0,1,Nat.one_pos,fun n=>?_⟩
   simp only[growth,zero_add,j2 hw ((kI hcons _ x).trans hM)]
 · by_contra hno
   exact Nat.not_succ_le_self _ (ZW hw hM1
     (fun i : Fin (Fintype.card A ^ M * (W + 1) ^ (M - 1) + 1)=>(φ^[i.1]) x)
     (fun i=>(kI hcons i.1 x).trans hM) (fun i=>hbd i.1)
     (ZT hcomm hno))
/-- Growth of any configuration of total weight at most `1` is identically zero. -/
theorem growth_eq_zero_of_weight_le_one {A : Type*} [Zero A] {w : A → ℕ}
    {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A} (hw : IsWeightFunction w)
    (hcons : IsConservative w φ) (hx : totalWeight w x ≤ 1) (n : ℕ) :
    growth φ x n = 0 := by
 have hwt:=(kI hcons n x).trans_le hx
 rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp only[ne_eq,ENat.one_ne_top,
   not_false_eq_true]) hwt) with ⟨M,hM⟩
 have hM1 : M ≤ 1:=by exact_mod_cast hM ▸ hwt
 rcases kl hw hM.symm with ⟨s,hs,hc,_⟩
 exact zd fun a b ha hb =>
   card_le_one.mp (hc.trans hM1) a ((hs a).mpr ha) b ((hs b).mpr hb)
/-- Weight-`M` dichotomy: `G(phi, x)` is eventually periodic or has sup `>= c * n^{1/(M-1)}`. -/
theorem conservative_growth_dichotomy {A : Type*} [Finite A] [Zero A] [TopologicalSpace A]
    [DiscreteTopology A] {w : A → ℕ} {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A} {M : ℕ}
    (hw : IsWeightFunction w) (hφ : IsCellularAutomaton φ) (hcons : IsConservative w φ)
    (hM : totalWeight w x = (M : ℕ∞)) :
    (∃ n₀ p : ℕ, 0 < p ∧ ∀ n : ℕ, growth φ x (n₀ + n + p) = growth φ x (n₀ + n)) ∨
      (2 ≤ M ∧ ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n → c * (n : ℝ) ^ (1 / ((M - 1 : ℕ) : ℝ)) ≤
          (((range (n + 1)).sup (growth φ x) : ℕ) : ℝ)) := by
 cases nonempty_fintype A
 by_cases hper : ∃ n₀ p,0 < p ∧ ∀ n,growth φ x (n₀ + n + p) = growth φ x (n₀ + n)
 · exact .inl hper
 right
 have hM2 : 2 ≤ M:=by_contra fun h=>hper (ZS hw hφ.2 hcons
   hM fun n=>(growth_eq_zero_of_weight_le_one hw hcons
     (hM ▸ by exact_mod_cast (show M ≤ 1 by omega)) n).le)
 have : Nonempty A:=⟨0⟩;let K : ℕ := Fintype.card A ^ M
 have hK : 0 < K:=Nat.pow_pos Fintype.card_pos
 have hmb : ∀ n,n ≤ K * ((range (n + 1)).sup (growth φ x) + 1) ^ (M - 1):=fun n =>
   (Nat.le_succ n).trans (ZW hw (by omega)
     (fun i : Fin (n + 1)=>(φ^[i.1]) x) (fun i=>(kI hcons i.1 x).trans hM)
     (fun i=>Finset.le_sup (f:=growth φ x) (mem_range.mpr i.2))
     (ZT hφ.2 hper))
 have hK1 : (0 : ℝ) < K:=Nat.cast_pos.mpr hK;set e : ℝ := 1 / ((M - 1 : ℕ) : ℝ)
 have hd : (0 : ℝ) < ((M - 1 : ℕ) : ℝ):=Nat.cast_pos.mpr (by omega)
 refine ⟨hM2,(K : ℝ) ^ (-e) / 2,K + 1,by positivity,fun n hn=>?_⟩
 set W:=(range (n + 1)).sup (growth φ x)
 have hW1 : (1 : ℝ) ≤ W:=by
   refine Nat.one_le_cast.mpr (by_contra fun h=>?_)
   have h0 : n ≤ K * (W + 1) ^ (M - 1):=hmb n
   rw[show W = 0 by omega] at h0;simp only[zero_add,one_pow,mul_one] at h0;omega
 have hpow:=Real.rpow_le_rpow (Nat.cast_nonneg n)
   (by exact_mod_cast hmb n : (n : ℝ) ≤ K * ((W + 1 : ℕ) : ℝ) ^ (M - 1)) (by positivity : 0 ≤ e)
 rw[Real.mul_rpow hK1.le (pow_nonneg (Nat.cast_nonneg _) _),← Real.rpow_natCast ((W + 1 : ℕ) : ℝ),
   ← Real.rpow_mul (by positivity),mul_one_div_cancel hd.ne',Real.rpow_one] at hpow
 have hmul : (K : ℝ) ^ (-e) * (n : ℝ) ^ e ≤ ((W + 1 : ℕ) : ℝ):=by
   simpa [← mul_assoc,← Real.rpow_add hK1] using
     mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hK1.le (-e))
 push_cast at hmul;linarith
/-- Monotone positive weight-`M` growth is either `~ f_0` or in `[c_1 * n^{1/(M-1)}, c_2 * n]`. -/
theorem monotone_realizable_dichotomy {M : ℕ} {f : ℕ → ℕ} (hmono : Monotone f)
    (hpos : ∀ n : ℕ, 1 ≤ f n) (hreal : IsRealizableGrowthWithWeight M f) :
    AsympEquiv f (powerGrowth 0) ∨ (2 ≤ M ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
          c₁ * (n : ℝ) ^ (1 / ((M - 1 : ℕ) : ℝ)) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ c₂ * (n : ℝ)) := by
 rcases hreal with ⟨A,_,_,_,_,w,φ,x,hw,hφ,hcons,hM,heq⟩
 rcases conservative_growth_dichotomy hw hφ hcons hM with ⟨_,_,hp,hper⟩ | ⟨hM2,c,N₀,hc,hlo⟩
 · rcases ZU hp hper with ⟨U,hU⟩;rcases heq with ⟨r,_,_,_,hfg,_⟩
   exact .inl ⟨r * U + 1,2,by omega,by omega,
     fun n=>by rw[Qo];have := (hfg n).trans (Nat.mul_le_mul_left r (hU (r * n)));omega,
     fun n=>by rw[Qo];linarith [hpos (2 * n)]⟩
 · rcases growth_linear_upper_bound hw hφ hcons (hM ▸ ENat.natCast_ne_top M) with ⟨R,hR⟩
   rcases heq with ⟨r,s,hr,hs,hfg,hgf⟩
   set e : ℝ := 1 / ((M - 1 : ℕ) : ℝ)
   have he : 0 < e:=one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
   let N₁ := max N₀ 1;let B:=s * (N₁ + 1);let c₀ : ℝ := c / (s * (2 * (s : ℝ)) ^ e)
   have hs0 : (0 : ℝ) < s:=Nat.cast_pos.mpr hs
   have hB : (0 : ℝ) < B:=Nat.cast_pos.mpr (Nat.mul_pos hs (Nat.succ_pos N₁))
   refine .inr ⟨hM2,min c₀ ((B : ℝ) ^ (-e)),(r * (width x + 2 * R * r) + 1 : ℕ),
     lt_min (by positivity) (by positivity),by positivity,fun n hn=>⟨?_,?_⟩⟩
   · by_cases hbig : N₁ ≤ n / s
     · set m:=n / s
       have h1 : c * (m : ℝ) ^ e ≤ s * f n:=(hlo m ((le_max_left ..).trans hbig)).trans <| by
         exact_mod_cast Finset.sup_le fun k hk=>(hgf k).trans (Nat.mul_le_mul_left s (hmono
           ((Nat.mul_le_mul_left s (Nat.lt_succ_iff.mp (mem_range.mp hk))).trans
             (Nat.mul_div_le n s))))
       have hnat : n ≤ 2 * s * m:=by
         have : s * m + n % s = n:=Nat.div_add_mod n s;have:=Nat.mod_lt n hs
         have:=Nat.le_mul_of_pos_right s ((le_max_right N₀ 1).trans hbig)
         rw[Nat.two_mul,Nat.add_mul];omega
       have hpw : (n : ℝ) ^ e ≤ (2 * (s : ℝ)) ^ e * (m : ℝ) ^ e:=by
         rw[← Real.mul_rpow (by positivity) (Nat.cast_nonneg m)]
         exact Real.rpow_le_rpow (Nat.cast_nonneg n)
           (by simpa [mul_assoc] using Nat.cast_le (α := ℝ).mpr hnat) he.le
       refine ((mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
         (mul_le_mul_of_nonneg_left hpw (by positivity))).trans ?_
       rw[show c₀ * ((2 * (s : ℝ)) ^ e * (m : ℝ) ^ e) = c * (m : ℝ) ^ e / s by
         dsimp[c₀];field_simp,div_le_iff₀ hs0];linarith
     · have hns : (n : ℝ) ≤ B:=Nat.cast_le.mpr <| by_contra fun h =>
         hbig ((Nat.le_div_iff_mul_le hs).mpr (by
           dsimp[B] at h;rw[Nat.mul_succ] at h;rw[Nat.mul_comm];omega))
       refine ((mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
         (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hns he.le)
           (by positivity))).trans ?_
       rw[← Real.rpow_add hB,neg_add_cancel,Real.rpow_zero];exact_mod_cast hpos n
   · exact_mod_cast ((hfg n).trans (Nat.mul_le_mul_left r (hR (r * n)))).trans
       (by have:=Nat.mul_le_mul_left r (Nat.le_mul_of_pos_right (width x) hn)
           simp only[Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at *;omega :
         _ ≤ (r * (width x + 2 * R * r) + 1) * n)
/-- Polylogarithmic growth `floor(1 + log(n + 2)^alpha)` (`alpha > 0`) is never realizable. -/
theorem not_isRealizableGrowth_polylog {α : ℝ} (hα : 0 < α) :
    ¬ IsRealizableGrowth (fun n : ℕ => ⌊1 + (Real.log ((n : ℝ) + 2)) ^ α⌋₊) := by
 rintro ⟨A,hf,hz,ht,hd,w,φ,x,hw,hφ,hcons,hx,heq⟩
 rcases ENat.ne_top_iff_exists.mp hx with ⟨M,hM⟩
 let f (n : ℕ):=⌊1 + Real.log (n + 2) ^ α⌋₊
 have hln : ∀ n : ℕ,0 ≤ Real.log (n + 2):=fun n=>Real.log_nonneg (by linarith)
 have hpow1 : ∀ {u v p : ℝ},0 < u → 0 < p → u ^ (1 / p) ≤ v → u ≤ v ^ p:=fun hu hp h=>by
   have:=Real.rpow_le_rpow (by positivity) h hp.le
   rwa [← Real.rpow_mul hu.le,one_div_mul_cancel hp.ne',Real.rpow_one] at this
 rcases monotone_realizable_dichotomy (fun a b hab=>Nat.floor_mono <| by
     have : (a : ℝ) ≤ b:=Nat.cast_le.mpr hab
     linarith [Real.rpow_le_rpow (hln a)
       (Real.log_le_log (by positivity) (by linarith : (a : ℝ) + 2 ≤ b + 2)) hα.le])
     (fun n=>Nat.le_floor (by push_cast;linarith [Real.rpow_nonneg (hln n) α]))
     ⟨A,hf,hz,ht,hd,w,φ,x,hw,hφ,hcons,hM.symm,heq⟩ with
   ⟨r,_,_,_,hfg,_⟩ | ⟨hM2,c₁,_,hc₁,_,hbd⟩
 · let B : ℝ := ((2 * r + 1 : ℕ) : ℝ) ^ (1 / α);let n:=⌈Real.exp B⌉₊
   have hpw:=hpow1 (by positivity) hα (Real.log_exp B ▸
     Real.log_le_log (Real.exp_pos B) (by linarith [Nat.le_ceil (Real.exp B)] : _ ≤ (n : ℝ) + 2))
   have : 2 * r + 1 ≤ f n:=Nat.le_floor (by linarith)
   have h2 : f n ≤ r * 2:=by simpa [Qo] using hfg n
   omega
 · set e : ℝ := 1 / ((M - 1 : ℕ) : ℝ)
   have he : 0 < e:=one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
   set d : ℝ := e / 2 / α;have hd : 0 < d:=div_pos (half_pos he) hα
   have hda : 0 < d ^ α:=Real.rpow_pos_of_pos hd α
   let X:=max (max ((4 / (c₁ * d ^ α)) ^ (1 / (e / 2))) 2) ((3 / c₁) ^ (1 / e))
   let n:=⌈X⌉₊;have hng : X ≤ n:=Nat.le_ceil X
   have hn2 : (2 : ℝ) ≤ n:=((le_max_right ..).trans (le_max_left ..)).trans hng
   have hy : 0 < (n : ℝ) + 2:=add_pos_of_nonneg_of_pos n.cast_nonneg two_pos
   have hlg : Real.log (n + 2) ^ α ≤ c₁ / 4 * ((n : ℝ) + 2) ^ e:=by
     have h1 : Real.log (n + 2) ≤ ((n : ℝ) + 2) ^ d / d:=(le_div_iff₀' hd).mpr (by
       linarith only [Real.log_rpow hy d,Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy d)])
     have h2:=(div_le_iff₀ (mul_pos hc₁ hda)).mp (hpow1
       (div_pos (by norm_num) (mul_pos hc₁ hda)) (half_pos he)
       (((le_max_left ..).trans (le_max_left ..)).trans
         (hng.trans (le_add_of_nonneg_right zero_le_two))))
     have h3:=mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hy.le (e / 2))
     rw[mul_right_comm,← Real.rpow_add hy,add_halves,mul_comm (((n : ℝ) + 2) ^ e)] at h3
     refine ((Real.rpow_le_rpow (hln n) h1 hα.le).trans_eq ?_).trans
       ((div_le_iff₀ hda).mpr (show ((n : ℝ) + 2) ^ (e / 2) ≤ _ by linarith only [h3]))
     rw[Real.div_rpow (Real.rpow_nonneg hy.le d) hd.le,← Real.rpow_mul hy.le,
       div_mul_cancel₀ _ hα.ne']
   have he1 : e ≤ 1:=div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) (Nat.cast_nonneg _)
   have h2n : ((n : ℝ) + 2) ^ e ≤ 2 * (n : ℝ) ^ e:=by
     refine (Real.rpow_le_rpow (by linarith) (by linarith : (n : ℝ) + 2 ≤ 2 * n) he.le).trans ?_
     rw[Real.mul_rpow zero_le_two (Nat.cast_nonneg n)];exact mul_le_mul_of_nonneg_right
       ((Real.rpow_le_rpow_of_exponent_le one_le_two he1).trans_eq (Real.rpow_one 2))
       (by positivity)
   have hgt : 3 ≤ c₁ * (n : ℝ) ^ e:=by
     simpa [mul_div_cancel₀ _ hc₁.ne'] using mul_le_mul_of_nonneg_left
       (hpow1 (by positivity) he ((le_max_right ..).trans hng)) hc₁.le
   have : (f n : ℝ) ≤ 1 + Real.log (n + 2) ^ α :=
     Nat.floor_le (by linarith [Real.rpow_nonneg (hln n) α])
   have hb1:=(hbd n (Nat.one_le_cast.mp (show (1 : ℝ) ≤ n by linarith only [hn2]))).1
   have hm:=mul_le_mul_of_nonneg_left h2n (div_nonneg hc₁.le (by norm_num : (0 : ℝ) ≤ 4))
   dsimp only[f] at this;linarith only [this,hlg,hm,hgt,hb1]
/-- If `f_r` (`r > 0`) is realizable at total weight `M`, then `M >= 2` and `1/(M-1) <= r <= 1`. -/
theorem weight_exponent_bounds {M : ℕ} {r : ℝ} (hr : 0 < r)
    (hreal : IsRealizableGrowthWithWeight M (powerGrowth r)) :
    2 ≤ M ∧ 1 / ((M - 1 : ℕ) : ℝ) ≤ r ∧ r ≤ 1 := by
 rcases monotone_realizable_dichotomy (fun _ _ h=>Nat.floor_mono
     (by linarith [Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) hr.le]))
     (ZX r) hreal with ⟨a,_,_,_,hfg,_⟩ | ⟨hM2,c₁,c₂,hc₁,_,hbd⟩
 · refine (QF hr (C:=a * 2) fun n _=>?_).elim
   simpa [Real.rpow_zero,Qo] using (zV r n).trans (Nat.cast_le.mpr (hfg n))
 · refine ⟨hM2,by_contra fun h=>QF (lt_of_not_ge h) (C:=2 / c₁) fun n hn=>?_,
     by_contra fun h=>QF (lt_of_not_ge h) (C:=c₂) fun n hn=>?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ hc₁,mul_comm]
     linarith [(hbd n hn).1,Nat.floor_le (add_nonneg zero_le_one (Real.rpow_nonneg
       (Nat.cast_nonneg n) r)),
       Real.one_le_rpow (Nat.one_le_cast.mpr hn) hr.le]
   · simpa [Real.rpow_one] using (zV r n).trans (hbd n hn).2
/-- At total weight `2`, every trajectory is eventually periodic or grows linearly (`~ f_1`). -/
theorem weight_two_dichotomy {A : Type*} [Finite A] [Zero A] [TopologicalSpace A]
    [DiscreteTopology A] {w : A → ℕ} {φ : (ℤ → A) → (ℤ → A)} {x : ℤ → A}
    (hw : IsWeightFunction w) (hφ : IsCellularAutomaton φ) (hcons : IsConservative w φ)
    (hx : totalWeight w x = 2) :
    (∃ n₀ p : ℕ, 0 < p ∧ ∀ n : ℕ, growth φ x (n₀ + n + p) = growth φ x (n₀ + n)) ∨
      (∃ c₁ c₂ N₀ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧ (∀ n : ℕ, N₀ ≤ n → n ≤ c₁ * growth φ x n) ∧
        (∀ n : ℕ, growth φ x n ≤ c₂ * (n + 1)) ∧
        (1 ≤ width x → AsympEquiv (powerGrowth 1) (growth φ x))) := by
 classical
 cases nonempty_fintype A
 rcases (isCellularAutomaton_iff_hasRadius φ).mp hφ with ⟨R,F,hF⟩
 have hF0:=j1 hw hF hcons;have hx2 : totalWeight w x = (2 : ℕ):=hx
 let A1:={a : A // w a = 1};let sc (a : A) (p n : ℤ) : A:=if n = p then a else 0
 have h1s (a : A1) : ∃ (b : A1) (δ : ℤ),|δ| ≤ R ∧ φ (sc a.1 0) = sc b.1 δ:=by
   rcases kl hw ((hcons _).trans (by
     rw[ze hw {0} fun n h=>by simp[sc] at h;simp[h.1]];simp[sc,a.2]) :
     totalWeight w (φ (sc a.1 0)) = (1 : ℕ)) with ⟨s,hs,hc,hsum⟩
   rcases nonempty_iff_ne_empty.mpr (fun e : s = ∅=>by rw[e,sum_empty] at hsum;omega) with
     ⟨δ,hδ⟩
   have hse : s = {δ}:=eq_singleton_iff_unique_mem.mpr ⟨hδ,fun m hm=>card_le_one.mp hc m hm δ
     hδ⟩
   rw[hse,sum_singleton] at hsum
   rcases by_contra (fun h : ¬∃ i : Fin (2 * R + 1),sc a.1 0 (δ - R + i.1) ≠ 0=>(hs δ).mp hδ
     ((hF _ δ).trans ((congrArg F (funext fun i=>not_not.mp (h ⟨i,·⟩))).trans hF0)))
     with ⟨i,hi⟩
   simp only[sc,ne_eq,ite_eq_right_iff] at hi
   refine ⟨⟨_,hsum⟩,δ,abs_le.mpr ⟨by omega,by omega⟩,funext fun n=>?_⟩
   by_cases hn : n = δ;· simp only[hn,↓reduceIte,sc]
   simp only[not_not.mp (mt (hs n).mpr (by simp[hse,hn])),hn,↓reduceIte,sc]
 choose nxt dsp hdsp h1eq using h1s
 let tc (a b : A1) (p q n : ℤ) : A:=if n = p then a.1 else if n = q then b.1 else 0
 have h2w (a b : A1) (p q : ℤ) (hpq : p < q) : width (tc a b p q) = (q - p).toNat:=by
   have ne (c : A1) : c.1 ≠ 0:=fun h=>by have:=c.2;rw[h,hw.1] at this;omega
   refine zW hpq fun n=>?_;rcases eq_or_ne n p with rfl | hp;· simp only[mem_insert,
     mem_singleton,true_or,↓reduceIte,ne_eq,ne a,not_false_eq_true,tc]
   rcases eq_or_ne n q with rfl | hq<;>simp_all [tc,ne b]
 have h1sh (c : A1) (u n : ℤ) : φ (kC u (sc c.1 0)) n = sc (nxt c).1 (u + dsp c) n:=by
   rw[zX hφ.2,h1eq c];simp only[kC,sc,show n - u = dsp c ↔ n = u + dsp c by omega]
 have h2s a b p q (_ : 2 * (R : ℤ) < q - p) :
     φ (tc a b p q) = tc (nxt a) (nxt b) (p + dsp a) (q + dsp b):=funext fun n=>by
   have:=abs_le.mp (hdsp a);have:=abs_le.mp (hdsp b);by_cases hm : n ≤ p + R
   · rw[hF,funext fun i : Fin (2 * R + 1)=>show tc a b p q (n - R + i.1) =
       kC p (sc a.1 0) (n - R + i.1) by
         simp only[show n - (R : ℤ) + i.1 ≠ q by omega,↓reduceIte,kC,sub_eq_zero,tc,
           sc],← hF,h1sh]
     simp only[show n ≠ q + dsp b by omega,↓reduceIte,sc,tc]
   · rw[hF,funext fun i : Fin (2 * R + 1)=>show tc a b p q (n - R + i.1) =
       kC q (sc b.1 0) (n - R + i.1) by
         simp only[show n - (R : ℤ) + i.1 ≠ p by omega,↓reduceIte,kC,sub_eq_zero,tc,
           sc],← hF,h1sh]
     simp only[show n ≠ p + dsp a by omega,↓reduceIte,sc,tc]
 let ds (a : A1) (t : ℕ) : ℤ := ∑ k ∈ range t,dsp (nxt^[k] a)
 have hadd c s t : ds c (s + t) = ds c s + ds (nxt^[s] c) t:=by
   simp only[ds,sum_range_add,add_right_inj]
   exact sum_congr rfl fun k _=>by rw[Nat.add_comm s k,iterate_add_apply]
 have hpm {c L} (hc : nxt^[L] c = c) (u : ℕ) : nxt^[L * u] c = c :=
   Nat.rec rfl (fun u ih=>by rw[Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,hc]) u
 have hgbd a b (k : ℕ) : |ds b k - ds a k| ≤ 2 * (R : ℤ) * k :=
   Nat.rec (by simp[ds]) (fun k ih=>abs_le.mpr (by
     have:=abs_le.mp ih;simp only[ds,sum_range_succ,Nat.cast_succ]
     have:=abs_le.mp (hdsp (nxt^[k] a));have:=abs_le.mp (hdsp (nxt^[k] b))
     exact ⟨by linarith,by linarith⟩)) k
 have hlin:=ZY hw ⟨F,hF⟩ hcons hx2
 let P:=Fintype.card (A1 × A1);let Wb:=max (width x) (4 * R + 1)
 let Ws:=Wb + 2 * R * (2 * P + 4) + 4
 by_cases hbd : ∀ n,growth φ x n ≤ Ws;· exact .inl (ZS hw hφ.2 hcons hx2 hbd)
 right;rcases not_forall.mp hbd with ⟨mh,hmh0⟩;have hmh:=lt_of_not_ge hmh0
 have hRpos : 0 < R:=by_contra fun _=>by
   have:=hlin mh;rw[show R = 0 by omega] at this;have : width x ≤ Wb:=le_max_left ..;omega
 rcases (by
   let low:=(range (mh + 1)).filter fun k=>growth φ x k ≤ 2 * R
   by_cases hl : low.Nonempty
   · let k₀ := low.max' hl;rcases mem_filter.mp (low.max'_mem hl) with ⟨hr,hkw⟩
     have hlt : k₀ < mh:=by_contra fun _=>by
       have:=mem_range.mp hr;change growth φ x k₀ ≤ 2 * R at hkw
       rw[show k₀ = mh by omega] at hkw;omega
     have hall k (h1 : k₀ + 1 ≤ k) (_ : k ≤ mh) : 2 * R < growth φ x k:=by_contra fun h =>
       (low.le_max' k (mem_filter.mpr ⟨mem_range.mpr (by omega),not_lt.mp h⟩)).not_gt h1
     have h1 : growth φ x (k₀ + 1) ≤ growth φ x k₀ + 2 * R:=by
       simpa only [growth,iterate_succ_apply'] using
         ZZ hw ⟨F,hF⟩ hcons ((kI hcons k₀ x).trans hx2)
     exact ⟨_,hlt,hall _ le_rfl hlt,by
       linarith [show 4 * R + 1 ≤ Wb from le_max_right ..],hall⟩
   · have hall k (_ : k ≤ mh) : 2 * R < growth φ x k:=by_contra fun h =>
       hl ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),not_lt.mp h⟩⟩
     exact ⟨0,Nat.zero_le _,hall 0 (Nat.zero_le _),le_max_left ..,fun k _=>hall k⟩ :
   ∃ m₀ ≤ mh,2 * R < growth φ x m₀ ∧ growth φ x m₀ ≤ Wb ∧
     ∀ k,m₀ ≤ k → k ≤ mh → 2 * R < growth φ x k) with ⟨m₀,_,hm₀gt,_,hm₀all⟩
 rcases kl hw ((kI hcons m₀ x).trans hx2)
   with ⟨s,hs,_,hsum⟩
 have hsc2 : s.card = 2:=by_contra fun _=>by
   have:=zd (x:=(φ^[m₀]) x) fun m n hm hn =>
     card_le_one.mp (by omega) m ((hs m).mpr hm) n ((hs n).mpr hn)
   change 2 * R < width ((φ^[m₀]) x) at hm₀gt;omega
 have hsne : s.Nonempty:=card_pos.mp (by omega);let p:=s.min' hsne;let q:=s.max' hsne
 have hwy : growth φ x m₀ = (q - p).toNat:=kT hs hsne
 have hpq : p < q:=by omega
 have hsp : s = {p,q}:=(eq_of_subset_of_card_le
   (fun u hu=>by simp at hu;exact hu.elim (· ▸ s.min'_mem hsne) (· ▸ s.max'_mem hsne))
   (by rw[hsc2,card_pair hpq.ne])).symm
 rw[hsp,sum_pair hpq.ne] at hsum
 have:=hw.2 _ ((hs p).mp (s.min'_mem hsne));have:=hw.2 _ ((hs q).mp (s.max'_mem hsne))
 let a : A1:=⟨(φ^[m₀]) x p,by omega⟩;let b : A1:=⟨(φ^[m₀]) x q,by omega⟩
 have hyeq : (φ^[m₀]) x = tc a b p q:=funext fun n=>by
   rcases eq_or_ne n p with rfl | hp;· simp only[↓reduceIte,tc,a]
   rcases eq_or_ne n q with rfl | hq
   · dsimp[tc,b];rw[if_neg hp,if_pos rfl]
   · simp only[not_not.mp (mt (hs n).mpr (by simp[hsp,hp,hq])),hp,↓reduceIte,hq,tc]
 rcases not_injective_iff.mp (fun h : Injective (fun i : Fin (P + 1)=>(nxt^[i.1] a,nxt^[i.1] b))
  =>(Fintype.card_le_of_injective _ h).not_gt (by simp only[Fintype.card_prod,Fintype.card_fin,
     lt_add_iff_pos_right,Order.lt_one_iff,P])) with ⟨i0,j0,hij0,hne0⟩
 rcases (by
   rcases lt_trichotomy i0.1 j0.1 with h | h | h
   · exact ⟨i0.1,j0.1,h,by omega,hij0⟩
   · exact (hne0 (Fin.ext h)).elim
   · exact ⟨j0.1,i0.1,h,by omega,hij0.symm⟩ :
   ∃ i j,i < j ∧ j ≤ P ∧ (nxt^[i] a,nxt^[i] b) = (nxt^[j] a,nxt^[j] b))
   with ⟨i,j,hij,hjP,hpab⟩
 let L:=j - i;let a':=nxt^[i] a;let b':=nxt^[i] b;have hLpos : 0 < L:=by omega
 have hpa' : nxt^[L] a' = a':=by
   simpa [a',show j = L + i by omega,iterate_add_apply] using (congrArg Prod.fst hpab).symm
 have hpb' : nxt^[L] b' = b':=by
   simpa [b',show j = L + i by omega,iterate_add_apply] using (congrArg Prod.snd hpab).symm
 let Δ : ℤ := ds b' L - ds a' L
 have hcyc t : ds b' t - ds a' t = (t / L : ℕ) * Δ + (ds b' (t % L) - ds a' (t % L)):=by
   have hm (u : ℕ) : ds b' (L * u) - ds a' (L * u) = (u : ℤ) * Δ := Nat.rec (by simp[ds])
     (fun _ ih=>by simp only[Nat.mul_succ,hadd,hpm hpb',hpm hpa',Nat.cast_succ];linarith) u
   conv_lhs=>rw[← Nat.div_add_mod t L]
   rw[hadd,hadd,hpm hpb',hpm hpa'];linarith [hm (t / L)]
 have hRle {k} (hk : k ≤ P) : 2 * (R : ℤ) * k ≤ 2 * R * P :=
   mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by omega)
 have hsep (t : ℕ) : t ≤ mh - m₀ → 2 * (R : ℤ) < q + ds b t - (p + ds a t) ∧
     (φ^[m₀ + t]) x = tc (nxt^[t] a) (nxt^[t] b) (p + ds a t) (q + ds b t) :=
   Nat.rec (fun _=>⟨by simp[ds];omega,by simpa [ds] using hyeq⟩) (fun t ih ht=>by
     rcases ih (by omega) with ⟨hgt,heq⟩
     have hes : (φ^[m₀ + (t + 1)]) x =
         tc (nxt^[t + 1] a) (nxt^[t + 1] b) (p + ds a (t + 1)) (q + ds b (t + 1)):=by
       rw[← Nat.add_assoc,iterate_succ_apply',heq,h2s _ _ _ _ hgt]
       simp only[iterate_succ_apply',ds,sum_range_succ,add_assoc]
     have hgw:=hm₀all (m₀ + (t + 1)) (by omega) (by omega);simp only[growth,hes] at hgw
     have:=abs_le.mp (hdsp (nxt^[t] a));have:=abs_le.mp (hdsp (nxt^[t] b))
     simp only[ds,sum_range_succ] at hes hgw ⊢
     set pa:=p + (ds a t + dsp (nxt^[t] a));set qb:=q + (ds b t + dsp (nxt^[t] b))
     have hlt : pa < qb:=by_contra fun _=>by
       have he : qb = pa:=by omega
       have hf z (hz : tc (nxt^[t + 1] a) (nxt^[t + 1] b) pa qb z ≠ 0) : z = pa :=
         by_contra fun h1=>hz (by dsimp[tc];rw[if_neg h1,if_neg (he ▸ h1)])
       rw[zd fun u v hu hv=>(hf u hu).trans (hf v hv).symm] at hgw;omega
     rw[h2w _ _ _ _ hlt] at hgw;exact ⟨by omega,hes⟩) t
 have hhg : (Wb : ℤ) + 2 * R * (2 * P + 4) + 4 < q - p + (ds b (mh - m₀) - ds a (mh - m₀)):=by
   rcases hsep (mh - m₀) le_rfl with ⟨_,he⟩;rw[show m₀ + (mh - m₀) = mh by omega] at he
   have : growth φ x mh = (q + ds b (mh - m₀) - (p + ds a (mh - m₀))).toNat:=by
     rw[growth,he,h2w _ _ _ _ (by omega)]
   have : (Ws : ℤ) = Wb + 2 * (R : ℤ) * (2 * P + 4) + 4:=by push_cast [Ws];ring
   omega
 have : q - p ≤ Wb:=by omega
 have : (0 : ℤ) < R:=Nat.cast_pos.mpr hRpos;have : 0 ≤ 2 * (R : ℤ) * P:=mul_nonneg (by omega)
   (Nat.cast_nonneg P)
 have hile : i ≤ mh - m₀ := by_contra fun _=>by
   linarith [(abs_le.mp (hgbd a b (mh - m₀))).2,hRle (show mh - m₀ ≤ P by omega)]
 let tr:=mh - m₀ - i;have:=hRle ((Nat.mod_lt tr hLpos).le.trans (by omega : L ≤ P))
 have hΔ : 0 < Δ := by_contra fun _=>by
   have : ds b (mh - m₀) - ds a (mh - m₀) =
       ds b i - ds a i + ((tr / L : ℕ) * Δ + (ds b' (tr % L) - ds a' (tr % L))):=by
     rw[show mh - m₀ = i + tr by omega,hadd,hadd,← hcyc tr];dsimp[a',b'];ring
   have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℤ) (tr / L)) (by omega : Δ ≤ 0);
     linarith [
     (abs_le.mp (hgbd a b i)).2,(abs_le.mp (hgbd a' b' (tr % L))).2,hRle (by omega : i ≤ P)]
 let ts:=L * (tr / L);let T₀ := m₀ + (i + ts)
 have htse : mh - m₀ = i + ts + tr % L:=by have:=Nat.div_add_mod tr L;omega
 rcases hsep (i + ts) (by omega) with ⟨_,hsync⟩
 have has : nxt^[i + ts] a = a':=by rw[Nat.add_comm,iterate_add_apply];exact hpm hpa' _
 have hbs : nxt^[i + ts] b = b':=by rw[Nat.add_comm,iterate_add_apply];exact hpm hpb' _
 let ps:=p + ds a (i + ts);let qs:=q + ds b (i + ts)
 have : 2 * (R : ℤ) * P + 6 * R + 2 < qs - ps:=by
   rw[htse,hadd b (i + ts),hadd a (i + ts),has,hbs] at hhg
   linarith [(abs_le.mp (hgbd a' b' (tr % L))).2,Nat.cast_nonneg (α:=ℤ) Wb]
 have hstay t : 2 * (R : ℤ) < qs + ds b' t - (ps + ds a' t) ∧
     ((t / L : ℕ) : ℤ) + 1 ≤ qs + ds b' t - (ps + ds a' t):=by
   have:=hRle ((Nat.mod_lt t hLpos).le.trans (by omega : L ≤ P))
   have:=le_mul_of_one_le_right (Nat.cast_nonneg (α := ℤ) (t / L)) hΔ
   have:=hcyc t;have:=(abs_le.mp (hgbd a' b' (t % L))).1;exact ⟨by linarith,by linarith⟩
 have hgrow t : t / L + 1 ≤ growth φ x (T₀ + t):=by
   have he (k : ℕ) : (φ^[T₀ + k]) x = tc (nxt^[k] a') (nxt^[k] b') (ps + ds a' k) (qs + ds b' k) :=
     Nat.rec (by simpa [T₀,ds,has,hbs,ps,qs] using hsync) (fun k ih=>by
       rw[Nat.add_succ,iterate_succ_apply',ih,h2s _ _ _ _ (hstay k).1]
       simp only[Nat.succ_eq_add_one,iterate_succ_apply',ds,sum_range_succ,add_assoc]) k
   rcases hstay t with ⟨_,_⟩;rw[growth,he t,h2w _ _ _ _ (by omega)];omega
 let c₂ := width x + 2 * R + 1
 have hc2 n m (hnm : n ≤ m) : growth φ x n ≤ c₂ * (m + 1):=(hlin n).trans (by
   rw[Nat.mul_add,Nat.mul_one,Nat.add_comm (c₂ * m)]
   exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hnm))
 refine ⟨2 * L + 1,c₂,2 * T₀,by omega,by omega,fun n _=>?_,fun n=>hc2 n n le_rfl,
   fun hwx=>⟨T₀ + L + 2,c₂,by omega,by omega,fun n=>?_,fun n=>by
     rw[QG];exact hc2 n (c₂ * n) (Nat.le_mul_of_pos_left n (by omega))⟩⟩
 · have:=hgrow (n - T₀);rw[show T₀ + (n - T₀) = n by omega] at this
   have hs1 : n - T₀ ≤ L * ((n - T₀) / L + 1):=by
     have:=Nat.div_add_mod (n - T₀) L;have:=Nat.mod_lt (n - T₀) hLpos;rw[Nat.mul_add];omega
   exact (by omega : n ≤ 2 * (n - T₀)).trans ((Nat.mul_assoc 2 L _ ▸ Nat.mul_le_mul_left 2
     hs1).trans (Nat.mul_le_mul (Nat.le_succ _) this))
 · rw[QG];rcases Nat.eq_zero_or_pos n with rfl | hn1
   · simpa [growth] using (by omega : 1 ≤ (T₀ + L + 2) * 1).trans (Nat.mul_le_mul_left _ hwx)
   · set ac:=T₀ + L + 2
     have h1 : T₀ + L * n ≤ ac * n:=by
       have:=Nat.le_mul_of_pos_right T₀ hn1
       rw[show ac * n = T₀ * n + L * n + 2 * n by dsimp[ac];simp only[Nat.add_mul]];omega
     have hge:=hgrow (ac * n - T₀);rw[show T₀ + (ac * n - T₀) = ac * n by omega] at hge
     have:=(Nat.le_div_iff_mul_le hLpos).mpr (by rw[Nat.mul_comm];omega : n * L ≤ ac * n - T₀)
     exact (by omega : n + 1 ≤ growth φ x (ac * n)).trans (Nat.le_mul_of_pos_left _ (by omega))
/-- For `r >= 0`, `f_r` is realizable at total weight `2` if and only if `r = 0` or `r = 1`. -/
theorem weight_two_realizableExponent_iff {r : ℝ} (hr : 0 ≤ r) :
    IsRealizableGrowthWithWeight 2 (powerGrowth r) ↔ r = 0 ∨ r = 1 := by
 refine ⟨fun h=>?_,fun h=>h.elim (fun e=>e ▸ ?_) fun e=>e ▸ ?_⟩
 · rcases eq_or_lt_of_le hr with rfl | hr0;· exact .inl rfl
   rcases eq_or_lt_of_le (weight_exponent_bounds hr0 h).2.2 with rfl | hr1;· exact .inr rfl
   rcases h with ⟨A,_,_,_,_,w,φ,x,hw,hφ,hcons,hM,a,s,ha,hs,hfg,hgf⟩
   rcases weight_two_dichotomy hw hφ hcons (by simpa using hM) with
     ⟨_,_,hp,hper⟩ | ⟨_,_,_,_,_,_,_,hwx_imp⟩
   · rcases ZU hp hper with ⟨U,hU⟩
     exact (QF hr0 (C:=((a * U : ℕ) : ℝ)) fun n _=>by
       simpa [Real.rpow_zero] using (zV r n).trans
         (Nat.cast_le.mpr ((hfg n).trans (Nat.mul_le_mul_left a (hU (a * n)))))).elim
   · have hwx : 1 ≤ width x:=by_contra fun h=>by
       have h0:=(ZX r 0).trans (hfg 0)
       simp only[growth,mul_zero,iterate_zero,id_eq,show width x = 0 by omega,nonpos_iff_eq_zero,
         one_ne_zero] at h0
     rcases hwx_imp hwx with ⟨b,_,hb,_,h1g,_⟩
     set m:=b * s;have hm : 0 < m:=Nat.mul_pos hb hs
     refine (QF hr1 (C:=2 * m * (m : ℝ) ^ r) fun n hn=>?_).elim
     have hnb : n + 1 ≤ m * powerGrowth r (m * n):=(QG n ▸ h1g n).trans (by
       simpa [m,Nat.mul_assoc,Nat.mul_left_comm b s] using Nat.mul_le_mul_left b (hgf (b * n)))
     have h1 : (n : ℝ) ≤ m * powerGrowth r (m * n):=by
       linarith [show (n : ℝ) + 1 ≤ m * powerGrowth r (m * n) by exact_mod_cast hnb]
     have h2 : (powerGrowth r (m * n) : ℝ) ≤ 1 + ((m * n : ℕ) : ℝ) ^ r :=
       Nat.floor_le (by positivity)
     have h3 : (1 : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ r :=
       Real.one_le_rpow (by exact_mod_cast Nat.mul_pos hm hn) hr0.le
     rw[Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] at h2 h3
     rw[Real.rpow_one];nlinarith [Nat.cast_nonneg (α := ℝ) m]
 · let _ : TopologicalSpace (Fin 2):=⊥
   let w (a : Fin 2) : ℕ := if a = 0 then 0 else 1
   let x (n : ℤ) : Fin 2:=if n = 0 ∨ n = 1 then 1 else 0
   have hs : ∀ n : ℤ,n ∈ ({0,1} : Finset ℤ) ↔ x n ≠ 0:=fun n=>by
     by_cases h : n = 0 ∨ n = 1<;>simp[x,h]
   have hwx : width x = 1:=zW (by omega) hs
   have hw : IsWeightFunction w:=⟨rfl,fun _ h=>by simp only[Fin.isValue,h,↓reduceIte,
     Order.lt_one_iff,w]⟩
   refine ⟨Fin 2,inferInstance,inferInstance,⊥,⟨rfl⟩,w,id,x,hw,
     ⟨continuous_id,fun _=>rfl⟩,fun _=>rfl,?_,2,1,by omega,by omega,
     fun _=>by simp[Qo,growth,hwx],fun _=>by simp[Qo,growth,hwx]⟩
   rw[ze hw {0,1} fun n=>(hs n).mpr];rfl
 · let _ : TopologicalSpace (Fin 4):=⊥
   let w (a : Fin 4) : ℕ := a.1 % 2 + a.1 / 2
   have hw : IsWeightFunction w :=
     ⟨rfl,fun a h=>by have:=a.2;have : a.1 ≠ 0:=fun e=>h (Fin.ext e);dsimp[w];omega⟩
   let φ (x : ℤ → Fin 4) (n : ℤ) : Fin 4:=⟨(x n).1 % 2 + 2 * ((x (n - 1)).1 / 2),by omega⟩
   let cfg (t : ℕ) (n : ℤ) : Fin 4 :=
     ⟨(if n = 0 then 1 else 0) + 2 * if n = (t : ℤ) + 1 then 1 else 0,by split_ifs<;>omega⟩
   have hit : ∀ t,(φ^[t]) (cfg 0) = cfg t:=fun t=>by
     induction t with
     | zero=>rfl
     | succ t ih =>
       funext n;rw[iterate_succ_apply',ih];refine Fin.ext ?_
       dsimp only[φ,cfg];split_ifs<;>omega
   have hnz : ∀ t n,cfg t n ≠ 0 ↔ n = 0 ∨ n = (t : ℤ) + 1:=fun t n=>by
     rw[ne_eq,Fin.ext_iff];dsimp only[cfg,Fin.val_zero]
     by_cases h0 : n = 0<;>by_cases h1 : n = (t : ℤ) + 1<;>simp[h0,h1]
   have hwid : ∀ t,width (cfg t) = t + 1:=fun t=>by
     have:=zW (x:=cfg t) (p:=0) (q:=(t : ℤ) + 1) (by omega) fun n=>by simp only[mem_insert,
       mem_singleton,Fin.isValue,hnz]
     omega
   have sm (f : ℤ → ℕ∞) : Summable f :=
     ⟨_,tendsto_atTop_iSup fun _ _ h=>sum_le_sum_of_subset h⟩
   refine ⟨Fin 4,inferInstance,inferInstance,⊥,⟨rfl⟩,w,φ,cfg 0,hw,
     ko (R:=1)
       ⟨fun u=>⟨(u 1).1 % 2 + 2 * ((u 0).1 / 2),by omega⟩,
       fun x n=>Fin.ext (by
         have e1 : x (n - (1 : ℕ) + ((1 : Fin 3) : ℕ)) = x n:=congrArg x (by dsimp;omega)
         have e0 : x (n - (1 : ℕ) + ((0 : Fin 3) : ℕ)) = x (n - 1):=congrArg x (by dsimp;omega)
         dsimp only[φ];rw[e1,e0])⟩,
     fun x=>by
       have hwφ : ∀ n,(w (φ x n) : ℕ∞) = ((x n).1 % 2 : ℕ) + ((x (n - 1)).1 / 2 : ℕ) :=
         fun n=>by dsimp only[w,φ];exact_mod_cast (by omega : _ = _)
       simp only[totalWeight,hwφ,(sm _).tsum_add (sm _),w,Nat.cast_add]
       exact congrArg _ ((Equiv.subRight (1 : ℤ)).tsum_eq fun n=>(((x n).1 / 2 : ℕ) : ℕ∞)),
     ?_,1,1,Nat.one_pos,Nat.one_pos,
     fun n=>by simp only[QG,growth,one_mul,hit,hwid,Std.le_refl],fun n=>by simp only[growth,
       hit,hwid,one_mul,QG,Std.le_refl]⟩
   rw[ze hw {0,1} fun n hn=>by simpa using (hnz 0 n).mp hn];norm_num [w,cfg]
private def K4 (M : TuringMachine) (out : ℕ) : TMConfig M :=
 { state:=⟨1,by omega⟩,head:=0,tape:=tmInitTape M out }
private instance instDecidableEqTapeMove : DecidableEq TapeMove
 | .left, .left | .stay, .stay | .right, .right => isTrue rfl
 | .left, .stay | .left, .right | .stay, .left | .stay, .right
 | .right, .left | .right, .stay => isFalse TapeMove.noConfusion
private abbrev kq (M : TuringMachine) (S : ℕ) :=
 Fin (M.numStates + 2) × Fin (S + 1) × (Fin (S + 1) → Fin (M.numSyms + 4))
private def k2 {M : TuringMachine} {S : ℕ} (c : kq M S) : kq M S:=if c.1.1 = 1 then c
 else
   let res:=M.trans c.1 (c.2.2 c.2.1);let h':=res.2.2.moveHead c.2.1.1
   if hh : h' < S + 1 then (res.1,⟨h',hh⟩,update c.2.2 c.2.1 res.2.1)
   else c
private def kp (M : TuringMachine) : ℕ := (M.numStates + 2) * (M.numSyms + 4) * 4
private def Kg (S h dir : ℕ) : Option (Fin (S + 1) × TapeMove) :=
 if dir = 0 then if h = 0 then some (⟨0,Nat.zero_lt_succ S⟩,.left) else none
 else if dir = 1 then if hh : h + 1 < S + 1 then some (⟨h + 1,hh⟩,.left) else none
 else if dir = 2 then if hh : h < S + 1 then some (⟨h,hh⟩,.stay) else none
 else if 0 < h then if hh : h - 1 < S + 1 then some (⟨h - 1,hh⟩,.right) else none
 else none
private def kb {M : TuringMachine} {S : ℕ} (c : kq M S) (p : Fin (kp M)) :
   Option (kq M S) :=
 let Q':=M.numStates + 2;let A':=M.numSyms + 4
 let qp : Fin Q':=⟨p.1 % Q',Nat.mod_lt _ (by omega)⟩
 let ap : Fin A':=⟨(p.1 / Q') % A',Nat.mod_lt _ (by omega)⟩;let dir:=(p.1 / Q') / A'
 if qp.1 = 1 then none
 else match Kg S c.2.1.1 dir with
   | none=>none
   | some (hp,mv)=>let res:=M.trans qp ap
     if res.1 = c.1 ∧ res.2.1 = c.2.2 hp ∧ res.2.2 = mv ∧
         ¬ (qp = c.1 ∧ hp = c.2.1 ∧ ap = c.2.2 hp) then
       some (qp,hp,update c.2.2 hp ap)
     else none
private def kK {M : TuringMachine} {S : ℕ} (x : kq M S) : Fin (kp M) :=
 let Q':=M.numStates + 2;let A':=M.numSyms + 4;let mv:=(M.trans x.1 (x.2.2 x.2.1)).2.2
 let dir : ℕ:=match mv with
   | .left=>if x.2.1.1 = 0 then 0 else 1
   | .stay=>2
   | .right=>3
 ⟨x.1.1 + Q' * (x.2.2 x.2.1).1 + Q' * A' * dir,by
   have hd:dir < 4:=by
     rcases mv with _ | _ | _<;>dsimp[dir];· split_ifs<;>omega
     · omega
     · omega
   have h1:=Nat.mul_le_mul_left Q' (x.2.2 x.2.1).2;have h2:=Nat.mul_le_mul_left (Q' * A') hd
   dsimp[kp,Q',A'] at *;linarith [x.1.2]⟩
private def QJ (mv : TapeMove) (h : ℕ) : ℕ :=
 match mv with | .left=>if h = 0 then 0 else 1 | .stay=>2 | .right=>3
private lemma kE {M : TuringMachine} {S : ℕ} :
   (∀ (c x : kq M S) (p : Fin (kp M)),
     kb c p = some x → k2 x = c ∧ x ≠ c ∧ kK x = p) ∧
   (∀ x : kq M S, k2 x ≠ x → kb (k2 x) (kK x) = some x):=by
 classical
 set Q':=M.numStates + 2;set A':=M.numSyms + 4
 refine ⟨fun c x p hp=>?_,fun ⟨xq,xh,xtp⟩ hne=>?_⟩
 · unfold kb at hp;dsimp only at hp
   set qp : Fin Q':=⟨p.1 % Q',Nat.mod_lt _ (by omega)⟩
   set ap : Fin A':=⟨p.1 / Q' % A',Nat.mod_lt _ (by omega)⟩;set dir:=p.1 / Q' / A'
   have hdir4:dir < 4:=by
     rw[show dir = p.1 / (Q' * A') from Nat.div_div_eq_div_mul ..];exact Nat.div_lt_of_lt_mul p.2
   split_ifs at hp with hq1
   cases hph : Kg S c.2.1.1 dir with
   | none=>simp only[hph,reduceCtorEq] at hp
   | some hm =>
     rcases hm with ⟨hprev,mv⟩;simp only[hph] at hp
     split_ifs at hp with hcond;injection hp with hxeq;subst hxeq
     rcases hcond with ⟨hr1,hr2,hr3,hne⟩
     have hmv:mv.moveHead hprev.1 = c.2.1.1 ∧ QJ mv hprev.1 = dir:=by
       unfold Kg at hph
       rcases (by revert hdir4;generalize dir = d;omega :
           dir = 0 ∨ dir = 1 ∨ dir = 2 ∨ dir = 3) with hd | hd | hd | hd <;>
         simp only[hd,one_ne_zero,Nat.reduceEqDiff,ite_true,ite_false] at hph ⊢ <;>
         split_ifs at hph<;>simp only[Option.some.injEq,Prod.mk.injEq] at hph <;>
         rcases hph with ⟨rfl,rfl⟩<;>simp[TapeMove.moveHead,QJ]<;>omega
     refine ⟨?_,fun e=>hne ⟨congrArg Prod.fst e,congrArg (·.2.1) e,by
       simpa using congrFun (congrArg (·.2.2) e) hprev⟩,Fin.ext ?_⟩
     · rcases c with ⟨cq,ch,ctp⟩;dsimp only at *
       simp only[k2,hq1,↓reduceIte,update_self,hr3,hmv.1,ch.2,↓reduceDIte,hr1,Fin.eta,hr2,
         update_idem,update_eq_self]
     · change qp.1 + Q' * (update c.2.2 hprev ap hprev).1 +
         Q' * A' * QJ (M.trans qp (update c.2.2 hprev ap hprev)).2.2 hprev.1 = p.1
       rw[update_self,show (M.trans qp ap).2.2 = mv from hr3,hmv.2];dsimp only[qp,ap,dir]
       have h1:=Nat.div_add_mod p.1 Q';have h2:=Nat.div_add_mod (p.1 / Q') A'
       calc p.1 % Q' + Q' * (p.1 / Q' % A') + Q' * A' * (p.1 / Q' / A')
         _ = Q' * (A' * (p.1 / Q' / A') + p.1 / Q' % A') + p.1 % Q':=by ring
         _ = p.1:=by rw[h2,h1]
 · by_cases hq1 : xq.1 = 1;· exact absurd (by simp only[k2,hq1,↓reduceIte]) hne
   set res:=M.trans xq (xtp xh)
   by_cases hh : res.2.2.moveHead xh.1 < S + 1;swap
   · exact absurd (by simp only[k2,hq1,↓reduceIte,hh,↓reduceDIte,res]) hne
   have hst:k2 (xq,xh,xtp) = (res.1,⟨_,hh⟩,update xtp xh res.2.1):=by
     simp only[k2,hq1,↓reduceIte,hh,↓reduceDIte,res]
   set d:=QJ res.2.2 xh.1;set cd:=(kK (xq,xh,xtp)).1
   have hv:cd = xq.1 + Q' * ((xtp xh).1 + A' * d):=by
     change xq.1 + Q' * (xtp xh).1 + Q' * A' * d = _;ring
   have hq:cd / Q' = (xtp xh).1 + A' * d:=by
     rw[hv,add_comm,Nat.mul_add_div (by omega),Nat.div_eq_zero_iff.mpr (.inr xq.2),add_zero]
   have e1:cd % Q' = xq.1:=by rw[hv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xq.2]
   have e2:cd / Q' % A' = (xtp xh).1:=by
     rw[hq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (xtp xh).2]
   have e3:cd / Q' / A' = d:=by
     rw[hq,add_comm,Nat.mul_add_div (by omega),
       Nat.div_eq_zero_iff.mpr (.inr (xtp xh).2),add_zero]
   have hph:Kg S (res.2.2.moveHead xh.1) d = some (xh,res.2.2):=by
     dsimp only[d];cases res.2.2<;>simp only[TapeMove.moveHead,QJ,Kg]
     · by_cases h0 : xh.1 = 0;· simp[h0,Fin.ext_iff]
       · simp only[h0,↓reduceIte,one_ne_zero,show xh.1 - 1 + 1 = xh.1 by omega,xh.2,↓reduceDIte,
           Fin.eta]
     · simp only[OfNat.ofNat_ne_zero,↓reduceIte,OfNat.ofNat_ne_one,xh.2,↓reduceDIte,Fin.eta]
     · simp[xh.2]
   rw[hst];unfold kb;dsimp only
   rw[if_neg (by omega : cd % Q' ≠ 1),e3,hph];dsimp only
   rw[show (⟨cd % Q',Nat.mod_lt _ (by omega)⟩ : Fin Q') = xq from Fin.ext e1,
     show (⟨cd / Q' % A',Nat.mod_lt _ (by omega)⟩ : Fin A') = xtp xh from Fin.ext e2,
     if_pos ⟨rfl,(update_self xh res.2.1 xtp).symm,rfl,fun ⟨a,b,c⟩=>hne <| by
       rw[hst];exact Prod.ext a.symm (Prod.ext b.symm (update_eq_self_iff.mpr
         ((update_self xh res.2.1 xtp).symm.trans c.symm)))⟩]
   simp only[update_idem,update_eq_self]
private def kv {M : TuringMachine} {S : ℕ} (c : kq M S) (k : ℕ) :
   Option (Fin (kp M)) :=
 ((List.finRange (kp M)).find? fun p=>decide (k ≤ p.1) && (kb c p).isSome)
private def kW {M : TuringMachine} {S : ℕ} (c : kq M S) (k : ℕ) : ℕ :=
 match ((List.finRange (kp M)).reverse.find?
     fun p=>decide (p.1 < k) && (kb c p).isSome) with
 | none=>0
 | some p=>p.1 + 1
private def kH {M : TuringMachine} {S : ℕ} (c : kq M S) : ℕ := kW c (kp M)
private lemma zf {M : TuringMachine} {S : ℕ} (c : kq M S) (k : ℕ) :
   kv c k = none ↔ ∀ q : Fin (kp M), k ≤ q.1 → (kb c q).isSome = false:=by
 simp[kv,List.find?_eq_none]
private lemma Z0 {M : TuringMachine} {S : ℕ} (c : kq M S) (k : ℕ)
   (p : Fin (kp M)) : kv c k = some p ↔ k ≤ p.1 ∧ (kb c p).isSome = true ∧
     ∀ q : Fin (kp M), k ≤ q.1 → q.1 < p.1 → (kb c q).isSome = false:=by
 unfold kv;rw[List.find?_eq_some_iff_append];constructor
 · rintro ⟨hp,xs,ys,heq,hbef⟩
   simp only[Bool.and_eq_true,decide_eq_true_eq] at hp
   have hlen:=congrArg List.length heq;simp only[List.length_finRange,List.length_append,
     List.length_cons] at hlen
   have hpa:(List.finRange (kp M))[xs.length]'(by simp;omega) = p:=by simp[heq]
   have hxp:xs.length = p.1:=by simpa using congrArg Fin.val hpa
   refine ⟨hp.1,hp.2,fun q hkq hqp=>?_⟩
   have hqm:q ∈ xs:=by
     have hqa:(List.finRange (kp M))[q.1]'(by simp only[List.length_finRange,
       Fin.is_lt]) = q:=by simp only[List.getElem_finRange,Fin.cast_mk,Fin.eta]
     rw[← hqa];simp only[heq,List.getElem_append_left (show q.1 < xs.length by omega)]
     exact List.getElem_mem _
   simpa [hkq] using hbef q hqm
 · rintro ⟨hkp,hps,hmin⟩
   refine ⟨by simp only[hkp,decide_true,hps,Bool.and_self],(List.finRange (kp M)).take p.1,
     (List.finRange (kp M)).drop (p.1 + 1),?_,fun q hq=>?_⟩
   · conv_lhs=>rw[← List.take_append_drop p.1 (List.finRange (kp M)),
       List.drop_eq_getElem_cons (by simp only[List.length_finRange,Fin.is_lt])]
     simp only[List.getElem_finRange,Fin.cast_mk,Fin.eta]
   · have hlt:q.1 < p.1:=by
       rcases List.mem_iff_getElem.mp hq with ⟨i,hi,rfl⟩;simp at hi ⊢;omega
     by_cases hkq : k ≤ q.1
     · simp only[hkq,decide_true,hmin q hkq hlt,Bool.and_false,Bool.not_false]
     · simp only[hkq,decide_false,Bool.false_and,Bool.not_false]
private lemma QI {M : TuringMachine} {S : ℕ} (c : kq M S) {k : ℕ}
   (_ : k ≤ kp M) : kW c k ≤ k ∧ (kW c k = 0 ∨ ∃ h : kW c k - 1 < kp M,
       (kb c ⟨kW c k - 1, h⟩).isSome = true) ∧
     ∀ q : Fin (kp M), kW c k ≤ q.1 → q.1 < k → (kb c q).isSome = false:=by
 unfold kW;cases hf : (List.finRange (kp M)).reverse.find?
     (fun p=>decide (p.1 < k) && (kb c p).isSome) with
 | none=>exact ⟨Nat.zero_le k,.inl rfl,fun q _ hqk=>by
     simpa [hqk] using List.find?_eq_none.mp hf q (by simp only[List.mem_reverse,
       List.mem_finRange])⟩
 | some r =>
   rcases List.find?_eq_some_iff_append.mp hf with ⟨hr,xs,_,hrev,hbef⟩
   simp only[Bool.and_eq_true,decide_eq_true_eq] at hr
   have hlen:=congrArg List.length hrev;simp only[List.length_reverse,List.length_finRange,
     List.length_append,List.length_cons] at hlen
   have hra:(List.finRange (kp M)).reverse[xs.length]'(by simp;omega) = r:=by simp[hrev]
   have hxr:xs.length = kp M - 1 - r.1:=by
     have:=congrArg Fin.val hra;simp at this;omega
   refine ⟨hr.1,.inr ⟨r.2,hr.2⟩,fun q hrq hqk=>?_⟩
   have hq2:q.1 < kp M:=q.2;let iq:=kp M - 1 - q.1
   have hgt:r.1 < q.1:=by dsimp at hrq;omega
   have hiq:iq < xs.length:=by dsimp[iq];omega
   have hqa:(List.finRange (kp M)).reverse[iq]'(by simp;dsimp[iq];omega) = q:=by
     ext;simp[iq];omega
   simpa [hqk] using hbef q (hqa ▸ by simp only[hrev,List.getElem_append_left hiq,List.getElem_mem])
private lemma kB {M : TuringMachine} {S : ℕ} (c : kq M S) :
   (∀ p : Fin (kp M), (kb c p).isSome = true →
     kv c (kW c p.1) = some p ∧ kW c p.1 ≤ kp M) ∧
   (kv c (kH c) = none ∧ kH c ≤ kp M) ∧
   (∀ k p, kv c k = some p → k ≤ p.1 ∧ (kb c p).isSome = true ∧
     kW c p.1 = (if k = 0 ∨ (∃ hk : k - 1 < kp M,
       (kb c ⟨k - 1, hk⟩).isSome = true) then k else kW c p.1)):=by
 refine ⟨fun p hp=>?_,?_,fun k p hn=>?_⟩
 · rcases QI c p.2.le with ⟨hle,_,hgap⟩
   exact ⟨(Z0 c _ p).mpr ⟨hle,hp,hgap⟩,by omega⟩
 · rcases QI c le_rfl with ⟨hle,_,hgap⟩
   exact ⟨(zf c _).mpr fun q hq=>hgap q hq q.2,hle⟩
 · rcases (Z0 c k p).mp hn with ⟨hkp,hps,hno⟩
   refine ⟨hkp,hps,?_⟩;split_ifs with hv;swap;· rfl
   rcases QI c p.2.le with ⟨hle,hpv,hgap⟩
   refine le_antisymm (by_contra fun h=>?_) (by_contra fun h=>?_)
   · rcases hpv with h0 | ⟨h1,h2⟩;· omega
     exact Bool.false_ne_true ((hno ⟨_,h1⟩ (by dsimp;omega) (by dsimp;omega)).symm.trans h2)
   · rcases hv with rfl | ⟨h1,h2⟩;· omega
     exact Bool.false_ne_true ((hgap ⟨_,h1⟩ (by dsimp;omega) (by dsimp;omega)).symm.trans h2)
private lemma j4 {M : TuringMachine} {S : ℕ} {c : kq M S} {k : ℕ}
   (hkl : k ≤ kH c) (hn : kv c k = none) : k = kH c:=by
 rcases QI c le_rfl with ⟨_,hv,_⟩
 rw[show kW c (kp M) = kH c from rfl] at hv
 rcases hv with h0 | ⟨h1,h2⟩;· omega
 by_contra hne
 exact Bool.false_ne_true (((zf c k).mp hn ⟨_,h1⟩ (by dsimp;omega)).symm.trans h2)
private def K9 {M : TuringMachine} {S : ℕ} (s : kq M S × ℕ) : Prop :=
 s.2 = 0 ∨ ∃ h : s.2 - 1 < kp M,(kb s.1 ⟨s.2 - 1,h⟩).isSome = true
private def k9 {M : TuringMachine} {S : ℕ} (s : kq M S × ℕ) : kq M S × ℕ :=
 match kv s.1 s.2 with
 | some p=>match kb s.1 p with | some x=>(x,0) | none=>s
 | none=>if k2 s.1 = s.1 then s else (k2 s.1,(kK s.1).1 + 1)
private def kR {M : TuringMachine} {S : ℕ} (s : kq M S × ℕ) : kq M S × ℕ :=
 if s.2 = 0 then
   if k2 s.1 = s.1 then s else (k2 s.1,kW (k2 s.1) (kK s.1).1)
 else if hk : s.2 - 1 < kp M then
   match kb s.1 ⟨s.2 - 1,hk⟩ with | some x=>(x,kH x) | none=>s
 else s
private lemma Ke {M : TuringMachine} {S : ℕ} (s : kq M S × ℕ) (hv : K9 s)
   (hne : ¬ (k2 s.1 = s.1 ∧ kv s.1 s.2 = none)) :
   K9 (k9 s) ∧ kR (k9 s) = s:=by
 rcases s with ⟨c,k⟩;unfold k9;dsimp only
 cases hn : kv c k with
 | some p =>
   rcases (kB c).2.2 k p hn with ⟨_,hps,hpr⟩
   rcases Option.isSome_iff_exists.mp hps with ⟨x,hx⟩
   rcases kE.1 c x p hx with ⟨hst,hxc,hcd⟩
   simp only[hx];refine ⟨.inl rfl,?_⟩;unfold kR;dsimp only
   rw[if_pos rfl,if_neg (hst ▸ hxc.symm),hst,hcd,hpr,if_pos (show k = 0 ∨ _ from hv)]
 | none =>
   have hns:k2 c ≠ c:=fun h=>hne ⟨h,hn⟩
   have hpr:=kE.2 c hns;simp only[hns,ite_false]
   refine ⟨.inr ⟨(kK c).2,by simp only[add_tsub_cancel_right,Fin.eta,hpr,
     Option.isSome_some]⟩,?_⟩
   simp only[kR,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,(kK c).2,dite_true,
     hpr,Prod.mk.injEq,true_and]
   refine (j4 (by_contra fun hgt=>?_) hn).symm
   rcases hv with rfl | ⟨hk1,hks⟩;· omega
   exact Bool.false_ne_true
     (((zf c _).mp (kB c).2.1.1 ⟨_,hk1⟩ (by dsimp;omega)).symm.trans hks)
private lemma j3 {M : TuringMachine} {S : ℕ} (R : kq M S) (hR : k2 R = R)
   (x : kq M S) (hxR : ∃ t, k2^[t] x = R)
   [DecidablePred fun y => ∃ t, k2^[t] y = x] :
   let N:=2 * ((univ.filter fun y => ∃ t, k2^[t] y = x).card - 1)
   k9^[N] (x,0) = (x,kH x) ∧
     (∀ t < N,¬ (k2 (k9^[t] (x,0)).1 = (k9^[t] (x,0)).1 ∧
       kv (k9^[t] (x,0)).1 (k9^[t] (x,0)).2 = none)) ∧
     (∀ y,k2 y = x → y ≠ x → ∃ u < N,k9^[u] (x,0) = (y,0)):=by
 classical
 let sub (v : kq M S):=univ.filter fun y=>∃ t,k2^[t] y = v
 let ok (s : kq M S × ℕ):=¬ (k2 s.1 = s.1 ∧ kv s.1 s.2 = none)
 have hself v : v ∈ sub v:=mem_filter.mpr ⟨mem_univ v,0,rfl⟩
 have hnc u y : (∃ t,k2^[t] u = R) → k2 y = u → y ≠ u → ∀ t,k2^[t] u ≠ y:=by
   rintro ⟨tu,htu⟩ hyu hyne t huy
   have hlp (m:ℕ):k2^[m * (t + 1)] u = u:=Nat.rec (by simp only[Nat.zero_eq,zero_mul,
     iterate_zero,id_eq]) (fun m ih=>by
     rw[show (m + 1) * (t + 1) = 1 + (t + m * (t + 1)) by rw[Nat.succ_mul];omega,
       iterate_add_apply,
       iterate_add_apply,ih,huy];exact hyu) m
   have hfx (d:ℕ):k2^[d] R = R :=
     Nat.rec rfl (fun _ ih=>by rw[iterate_succ_apply',ih,hR]) d
   have huR:u = R:=by
     rw[← hlp tu,show tu * (t + 1) = tu * t + tu from Nat.mul_succ tu t,iterate_add_apply,htu,hfx]
   exact hyne ((huy.symm.trans (huR ▸ hfx t)).trans huR.symm)
 have hcut {v z w y t1 t2} hvR (hzv : k2 z = v) hwv hwne (h1 : k2^[t1] y = z)
     (h2 : k2^[t2] y = w) (_ : t1 < t2) : False:=hnc v w hvR hwv hwne (t2 - t1 - 1) (by
   rw[← (by rw[iterate_succ_apply',h1,hzv] : k2^[t1 + 1] y = v),← iterate_add_apply,
     show t2 - t1 - 1 + (t1 + 1) = t2 by omega,h2])
 have heq : univ.filter (fun y=>∃ t,k2^[t] y = x) = sub x:=by
   dsimp only[sub];congr
 suffices ∀ sz v,(∃ t,k2^[t] v = R) → (sub v).card = sz → let N:=2 * (sz - 1)
     k9^[N] (v,0) = (v,kH v) ∧ (∀ t < N,ok (k9^[t] (v,0))) ∧
       (∀ y,k2 y = v → y ≠ v → ∃ u < N,k9^[u] (v,0) = (y,0)) by
   dsimp only;rw[heq];exact this _ x hxR rfl
 intro sz;induction sz using Nat.strong_induction_on with | h sz ih=>?_
 intro v hvR hsz
 let rem (k : ℕ):=univ.filter fun y =>
   ∃ p : Fin (kp M),k ≤ p.1 ∧ ∃ z,kb v p = some z ∧ y ∈ sub z
 have hwk (d : ℕ) : ∀ k,kp M - d ≤ k → k ≤ kH v → let K:=2 * (rem k).card
     k9^[K] (v,k) = (v,kH v) ∧ (∀ t < K,ok (k9^[t] (v,k))) ∧
       (∀ p w,k ≤ p.1 → kb v p = some w → ∃ u < K,k9^[u] (v,k) = (w,0)):=by
   induction d with
   | zero =>
     intro k _ _;have:=(kB v).2.1.2
     have e:rem k = ∅:=eq_empty_iff_forall_notMem.mpr fun _ h=>by
       rcases (mem_filter.mp h).2 with ⟨p,_,_⟩;have:=p.2;omega
     exact ⟨by rw[e,show k = kH v by omega];rfl,fun _ h=>by simp only[e,card_empty,
       mul_zero,not_lt_zero] at h,
       fun p _ _ _=>by have:=p.2;omega⟩
   | succ d ihd =>
     intro k _ hkl;cases hn : kv v k with
     | none =>
       have hno p w (hkp:k ≤ p.1) (h:kb v p = some w) : False:=by
         have:=(zf v k).mp hn p hkp;simp only[h,Option.isSome_some,Bool.true_eq_false] at this
       have e:rem k = ∅:=eq_empty_iff_forall_notMem.mpr fun _ h=>by
         rcases (mem_filter.mp h).2 with ⟨p,hkp,z,hpz,_⟩;exact hno p z hkp hpz
       exact ⟨by rw[e,j4 hkl hn];rfl,fun _ h=>by simp only[e,card_empty,mul_zero,
         not_lt_zero] at h,
         fun p w hkp hpw=>(hno p w hkp hpw).elim⟩
     | some p =>
       rcases (Z0 v k p).mp hn with ⟨hkp,hps,hmin⟩
       rcases Option.isSome_iff_exists.mp hps with ⟨z,hpz⟩
       rcases kE.1 v z p hpz with ⟨hzv,hzne,hzc⟩
       have:1 ≤ (sub z).card:=card_pos.mpr ⟨z,hself z⟩
       rcases ih _ (hsz ▸ card_lt_card ⟨fun y h=>let ⟨t,ht⟩:=(mem_filter.mp h).2
         mem_filter.mpr ⟨mem_univ y,t + 1,by rw[iterate_succ_apply',ht,hzv]⟩,
         fun h=>let ⟨t,ht⟩:=(mem_filter.mp (h (hself v))).2;hnc v z hvR hzv hzne t ht⟩) z
         (let ⟨t,ht⟩:=hvR;⟨t + 1,by rw[iterate_succ_apply,hzv,ht]⟩) rfl with ⟨hze,hzm,_⟩
       set Nz:=2 * ((sub z).card - 1)
       have hs1:k9 (v,k) = (z,0):=by simp only[k9,hn,hpz]
       have hseg:k9^[1 + (Nz + 1)] (v,k) = (v,p.1 + 1):=by
         rw[iterate_add_apply,iterate_add_apply,iterate_one,hs1,hze]
         simp only[k9,(kB z).2.1.1,hzv,hzne.symm,↓reduceIte,hzc]
       rcases ihd (p.1 + 1) (by have:=p.2;omega) (by_contra fun _=>Bool.false_ne_true
         (((QI v le_rfl).2.2 p (show kH v ≤ p.1 by omega) p.2).symm.trans hps))
         with ⟨hre,hrm,hrv⟩
       have hdj:Disjoint (sub z) (rem (p.1 + 1)):=disjoint_left.mpr fun y h1 h2=>by
         rcases (mem_filter.mp h1).2 with ⟨t1,ht1⟩
         rcases (mem_filter.mp h2).2 with ⟨q,hqp,w,hqw,hw⟩
         rcases (mem_filter.mp hw).2 with ⟨t2,ht2⟩
         rcases kE.1 v w q hqw with ⟨hwv,hwne,hwc⟩
         rcases lt_trichotomy t1 t2 with h | rfl | h
         · exact hcut hvR hzv hwv hwne ht1 ht2 h
         · cases ht1.symm.trans ht2;rw[← hzc,hwc] at hqp;omega
         · exact hcut hvR hwv hzv hzne ht2 ht1 h
       have hK:2 * (rem k).card = 2 * (rem (p.1 + 1)).card + (1 + (Nz + 1)):=by
         rw[show rem k = sub z ∪ rem (p.1 + 1) from ext fun y=>by
           simp only[rem,mem_union,mem_filter,mem_univ,true_and]
           refine ⟨fun ⟨q,hkq,w,hqw,hyw⟩=>?_,fun h =>
             h.elim (⟨p,hkp,z,hpz,·⟩) fun ⟨q,hq,r⟩=>⟨q,by omega,r⟩⟩
           rcases lt_trichotomy q.1 p.1 with h | h | h
           · have:=hmin q hkq h;simp only[hqw,Option.isSome_some,Bool.true_eq_false] at this
           · cases Fin.ext h;cases hpz.symm.trans hqw;exact .inl hyw
           · exact .inr ⟨q,h,w,hqw,hyw⟩,card_union_of_disjoint hdj];omega
       refine ⟨by rw[hK,iterate_add_apply,hseg];exact hre,fun t ht=>?_,
         fun q w hkq hqw=>?_⟩
       · rcases eq_or_ne t 0 with rfl | _;· exact fun h=>by simp only[iterate_zero,id_eq,hn,
           reduceCtorEq,and_false] at h
         by_cases h1 : t ≤ Nz
         · rw[show t = t - 1 + 1 by omega,iterate_add_apply,iterate_one,hs1]
           exact hzm _ (by omega)
         · rcases eq_or_ne t (Nz + 1) with rfl | _
           · rw[iterate_add_apply,iterate_one,hs1,hze]
             exact fun h=>hzne (h.1.symm.trans hzv)
           · rw[show t = t - (Nz + 2) + (1 + (Nz + 1)) by omega,iterate_add_apply,hseg]
             exact hrm _ (by change t < 2 * (rem k).card at ht;omega)
       · rcases lt_trichotomy q.1 p.1 with h | h | h
         · have:=hmin q hkq h;simp only[hqw,Option.isSome_some,Bool.true_eq_false] at this
         · cases Fin.ext h;cases hpz.symm.trans hqw;exact ⟨1,by omega,hs1⟩
         · rcases hrv q w h hqw with ⟨u,hu,he⟩
           exact ⟨u + (1 + (Nz + 1)),by change u < 2 * (rem (p.1 + 1)).card at hu;omega,
             by rw[iterate_add_apply,hseg,he]⟩
 rcases hwk (kp M) 0 (Nat.sub_self _).le (Nat.zero_le _) with ⟨hend,hmid,hvis⟩
 rw[show (rem 0).card = sz - 1 by
   rw[show rem 0 = (sub v).erase v from ext fun y=>by
     simp only[rem,sub,mem_erase,mem_filter,mem_univ,true_and,Nat.zero_le]
     refine ⟨fun ⟨p,z,hpz,t,htz⟩=>let ⟨hzv,hzne,_⟩:=kE.1 v z p hpz
       ⟨fun e=>hnc v z hvR hzv hzne t (e ▸ htz),t + 1,by rw[iterate_succ_apply',htz,hzv]⟩,
       fun ⟨hyv,t,htv⟩=>?_⟩
     rcases (Nat.rec (fun h=>absurd h hyv) (fun t ih h =>
       if e : k2^[t] y = v then ih e else ⟨t,e,h⟩) t htv :
       ∃ u,k2^[u] y ≠ v ∧ k2^[u + 1] y = v) with ⟨u,hne,heq⟩
     have hzv:k2 (k2^[u] y) = v:=(iterate_succ_apply' k2 u y).symm.trans heq
     exact ⟨_,_,hzv ▸ kE.2 _ (fun h=>hne (h.symm.trans hzv)),u,rfl⟩,
     card_erase_of_mem (hself v),hsz]] at hend hmid hvis
 exact ⟨hend,hmid,fun y hyv hne =>
   hvis _ y (Nat.zero_le _) (hyv ▸ kE.2 y fun h=>hne (h.symm.trans hyv))⟩
private lemma wc (M : TuringMachine) (S j b T : ℕ)
   (hno0 : ∀ q a, (M.trans q a).1.1 ≠ 0)
   (hrun : ((tmStep M)^[T]) (tmInitConfig M j) = K4 M b)
   (hhd : ∀ t ≤ T, (((tmStep M)^[t]) (tmInitConfig M j)).head ≤ S) :
   let cI : kq M S:=(⟨0, by omega⟩, ⟨0, by omega⟩, fun i => tmInitTape M j i.1)
   let cH : kq M S:=(⟨1,by omega⟩,⟨0,by omega⟩,fun i=>tmInitTape M b i.1)
   ∃ N : ℕ,1 ≤ N ∧ N ≤ 2 * (M.numStates + 2) * (S + 1) * (M.numSyms + 4) ^ (S + 1) ∧
     ((k9)^[N]) (cI,0) = (cH,kH cH) ∧
     (∀ t < N,¬ ((((k9)^[t]) (cI,0)).1.1.1 = 1 ∧
       kv (((k9)^[t]) (cI,0)).1 (((k9)^[t]) (cI,0)).2 = none)) ∧
     ((kR)^[N]) (cH,kH cH) = (cI,0) ∧
     (∀ t,1 ≤ t → t ≤ N → ¬ ((((kR)^[t]) (cH,kH cH)).1.1.1 = 1 ∧
       kv (((kR)^[t]) (cH,kH cH)).1
         (((kR)^[t]) (cH,kH cH)).2 = none)):=by
 classical
 have _:=hno0;intro cI cH
 have hproj : ∀ t (ht : t ≤ T),k2^[t] cI = (((tmStep M)^[t] (tmInitConfig M j)).state,
     ⟨((tmStep M)^[t] (tmInitConfig M j)).head,Nat.lt_succ_of_le (hhd t ht)⟩,
     fun i=>((tmStep M)^[t] (tmInitConfig M j)).tape i.1):=fun t=>by
   induction t with
   | zero=>exact fun _=>rfl
   | succ t ih =>
     intro ht;rw[iterate_succ_apply',ih (by omega)]
     have hs:(tmStep M)^[t + 1] _ = tmStep M ((tmStep M)^[t] (tmInitConfig M j)) :=
       iterate_succ_apply' ..
     have hsub:∀ (g:TMConfig M) (h0 : g.head < S + 1) (h1 : (tmStep M g).head < S + 1),
         k2 (g.state,⟨g.head,h0⟩,fun i=>g.tape i.1) =
         ((tmStep M g).state,⟨(tmStep M g).head,h1⟩,fun i=>(tmStep M g).tape i.1):=by
       intro g h0 h1;by_cases hq : g.state.1 = 1;· simp only[k2,hq,↓reduceIte,tmStep]
       simp only[tmStep,hq,ite_false] at h1 ⊢
       simp only[k2,hq,ite_false,h1,dite_true,Prod.mk.injEq,true_and];funext i
       rcases eq_or_ne i.1 g.head with hi | hi
       · cases Fin.ext (show i.1 = (⟨g.head,h0⟩ : Fin (S + 1)).1 from hi);simp only[update_self]
       · rw[update_of_ne (hi <| congrArg Fin.val ·),update_of_ne hi]
     simpa only [hs] using hsub _ _ (hs ▸ Nat.lt_succ_of_le (hhd (t + 1) ht))
 have hfx : k2 cH = cH:=by simp only[k2,↓reduceIte,Fin.mk_one,Fin.zero_eta,cH]
 rcases j3 cH hfx cH ⟨0,rfl⟩ with ⟨hHe,hHm,_⟩
 set subH : Finset (kq M S):=univ.filter fun y=>∃ t,k2^[t] y = cH
 set NH:=2 * (subH.card - 1)
 have hvis : ∀ d y,k2^[d] y = cH → ∃ t ≤ NH,k9^[t] (cH,0) = (y,0):=fun d=>by
   induction d with
   | zero=>rintro y rfl;exact ⟨0,Nat.zero_le _,rfl⟩
   | succ d ih =>
     intro y hy;rw[iterate_succ_apply] at hy
     by_cases hys : k2 y = y;· exact ih y (hys ▸ hy)
     rcases ih (k2 y) hy with ⟨t₁,ht₁,he₁⟩
     rcases j3 cH hfx (k2 y) ⟨d,hy⟩ with ⟨_,hzm,hzv⟩
     rcases hzv y rfl (Ne.symm hys) with ⟨u,_,heu⟩
     refine ⟨u + t₁,by_contra fun _=>hzm (NH - t₁) (by omega) ?_,
       by rw[iterate_add_apply,he₁,heu]⟩
     rw[← he₁,← iterate_add_apply,Nat.sub_add_cancel ht₁,hHe]
     exact ⟨hfx,(kB cH).2.1.1⟩
 rcases hvis T cI (by simp only[hproj T le_rfl,hrun,K4,Fin.mk_one,Fin.zero_eta,
   cH]) with ⟨t₀,ht₀,he₀⟩
 set N:=NH - t₀
 have hfwd : k9^[N] (cI,0) = (cH,kH cH):=by
   rw[← he₀,← iterate_add_apply,Nat.sub_add_cancel ht₀,hHe]
 have hN1 : 1 ≤ N:=by_contra fun _=>by
   have:=congrArg (·.1.1.1) (show k9^[0] (cI,0) = _ from (show N = 0 by omega) ▸ hfwd)
   simp only[Fin.zero_eta,iterate_zero,id_eq,Fin.coe_ofNat_eq_mod,Nat.zero_mod,zero_ne_one,cI,
     cH] at this
 have hhi : N ≤ 2 * (M.numStates + 2) * (S + 1) * (M.numSyms + 4) ^ (S + 1):=by
   linarith [show N ≤ 2 * subH.card by omega,
     show subH.card ≤ (M.numStates + 2) * (S + 1) * (M.numSyms + 4) ^ (S + 1) from
       (Finset.card_le_univ subH).trans (by simp only[Fintype.card_prod,Fintype.card_fin,
         Fintype.card_pi,prod_const,card_univ,mul_assoc,Std.le_refl])]
 have hne : ∀ t < N,¬ (k2 (k9^[t] (cI,0)).1 = (k9^[t] (cI,0)).1 ∧
     kv (k9^[t] (cI,0)).1 (k9^[t] (cI,0)).2 = none):=fun t ht=>by
   rw[← he₀,← iterate_add_apply];exact hHm (t + t₀) (by omega)
 have hav : ∀ t < N,¬ ((k9^[t] (cI,0)).1.1.1 = 1 ∧
     kv (k9^[t] (cI,0)).1 (k9^[t] (cI,0)).2 = none) :=
   fun t ht ⟨hq,hn⟩=>hne t ht ⟨by simp only[k2,hq,↓reduceIte],hn⟩
 have hvl : ∀ t ≤ N,K9 (k9^[t] (cI,0)):=fun t=>by
   induction t with
   | zero=>exact fun _=>.inl rfl
   | succ t ih=>exact fun ht=>iterate_succ_apply' k9 t _ ▸
       (Ke _ (ih (by omega)) (hne t (by omega))).1
 have hbw : ∀ t ≤ N,kR^[t] (cH,kH cH) = k9^[N - t] (cI,0):=fun t=>by
   induction t with
   | zero=>exact fun _=>hfwd.symm
   | succ t ih =>
     intro ht;rw[iterate_succ_apply',ih (by omega),
       show N - t = N - (t + 1) + 1 by omega,iterate_succ_apply']
     exact (Ke _ (hvl _ (by omega)) (hne _ (by omega))).2
 exact ⟨N,hN1,hhi,hfwd,hav,by simpa using hbw N le_rfl,
   fun t _ ht=>hbw t ht ▸ hav (N - t) (by omega)⟩
end
section
open Finset Function LiouvilleNumber Polynomial Real TapeMove
open Fin (eq_zero init init_snoc last lastCases snoc snoc_castSucc snoc_last succ val_ne_of_ne)
open Fintype (card equivFin)
open List (append_assoc foldl_append foldl_cons foldl_nil mem_append mem_product range_succ
 reverseRecOn)
open Nat (add_mul_mod_self_left add_sub_cancel cast_mul cast_pow div_add_mod div_div_eq_div_mul
 div_eq_zero_iff div_le_self div_lt_iff_lt_mul div_lt_of_lt_mul factorial find find_min find_min'
 find_spec floor_le floor_lt le_div_iff_mul_le le_floor_iff le_mul_of_pos_right lt_floor_add_one
 lt_succ_self lt_two_pow_self mod_eq_of_lt mod_lt mod_two_eq_zero_or_one mul_add_div mul_add_mod
 mul_le_mul_left mul_le_mul_right one_le_two_pow one_lt_two_pow pow_le_pow_left pow_le_pow_right
 pow_lt_pow_left size_le size_pos sub_le succ_ne_zero succ_pos testBit_eq_decide_div_mod_eq
 testBit_lt_two_pow testBit_succ testBit_zero zero_le)
private abbrev v1N := @Nat.rec fun _ => ℕ
private lemma Kx {a b} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := pow_le_pow_right (by omega) h
private lemma Wz {a b} (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) h
private inductive v1t (k : ℕ) | jmp (q : ℕ) | inc (r : Fin k) (q : ℕ) | dec (r : Fin k) (a b : ℕ)
private def wK {k} (cd : List (v1t k)) : ℕ × (Fin k → ℕ) → ℕ × (Fin k → ℕ)
 | (q, rs) => match cd[q]? with
  | none => (q, rs) | some (.jmp a) => (a, rs)
  | some (.inc r a) => (a, update rs r (rs r + 1))
  | some (.dec r a b) => if rs r = 0 then (b, rs) else (a, update rs r (rs r - 1))
private def Q1 (k n : ℕ) (r : Fin k) : ℕ := if r.1 = 0 then n else 0
private def wG {k} (m : Fin (2 ^ k)) (r : Fin k) : Fin (2 ^ k) := ⟨m.1 ^^^ 2 ^ r.1,
 Nat.xor_lt_two_pow m.2 (Wz r.2)⟩
private lemma jq {k} (m : Fin (2 ^ k)) (r : Fin k) (i) : (wG m r).1.testBit i = if i = r.1 then
 !m.1.testBit i else m.1.testBit i:=by
 by_cases h : i = r.1<;>simp[wG,Nat.testBit_xor,h,Ne.symm]
private def Kq : {k : ℕ} → (Fin k → ℕ) → ℕ → Fin (2 ^ k)
 | 0, _, _ => ⟨0, Nat.one_pos⟩
 | _ + 1, rs, j =>
  ⟨(if (rs 0).testBit j then 1 else 0) + 2 * (Kq (rs ∘ succ) j).1, by
   have:=(Kq (rs ∘ succ) j).2; rw [pow_succ']; split_ifs <;> omega⟩
private lemma q8 : ∀ {k} (rs : Fin k → ℕ) (j : ℕ) (r : Fin k), (Kq rs j).1.testBit r.1 = (rs
 r).testBit j
 | _ + 1, rs, j, r => r.cases (by cases h : (rs 0).testBit j <;> simp [Kq, h, testBit_zero]) fun
  i => by
  have e:=q8 (rs ∘ succ) j i; cases h:(rs 0).testBit j
  · simpa [Kq,h,testBit_succ] using e
  · simpa [Kq,h,testBit_succ,show (1 + 2 * (Kq (rs ∘ succ) j).1) / 2 = (Kq (rs ∘
     succ) j).1 by omega] using e
private lemma zu {k} {m : Fin (2 ^ k)} {rs : Fin k → ℕ} {j} (h : ∀ r : Fin k, m.1.testBit r.1 =
 (rs r).testBit j) : m = Kq rs j:=Fin.ext <| Nat.eq_of_testBit_eq fun i => if hi : i < k then
 (h ⟨i,hi⟩).trans (q8 ..).symm else by
  have l:=Kx (by omega:k ≤ i)
  simp only[testBit_lt_two_pow (m.2.trans_le l),testBit_lt_two_pow ((Kq rs j).2.trans_le l)]
private lemma jv {k} (rs rs' : Fin k → ℕ) (r : Fin k) (j) (hr : (rs' r).testBit j = !(rs
 r).testBit j) (ho : ∀ s, s ≠ r → (rs' s).testBit j = (rs s).testBit j) : wG (Kq rs j) r = Kq
 rs' j:=zu fun s => by
  rw[jq,q8];by_cases e : s = r<;>[simp only[e,↓reduceIte,hr];simp only[val_ne_of_ne e,
    ↓reduceIte,ho s e]]
private lemma jt (x : ℕ) : ∃ c, (∀ j < c, x.testBit j = true) ∧ x.testBit c = false ∧ 2 ^ c ≤ x +
 1 ∧ ∀ j, (x + 1).testBit j = if j ≤ c then !x.testBit j else x.testBit j:=by
 induction x using Nat.strong_induction_on with | h x ih =>
 rcases mod_two_eq_zero_or_one x with h | h
 · exact ⟨0,by simp,by simp[testBit_zero,h],by simp,fun j=>by
    cases j<;>simp[testBit_zero,testBit_succ,h,show (x + 1) % 2 = 1 by
     omega,show (x + 1) / 2 = x / 2 by
    omega]⟩
 · rcases ih (x / 2) (by omega) with ⟨c,h1,h0,hp,ha⟩
   exact ⟨c + 1,fun j hj=>by
    cases j<;>[simp only[testBit_zero,h,decide_true];simpa [testBit_succ] using h1 _ (by omega)],
    by simpa [testBit_succ] using h0,by rw[pow_succ'];omega,fun j=>by
    cases j<;>simp[testBit_zero,testBit_succ,h,ha,show (x + 1) % 2 = 0 by
     omega,show (x + 1) / 2 = x / 2 + 1 by omega]⟩
private inductive RPh (k : ℕ) (Q : Type)
 | ini | ret (q : Q) | dsp (q : Q) | inc (q : Q) (r : Fin k)
 | dec (a b : Q) (r : Fin k) | clr (q : Q) (r : Fin k) | hsc | hwr (b : Bool)
private noncomputable instance {k Q} [Fintype Q] : Fintype (RPh k Q) := Fintype.ofInjective (β :=
 Fin 8 × Option Q × Option Q × Option (Fin k)) (fun
  | .ini=>(0,none,none,none) | .hsc=>(1,none,none,none)
  | .hwr b=>(if b then 2 else 3,none,none,none)
  | .ret q=>(4,some q,none,none) | .dsp q=>(5,some q,none,none)
  | .inc q r=>(6,some q,none,some r) | .clr q r=>(7,some q,none,some r)
  | .dec a b r=>(0,some a,some b,some r))
  fun a b h=>by cases a<;>cases b<;>simp_all<;>split_ifs at h<;>simp_all
private def KB {k} (m : Fin (2 ^ k)) : Fin (2 ^ k + 4) := ⟨m.1 + 4, by omega⟩
private def wP {k} (a : Fin (2 ^ k + 4)) : Option (Fin (2 ^ k)) := if h : 4 ≤ a.1 then some ⟨a.1 -
 4,by omega⟩ else none
private def ws {k} (c : ℕ) (h : c < 4 := by omega) : Fin (2 ^ k + 4) := ⟨c, Nat.lt_add_left _ h⟩
private def Q5 (n q : ℕ) : Fin (n + 1) := ⟨min q n, by omega⟩
private def wD {k} (hk : 0 < k) (cd : List (v1t k)) : RPh k (Fin (cd.length + 1)) → Fin (2 ^ k +
 4) → Option (RPh k (Fin (cd.length + 1))) × Fin (2 ^ k + 4) × TapeMove
 | .ini, a => if a.1 = 1 then (some .ini, KB 0, .right) else if a.1 = 2 then (some .ini, KB ⟨1,
  one_lt_two_pow hk.ne'⟩, .right) else (some (.ret (Q5 _ 0)), 0, .left)
 | .ret q, a => if a.1 = 3 then (some (.dsp q), ws 3, .stay) else (some (.ret q), a, .left)
 | .dsp q, _ => match cd[q.1]? with
  | none => (some .hsc, ws 3, .right)
  | some (.jmp u) => (some (.dsp (Q5 _ u)), ws 3, .stay)
  | some (.inc r u) => (some (.inc (Q5 _ u) r), ws 3, .right)
  | some (.dec r a b) => (some (.dec (Q5 _ a) (Q5 _ b) r), ws 3, .right)
 | .inc q r, a => match wP a with
  | some m => let b:=m.1.testBit r.1
   (some (if b then .inc q r else .ret q),KB (wG m r),if b then .right else .left)
  | none=>(some (.ret q),KB (wG 0 r),.left)
 | .dec a b r,s=>match wP s with
  | some m=>let c:=m.1.testBit r.1
   (some (if c then .ret a else .dec a b r),KB (wG m r),if c then .left else .right)
  | none=>(some (.clr b r),0,.left)
 | .clr q r,a=>match wP a with
  | some m=>(some (.clr q r),KB (wG m r),.left) | none=>(some (.dsp q),ws 3,.stay)
 | .hsc,a=>match wP a with
  | some _=>(some .hsc,a,.right) | none=>(some (.hwr false),0,.left)
 | .hwr sn,a=>match wP a with
  | some m=>if m.1.testBit 0 then (some (.hwr true),ws 2,.left) else (some (.hwr sn),if sn
   then ws 1 else ws 0,.left)
  | none=>(none,ws 3,.stay)
private noncomputable def QN {k} (hk : 0 < k) (cd : List (v1t k)) : TuringMachine :=
 let ev':=equivFin (RPh k (Fin (cd.length + 1)))
 let enc : Option (RPh k (Fin (cd.length + 1))) →
  Fin (card (RPh k (Fin (cd.length + 1))) + 2)
  | some p=>⟨(ev' p).1 + 2,by omega⟩ | none=>⟨1,by omega⟩
 { numStates:=_,numSyms:=2 ^ k,trans:=fun q a=>if q.1 = 0 then (enc (some .ini),a,
  .right) else if h : 2 ≤ q.1 then
   let r:=wD hk cd (ev'.symm ⟨q.1 - 2,by have:=q.2;omega⟩) a;(enc r.1,r.2)
  else (enc none,a,.stay) }
private def wj {k} (L p : ℕ) (u v : Fin k → ℕ) : ℕ → Fin (2 ^ k + 4)
 | 0 => ws 3 | j + 1 => if j < L then KB (Kq (if j < p then v else u) j) else 0
private abbrev W9 {k} (L : ℕ) (u : Fin k → ℕ) := wj L 0 u u
private lemma jE {k} (L p : ℕ) (u v : Fin k → ℕ) (h : ∀ j, p ≤ j → j < L → ∀ s, (v s).testBit j =
 (u s).testBit j) : wj L p u v = W9 L v:=funext fun
 | 0=>rfl | j + 1=>by
  change (if j < L then _ else _) = if j < L then KB (Kq (if j < 0 then v else v) j) else 0
  rw[if_neg j.not_lt_zero];split_ifs with hj _
  exacts [rfl,congrArg KB (zu fun s=>(q8 ..).trans (h j (by omega) hj s).symm),rfl]
private lemma Zk {k L p} (hp : p < L) {rs rs' : Fin k → ℕ} {r : Fin k} (hr : (rs' r).testBit p =
 !(rs r).testBit p) (ho : ∀ s, s ≠ r → (rs' s).testBit p = (rs s).testBit p) : update (wj L p rs
 rs') (p + 1) (KB (wG (Kq rs p) r)) = wj L (p + 1) rs rs':=by
 rw[jv rs rs' r p hr ho];funext i;by_cases hi : i = p + 1
 · subst hi;simp only[update_self,wj,hp,↓reduceIte,lt_add_iff_pos_right,Order.lt_one_iff]
 · rw[update_of_ne hi];cases i with | zero=>rfl | succ j =>
    simp only[wj,show (j < p + 1) = (j < p) from propext ⟨by omega,by omega⟩]
private lemma v0z (M : TuringMachine) (o S : ℕ) (hS : o < 2 ^ S) : tmDecodePrefix (tmInitTape M o)
 S 1 = o:=by
 suffices ∀ m p,o / 2 ^ p < 2 ^ m → tmDecodePrefix (tmInitTape M o) m (p + 1) = o / 2 ^ p by
  simpa using this S 0 (by simpa)
 intro m;induction m with
 | zero=>intro p hp;simp only[tmDecodePrefix,Nat.lt_one_iff.mp hp]
 | succ m ih =>
  intro p hp;rw[tmDecodePrefix];by_cases hl : o < 2 ^ p
  · simp[tmInitTape,hl,div_eq_zero_iff.mpr (Or.inr hl)]
  · have hq:o / 2 ^ p / 2 = o / 2 ^ (p + 1):=by rw[div_div_eq_div_mul,pow_succ]
    have hr:=ih (p + 1) (hq ▸ div_lt_of_lt_mul (by rwa [← pow_succ']))
    rcases mod_two_eq_zero_or_one (o / 2 ^ p) with h | h <;>
     simp[tmInitTape,hl,testBit_eq_decide_div_mod_eq,h,hr]<;>omega
private def KX (M : TuringMachine) (a b : TMConfig M) (S : ℕ) : Prop := ∃ T, (tmStep M)^[T] a = b
 ∧ ∀ t ≤ T,(((tmStep M)^[t]) a).head ≤ S
private lemma WH {M a b c S} (h1 : KX M a b S) (h2 : KX M b c S) : KX M a c S :=
 let ⟨T1,e1,b1⟩:=h1;let ⟨T2,e2,b2⟩:=h2
 ⟨T2 + T1,by rw[iterate_add_apply,e1,e2],fun t _=>if h : t ≤ T1 then b1 t h else by
  rw[show t = t - T1 + T1 by omega,iterate_add_apply,e1];exact b2 _ (by omega)⟩
private lemma v0K {k} (hk : 0 < k) (cd : List (v1t k)) (n B S N) (hSB : B + 1 ≤ S) (hb' : ∀ t ≤
 N, ∀ r, (((wK cd)^[t]) (0, Q1 k n)).2 r < 2 ^ B) (hh : cd.length ≤ (((wK cd)^[N]) (0, Q1 k
 n)).1) :
  let M:=QN hk cd; let o:=(((wK cd)^[N]) (0, Q1 k n)).2 ⟨0, hk⟩
  ∃ T,((tmStep M)^[T]) (tmInitConfig M n) = K4 M o ∧ (∀ t ≤ T,(((tmStep M)^[t])
   (tmInitConfig M n)).head ≤ S) ∧ tmDecodePrefix (K4 M o).tape S 1 = o:=by
 intro M o;set Q:=Fin (cd.length + 1);set qF':=Q5 cd.length
 let c0:=tmInitConfig M n;let iT:=tmInitTape M;let r0:=Q1 k n
 obtain ⟨enc,hec⟩ : ∃ f : Option (RPh k Q) → Fin (M.numStates + 2),f = fun
  | some p=>⟨((equivFin (RPh k Q)) p).1 + 2,Nat.add_lt_add_right ((equivFin (RPh k Q)) p).2 2⟩
  | none=>⟨1,by omega⟩:=⟨_,rfl⟩
 have rfR {q hd tp} (h : hd ≤ S) : KX M ⟨q,hd,tp⟩ ⟨q,hd,tp⟩ S:=⟨0,rfl,fun t _=>by
  simpa [show t = 0 by omega] using h⟩
 have stR {p : RPh k Q} {op hd h' tp tp' c2} (h1 : hd ≤ S) (hr : KX M ⟨enc op,h',tp'⟩ c2 S)
  (he : let r:=wD hk cd p (tp hd);r.1 = op ∧ r.2.2.moveHead hd = h' ∧
   (update tp hd r.2.1 : ℕ → Fin (2 ^ k + 4)) = tp') : KX M ⟨enc (some p),hd,tp⟩ c2 S:=by
  have hs:tmStep M ⟨enc (some p),hd,tp⟩ = ⟨enc op,h',tp'⟩:=by
   unfold tmStep;rw[hec,if_neg (by dsimp;omega)];dsimp only[M,QN]
   rw[if_neg (succ_ne_zero _),dif_pos (le_add_self)];dsimp only[Q]
   simp only[add_sub_cancel,Fin.eta,Equiv.symm_apply_apply,he.1,he.2.1,he.2.2]
   cases op<;>rfl
  rcases hr with ⟨T,hT,hb⟩;exact WH ⟨1,hs,fun t _=>by
   rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl;exacts [h1,by
    simpa [hs] using hb 0 (zero_le _)]⟩ ⟨T,hT,hb⟩
 have dcS (m : Fin (2 ^ k)) : wP (KB m) = some m:=by simp only[wP,KB,le_add_iff_nonneg_left,
   _root_.zero_le,↓reduceDIte,add_tsub_cancel_right,Fin.eta]
 let prT (L) (rs : Fin k → ℕ) (v p i : ℕ) :=
  if 1 ≤ i ∧ i ≤ p then W9 L rs i else iT v i
 have prE (L) (rs : Fin k → ℕ) (v) (hv : v < 2 ^ L) : prT L rs v L = W9 L rs:=funext fun i=>by
  cases i with | zero=>rfl | succ j =>
   by_cases hj : j < L;· exact if_pos ⟨by omega,by omega⟩
   simp only[prT,iT,show ¬ (1 ≤ j + 1 ∧ j + 1 ≤ L) by
    omega,wj,hj,ite_false,tmInitTape,hv.trans_le (Kx (show L ≤ j by omega)),
     ite_true];rfl
 have hrt (q : Q) (L) (rs : Fin k → ℕ) : ∀ h ≤ L,L ≤ B → KX M ⟨enc (some (.ret q)),h,W9 L rs⟩
  ⟨enc (some (.dsp q)),0,W9 L rs⟩ S:=by
  intro h;induction h with
  | zero=>intro _ _;exact stR (by omega) (rfR (by omega)) ⟨rfl,rfl,update_eq_self ..⟩
  | succ h ih =>
   intro _ _;have hl:h < L:=by omega
   exact stR (by omega) (ih hl.le ‹_›) (by simp[wD,wj,hl,KB,moveHead])
 have hin : ∃ L ≤ B,(∀ r,r0 r < 2 ^ L) ∧ KX M c0 ⟨enc (some (.dsp (qF' 0))),0,W9 L r0⟩ S :=
  by
  set L:=n.size
  have hL:L ≤ B:=size_le.mpr (by simpa [r0,Q1] using hb' 0 (zero_le N) ⟨0,hk⟩)
  have hs:tmStep M c0 = ⟨enc (some .ini),1,prT L r0 n 0⟩:=by
   dsimp[tmStep,c0,tmInitConfig,iT,M,QN,moveHead];rw[hec,update_eq_self]
   exact congrArg _ (funext fun _=>(if_neg (by omega)).symm)
  have s0:KX M c0 _ S:=⟨1,hs,fun t _=>by
   rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl<;>[exact zero_le S;(simp[hs];omega)]⟩
  have hsw:∀ p ≤ L,KX M ⟨enc (some .ini),1,prT L r0 n 0⟩ ⟨enc (some .ini),p + 1,prT L r0
   n p⟩ S:=by
   intro p;induction p with
   | zero=>intro _;exact rfR (by omega)
   | succ p ih =>
    intro hp;refine WH (ih (by omega)) (stR (by omega) (rfR (by omega)) ?_)
    have hng:¬ n < 2 ^ p:=fun h=>by have:=size_le.mpr h;omega
    have hcl:(if n.testBit p then (⟨1,one_lt_two_pow hk.ne'⟩:Fin (2 ^ k)) else 0) = Kq r0
     p:=zu fun r=>by
     cases hr : r.1<;>cases hb : n.testBit p<;>simp[r0,Q1,hr,hb,testBit_succ]
    have hup:update (prT L r0 n p) (p + 1) (KB (Kq r0 p)) = prT L r0 n (p + 1):=funext
     fun i=>if hi : i = p + 1 then by subst hi;simp[prT,wj,show p < L by omega]
     else (update_of_ne hi ..).trans (if_congr ⟨by omega,by omega⟩ rfl rfl)
    have hc:prT L r0 n p (p + 1) = iT n (p + 1):=if_neg (by omega)
    cases hb : n.testBit p<;>simp[wD,hc,iT,tmInitTape,hng,hb,moveHead,← hup,← hcl]
  exact ⟨L,hL,fun _=>by
   unfold r0 Q1;split_ifs<;>[exact n.lt_size_self;positivity],WH (WH s0 (prE L r0 n
    n.lt_size_self ▸ hsw L le_rfl))
   (stR (by omega) (hrt _ L _ L le_rfl hL) (by simp[wD,wj,qF',moveHead]))⟩
 have rSw (ph) (r : Fin k) (L) (u : Fin k → ℕ) (w c) (_ : c ≤ L) (_ : L ≤ B) (hp : ∀ p < c,wD hk
  cd ph (KB (Kq u p)) = (some ph,KB (wG (Kq u p) r),.right) ∧ w.testBit p = !(u
  r).testBit p) : KX M ⟨enc (some ph),1,wj L 0 u (update u r w)⟩ ⟨enc (some ph),c + 1,wj L
  c u (update u r w)⟩ S:=by
  suffices ∀ p ≤ c,KX M ⟨enc (some ph),1,wj L 0 u (update u r w)⟩ ⟨enc (some ph),p + 1,wj
   L p u (update u r w)⟩ S from this c le_rfl
  intro p;induction p with
  | zero=>intro _;exact rfR (by omega)
  | succ p ih =>
   intro _;rcases hp p (by omega) with ⟨ht,hb⟩;have pL:p < L:=by omega
   exact WH (ih (by omega)) (stR (by omega) (rfR (by omega)) (by
    simp[wj,pL,ht,moveHead,Zk (rs':=update u r w) (r:=r) pL (by simpa using hb) fun
     s h=>by simp only[ne_eq,h,not_false_eq_true,update_of_ne]]))
 have r0e (L) (u v : Fin k → ℕ) : wj L 0 u v = W9 L u:=funext fun | 0=>rfl | _ + 1=>rfl
 have rFl (ph q) (r : Fin k) (L) (u : Fin k → ℕ) (w c) (hl : c < L) (hL : L ≤ B) (ha : ∀ j,
  w.testBit j = if j ≤ c then !(u r).testBit j else (u r).testBit j) (hs : ∀ p < c,wD hk cd ph
  (KB (Kq u p)) = (some ph,KB (wG (Kq u p) r),.right)) (hc : wD hk cd ph (KB (Kq
  u c)) = (some (.ret q),KB (wG (Kq u c) r),.left)) : KX M ⟨enc (some ph),1,W9 L u⟩
  ⟨enc (some (.dsp q)),0,W9 L (update u r w)⟩ S:=r0e L u (update u r w) ▸ WH (rSw ph r L u
  w c hl.le hL fun p hp=>⟨hs p hp,by simp only[ha p,hp.le,
    ↓reduceIte]⟩) (stR (by omega) (hrt q L _ c hl.le
  hL) (by
  simp[wj,hl,hc,moveHead,(Zk (rs':=update u r w) (r:=r) hl (by simp[ha c]) fun s h
  =>by simp only[ne_eq,h,not_false_eq_true,
     update_of_ne]).trans (jE L (c + 1) u _ fun j _ _ s=>by
   by_cases e : s = r<;>simp[e,ha j,show ¬ j ≤ c by omega])]))
 have hic (q : Q) (r : Fin k) (L) (rs : Fin k → ℕ) (hL : L ≤ B) (hrs : ∀ s,rs s < 2 ^ L) (hlt : rs
  r + 1 < 2 ^ B) : ∃ L' ≤ B,(∀ s,update rs r (rs r + 1) s < 2 ^ L') ∧ KX M ⟨enc (some (.inc q
  r)),1,W9 L rs⟩ ⟨enc (some (.dsp q)),0,W9 L' (update rs r (rs r + 1))⟩ S:=by
  set v:=update rs r (rs r + 1);rcases jt (rs r) with ⟨c,h1s,h0c,hpw,ha⟩
  have hcL:c ≤ L:=not_lt.mp fun h=>by simpa [testBit_lt_two_pow (hrs r)] using h1s L h
  have hcB:c < B:=not_le.mp fun h=>(hpw.trans' (Kx h)).not_gt hlt
  rcases hcL.lt_or_eq with hl | rfl
  · exact ⟨L,hL,fun s=>if e : s = r then by
     subst e;simp only[v,update_self];by_contra
     simp only[show rs s = 2 ^ L - 1 by have := hrs s;omega,Nat.testBit_two_pow_sub_one,hl,
       decide_true,Bool.true_eq_false] at h0c
     else by simpa [v,e] using hrs s,rFl _ q r L rs _ c hl hL ha
      (fun p hp=>by simp only[wD,dcS,q8,h1s p hp,↓reduceIte])
      (by simp only[wD,dcS,q8,h0c,Bool.false_eq_true,↓reduceIte])⟩
  · have hup:update (W9 c v) (c + 1) (KB (wG 0 r)) = W9 (c + 1) v:=funext fun i =>
     if hi : i = c + 1 then by
      subst hi;rw[update_self,show wG (0 : Fin (2 ^ k)) r = Kq v c from zu fun s=>by
       rw[jq];by_cases e : s = r<;>[simp[e,v,ha c,h0c];simp[val_ne_of_ne e,v,e,
        testBit_lt_two_pow (hrs s)]]]
      simp only[wj,lt_add_iff_pos_right,Order.lt_one_iff,↓reduceIte,not_lt_zero]
     else (update_of_ne hi ..).trans (by cases i<;>[rfl;exact if_congr (by omega) rfl rfl])
    exact ⟨c + 1,hcB,fun s=>by
     rw[pow_succ'];have:=hrs s;have:=hrs r;have:=@one_le_two_pow c
     by_cases e : s = r<;>simp[v,e]<;>omega,
     r0e c rs v ▸ WH (jE c c rs v (by omega) ▸ rSw (.inc q r) r c rs _ c le_rfl hL fun p hp
     =>⟨by simp only[wD,dcS,q8,h1s p hp,↓reduceIte],by simp only[ha p,hp.le,
        ↓reduceIte]⟩) (stR (by omega) (hrt q
      (c + 1) v c c.le_succ hcB) (by simp[wD,wj,wP,moveHead,hup]))⟩
 have hdc' (qP qZ : Q) (r : Fin k) (L) (rs : Fin k → ℕ) (hL : L ≤ B) (hrs : ∀ s,rs s < 2 ^ L) :
  KX M ⟨enc (some (.dec qP qZ r)),1,W9 L rs⟩ ⟨enc (some (.dsp (if rs r = 0 then qZ else
  qP))),0,W9 L (if rs r = 0 then rs else update rs r (rs r - 1))⟩ S:=by
  by_cases hz : rs r = 0
  · simp only[hz,ite_true];set v:=update rs r (2 ^ L - 1)
    have hcl:∀ p ≤ L,KX M ⟨enc (some (.clr qZ r)),p,wj L p rs v⟩ ⟨enc (some (.dsp qZ)),0,
     W9 L rs⟩ S:=by
     intro p;induction p with
     | zero =>
      intro _;rw[r0e];exact stR (by omega) (rfR (by omega)) ⟨rfl,rfl,update_eq_self ..⟩
     | succ p ih =>
      intro _;have pL:p < L:=by omega
      refine stR (by omega) (ih pL.le) (by
       have e:=Zk (L:=L) (rs:=rs) (rs':=v) (r:=r) pL (by simp only[update_self,
         Nat.testBit_two_pow_sub_one,pL,decide_true,hz,Nat.zero_testBit,Bool.not_false,v]) fun s h
       =>by simp only[ne_eq,h,not_false_eq_true,update_of_ne,v]
       have h:wj L p rs v (p + 1) = KB (Kq rs p) :=
        (if_pos pL).trans (by rw[if_neg p.lt_irrefl])
       simp only[wD,show wj L (p + 1) rs v (p + 1) = _ from if_pos pL,p.lt_succ_self,
        ite_true,dcS,moveHead,true_and,← e,update_idem,jv v rs r p (by simp only[hz,
          Nat.zero_testBit,update_self,Nat.testBit_two_pow_sub_one,pL,decide_true,Bool.not_true,v])
        fun s h=>by simp[v,h],← h];exact ⟨rfl,update_eq_self ..⟩)
    exact r0e L rs v ▸ WH (rSw (.dec qP qZ r) r L rs _ L le_rfl hL fun p hp=>⟨by
     simp[wD,dcS,q8,hz],by simp[hp,hz]⟩) (stR (by omega) (hcl L le_rfl)
      ⟨by simp[wD,wj,wP],by simp[wD,wj,wP,moveHead],
       update_eq_self_iff.mpr (by simp[wD,wj,wP])⟩)
  · simp only[hz,ite_false];rcases jt (rs r - 1) with ⟨c,h1s,h0c,_,ha⟩
    rw[show rs r - 1 + 1 = rs r by omega] at ha
    have hrc:(rs r).testBit c = true:=by simp only[ha c,Std.le_refl,↓reduceIte,h0c,Bool.not_false]
    refine rFl _ qP r L rs _ c (not_le.mp fun h=>by
     simp only[testBit_lt_two_pow ((hrs r).trans_le (Kx h)),Bool.false_eq_true] at hrc) hL
     (fun j=>by rw[ha j];split_ifs<;>simp) (fun j hj=>by
      simp only[wD,dcS,q8,show (rs r).testBit j = false by simp[ha j,hj.le,h1s j hj],
        Bool.false_eq_true,↓reduceIte])
     (by simp only[wD,dcS,q8,hrc,↓reduceIte])
 have hcq (q : ℕ) : cd[(qF' q).1]? = cd[q]?:=by
  dsimp[qF',Q5];by_cases h : q < cd.length<;>[rw[min_eq_left h.le];simp only[not_lt.mp h,
    inf_of_le_right,lt_self_iff_false,not_false_eq_true,getElem?_neg,not_lt]]
 have hsm' : ∀ t ≤ N,∃ L ≤ B,(∀ r,(((wK cd)^[t]) (0,r0)).2 r < 2 ^ L) ∧ KX M c0 ⟨enc (some
  (.dsp (qF' (((wK cd)^[t]) (0,r0)).1))),0,W9 L (((wK cd)^[t]) (0,r0)).2⟩ S:=by
  intro t;induction t with
  | zero=>intro _;exact hin
  | succ t ih =>
   intro ht;rcases ih (by omega) with ⟨L,hL,hrs,hr⟩;rw[iterate_succ_apply']
   rcases hs : ((wK cd)^[t]) (0,r0) with ⟨q,rs⟩;simp only[hs] at hrs hr
   have hn:=hb' (t + 1) ht;rw[iterate_succ_apply',hs] at hn;cases hp:cd[q]? with
   | none=>exact ⟨L,hL,by simpa [wK,hp] using hrs,by simpa [wK,hp] using hr⟩
   | some op=>cases op with
    | jmp nx=>exact ⟨L,hL,by
     simpa [wK,hp] using hrs,WH hr (stR (by omega) (rfR (by omega)) (by
      simp only[wD,hcq,hp,wK,moveHead,update_eq_self_iff,wj,and_self,qF']))⟩
    | inc r nx =>
     rcases hic (qF' nx) r L rs hL hrs (by simpa [wK,hp] using hn r) with ⟨L',a,b,c⟩
     simp only[wK,hp];exact ⟨L',a,b,WH hr (stR (by omega) c (by
      simp only[wD,hcq,hp,moveHead,zero_add,update_eq_self_iff,wj,and_self,qF']))⟩
    | dec r a b =>
     refine ⟨L,hL,fun s=>?_,WH hr (stR (by omega) (by
      by_cases z : rs r = 0<;>simpa [wK,hp,z] using hdc' (qF' a) (qF' b) r L rs hL hrs)
      (by simp only[wD,hcq,hp,moveHead,zero_add,update_eq_self_iff,wj,and_self,qF']))⟩
     simp only[wK,hp];split_ifs;· exact hrs s
     simp only[update_apply];split_ifs<;>[exact (sub_le ..).trans_lt (hrs _);exact hrs s]
 rcases hsm' N le_rfl with ⟨L,hL,hrs,hrN⟩;set rf:=(((wK cd)^[N]) (0,r0)).2
 have hsc' : ∀ p ≤ L,KX M ⟨enc (some .hsc),1,W9 L rf⟩ ⟨enc (some .hsc),p + 1,W9 L rf⟩ S :=
  by
  intro p;induction p with
  | zero=>intro _;exact rfR (by omega)
  | succ p ih =>
   intro _;have hl:p < L:=by omega
   exact WH (ih hl.le) (stR (by omega) (rfR (by omega)) (by
    simp only[wD,wj,hl,↓reduceIte,not_lt_zero,dcS,moveHead,update_eq_self_iff,and_self]))
 have hhwr : ∀ m ≤ L,KX M ⟨enc (some (.hwr (decide (2 ^ m ≤ o)))),m,prT L rf o m⟩ ⟨enc none,
  0,iT o⟩ S:=by
  intro m;induction m with
  | zero =>
   intro _;rw[show prT L rf o 0 = iT o from funext fun _=>if_neg (by omega)]
   exact stR (by omega) (rfR (by omega)) ⟨rfl,rfl,update_eq_self ..⟩
  | succ m ih =>
   intro _;refine stR (by omega) (ih (by omega)) ?_
   have hup:update (prT L rf o (m + 1)) (m + 1) (iT o (m + 1)) = prT L rf o m:=funext fun i
   =>if hi : i = m + 1 then hi ▸ (update_self ..).trans (if_neg (by omega)).symm else
    (update_of_ne hi ..).trans (if_congr (by omega) rfl rfl)
   simp only[wD,show prT L rf o (m + 1) (m + 1) = KB (Kq rf m) by
    simp only[le_add_iff_nonneg_left,_root_.zero_le,Std.le_refl,and_self,↓reduceIte,wj,
      show m < L by omega,not_lt_zero,prT],dcS,q8 rf m ⟨0,hk⟩,
    show (rf ⟨0,hk⟩).testBit m = o.testBit m from rfl,moveHead]
   cases hb : o.testBit m
   · by_cases hg : 2 ^ (m + 1) ≤ o
     · have h0:=(Kx m.le_succ).trans hg;refine ⟨by simp only[Bool.false_eq_true,↓reduceIte,hg,
         decide_true,h0],rfl,hup ▸ congrArg _
        (Fin.ext (by simp only[Bool.false_eq_true,↓reduceIte,hg,decide_true,ws,Fin.mk_one,
          Fin.coe_ofNat_eq_mod,Nat.one_mod,tmInitTape,not_lt.mpr h0,hb,iT]))⟩
     · have hl:o < 2 ^ m:=not_le.mp fun h0=>by
        have:=div_lt_of_lt_mul (show o < 2 ^ m * 2 by rw[← pow_succ];omega)
        have:=Nat.div_pos h0 (Nat.pow_pos (by omega))
        simp only[testBit_eq_decide_div_mod_eq,show o / 2 ^ m = 1 by omega,Nat.mod_succ,decide_true,
          Bool.true_eq_false] at hb
       refine ⟨by simp only[Bool.false_eq_true,↓reduceIte,hg,decide_false,
         hl.not_ge],rfl,hup ▸ congrArg _
        (Fin.ext (by simp[hg,ws,iT,tmInitTape,hl]))⟩
   · have h0:2 ^ m ≤ o:=not_lt.mp fun h=>by simp only[testBit_lt_two_pow h,
       Bool.false_eq_true] at hb
     refine ⟨by simp only[↓reduceIte,h0,decide_true],rfl,hup ▸ congrArg _
      (Fin.ext (by simp only[↓reduceIte,ws,tmInitTape,not_lt.mpr h0,hb,iT]))⟩
 have hnN : cd[(qF' (((wK cd)^[N]) (0,r0)).1).1]? = none:=by simp only[hcq,not_lt,hh,getElem?_neg,
   r0]
 rcases WH hrN (stR (by omega) (WH (hsc' L le_rfl) (stR (by omega) (hhwr L le_rfl) (by
  rw[decide_eq_false (hrs ⟨0,hk⟩).not_ge,prE L rf o (hrs ⟨0,hk⟩)];simp[wD,wj,wP,
   moveHead]))) (by simp[wD,hnN,moveHead,wj])) with ⟨T,hT,hhd⟩
 rw[hec] at hT;exact ⟨T,hT,hhd,v0z M o S ((hrs ⟨0,hk⟩).trans_le (Kx (by omega)))⟩
private inductive v1H | nop | inc (r : ℕ) | dec (r : ℕ) | seq (p q : v1H) | lp (r : ℕ) (b : v1H)
private def Qy : v1H → ℕ
 | .nop => 1 | .inc r | .dec r => r + 1
 | .seq p q => max (Qy p) (Qy q) | .lp r b => max (r + 1) (Qy b)
private def WG (k : ℕ) : v1H → ℕ → List (v1t k)
 | .nop, _ => [] | .inc r, p => if h : r < k then [.inc ⟨r, h⟩ (p + 1)] else []
 | .dec r, p => if h : r < k then [.dec ⟨r, h⟩ (p + 1) (p + 1)] else []
 | .seq a b, p => let c:=WG k a p; c ++ WG k b (p + c.length)
 | .lp r b,p=>if h : r < k then
  let c:=WG k b (p + 1);.dec ⟨r,h⟩ (p + 1) (p + 2 + c.length) :: (c ++ [.jmp p]) else []
private def Q7 {k} (B : ℕ) (cd : List (v1t k)) (a b : ℕ) (u v : ℕ → ℕ) : Prop := ∃ T, ((wK
 cd)^[T]) (a,fun i=>u i.1) = (b,fun i=>v i.1) ∧ ∀ t ≤ T,∀ i,(((wK cd)^[t]) (a,fun i=>u
 i.1)).2 i < 2 ^ B
private lemma zo {k B} {cd : List (v1t k)} {a b c u v w} : Q7 B cd a b u v → Q7 B cd b c v
 w → Q7 B cd a c u w
 | ⟨T1, e1, b1⟩, ⟨T2, e2, b2⟩ => ⟨T2 + T1, by rw [iterate_add_apply, e1, e2], fun t _ i =>
  if h : t ≤ T1 then b1 t h i else by
   rw [show t = t - T1 + T1 by omega, iterate_add_apply, e1]; exact b2 _ (by omega) i⟩
private lemma QR {k B} {cd : List (v1t k)} {a b} {u v : ℕ → ℕ} (e : wK cd (a, fun i => u i.1)
 = (b, fun i => v i.1)) (b1 : ∀ i : Fin k, u i.1 < 2 ^ B) (b2 : ∀ i : Fin k, v i.1 < 2 ^ B) : Q7
 B cd a b u v:=⟨1, e, fun t _ i => by
 rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl<;>[exact b1 i;simpa [e] using b2 i]⟩
private lemma Zi {k B} {w : ℕ → ℕ} (hw : ∀ i : Fin k, w i.1 < 2 ^ B) (r c) (hc : c < 2 ^ B) (i :
 Fin k) : update w r c i.1 < 2 ^ B:=by rw [update_apply]; split_ifs <;> [exact hc; exact hw i]
private lemma Ze {k r} (w : ℕ → ℕ) (h : r < k) (c) : update (fun i : Fin k => w i.1) ⟨r, h⟩ c =
 fun i => update w r c i.1:=funext fun _ => by simp only[update_apply,Fin.ext_iff]
private lemma v03 {α} (l : List α) (x : α) (r : List α) : (l ++ x :: r)[l.length]? = some x := by
 simp
private def WE (B : ℕ) (p : v1H) (u v : ℕ → ℕ) : Prop := ∀ {k}, Qy p ≤ k → ∀ l r : List (v1t
 k),(∀ i : Fin k,u i.1 < 2 ^ B) → Q7 B (l ++ WG k p l.length ++ r) l.length (l.length +
 (WG k p l.length).length) u v
private lemma q9 {B p} {u v u' v' : ℕ → ℕ} (h : WE B p u v) (e1 : u = u') (e2 : v = v') : WE
 B p u' v':=e1 ▸ e2 ▸ h
private lemma QS {B} (r) (u : ℕ → ℕ) (hl : u r + 1 < 2 ^ B) : WE B (.inc r) u (update u r (u r
 + 1)):=fun {k} h l _ hb => by
 have hk : r < k:=h;simp only[WG,hk,dite_true,append_assoc,List.singleton_append,
  List.length_singleton]
 exact QR (by simp[wK,Ze]) hb (Zi hb r _ hl)
private lemma v1f {B} (r) (u : ℕ → ℕ) : WE B (.dec r) u (update u r (u r - 1)) := fun {k} h l _
 hb=>by
  have hk:r < k:=h;simp only[WG,hk,dite_true,append_assoc,List.singleton_append,
   List.length_singleton]
  refine QR (by
   simp only[wK,v03];split_ifs with z;exacts [congrArg _ (funext fun i=>by
   rw[update_apply];split_ifs with e<;>[simp only[e,z,zero_tsub];rfl]),by rw[Ze]])
   hb (Zi hb r _ ((sub_le ..).trans_lt (hb ⟨r,hk⟩)))
private lemma Wy {B p q u v w} (h1 : WE B p u v) (h2 : WE B q v w) : WE B (.seq p q) u w :=
 fun {k} hk l t hb=>by
 have r1:=h1 ((le_max_left ..).trans hk) l (WG k q (l.length + (WG k p l.length).length) ++
  t) hb
 have r2:=h2 ((le_max_right ..).trans hk) (l ++ WG _ p l.length) t fun i=>by
  rcases r1 with ⟨T,e,b⟩;have:=b T le_rfl i;rwa [e] at this
 simpa [WG,append_assoc,add_assoc] using zo (by simpa [append_assoc] using r1) (by
  simpa [append_assoc,add_assoc] using r2)
private lemma zs {B r b} (sq : ℕ → ℕ → ℕ) (N : ℕ) (he : sq N r = 0) (hp : ∀ t < N, 0 < sq t r)
 (hs : ∀ t < N, WE B b (update (sq t) r (sq t r - 1)) (sq (t + 1))) : WE B (.lp r b) (sq 0) (sq
 N):=fun {k} hk l tl hb0 => by
 have hr : r < k:=(le_max_left ..).trans hk;set cb:=WG k b (l.length + 1)
 set d : v1t k:=.dec ⟨r,hr⟩ (l.length + 1) (l.length + 2 + cb.length)
 set cd:=l ++ d :: (cb ++ [.jmp l.length]) ++ tl
 have h0 : cd[l.length]? = some d:=by simp[cd]
 have hj : cd[l.length + 1 + cb.length]? = some (.jmp l.length):=by
  rw[show l.length + 1 + cb.length = (l ++ [d] ++ cb).length by simp;omega]
  simp[cd,append_assoc]
 suffices ∀ m ≤ N,(∀ i : Fin k,sq (N - m) i.1 < 2 ^ B) → Q7 B cd l.length (l.length + 2 +
  cb.length) (sq (N - m)) (sq N) by
  simpa [WG,hr,cb,d,cd,show l.length + (cb.length + 1 + 1) = l.length + 2 + cb.length by
   omega] using this N le_rfl (by simpa using hb0)
 intro m;induction m with
 | zero=>intro _ hb;exact QR (by simp only[wK,h0,tsub_zero,he,↓reduceIte,d]) hb hb
 | succ m ih =>
  intro hm hb;set t:=N - (m + 1);have ht:t < N:=by omega
  have hbu:=Zi hb r (sq t r - 1) ((sub_le ..).trans_lt (hb ⟨r,hr⟩))
  have rb:Q7 B cd (l.length + 1) (l.length + 1 + cb.length) (update (sq t) r (sq t r - 1))
   (sq (t + 1)):=by
   simpa [cd,cb,append_assoc] using hs t ht ((le_max_right ..).trans hk) (l ++ [d]) (.jmp
    l.length :: tl) hbu
  have hb1 (i:Fin k) : sq (t + 1) i.1 < 2 ^ B:=by
   rcases rb with ⟨T,e,b⟩;simpa [e] using b T le_rfl i
  rw[show t + 1 = N - m by omega] at rb hb1
  exact zo (QR (by simp only[wK,h0,(hp t ht).ne',↓reduceIte,Ze,d]) hb hbu) (zo rb (zo (QR
   (by simp only[wK,hj]) hb1 hb1) (ih (by omega) hb1)))
private lemma Zn {B} (r) (v : ℕ → ℕ) : WE B (.lp r .nop) v (update v r 0) := q9 (zs (r :=
 r) (b:=.nop) (fun t=>update v r (v r - t)) (v r) (by simp) (fun _ _=>by simp;omega) fun _ _
 {_} _ _ _ hb=>⟨0,Prod.ext rfl (funext fun i=>by
 simp only[iterate_zero_apply,update_self,update_apply];split_ifs<;>omega),fun t _ i=>by
  simpa [show t = 0 by omega] using hb i⟩) (by simp only[tsub_zero,
    update_eq_self]) (by simp only[tsub_self])
private lemma Zc {B s d} (ne : s ≠ d) (v : ℕ → ℕ) (hl : v d + v s < 2 ^ B) : WE B (.lp s (.inc
 d)) v (update (update v s 0) d (v d + v s)) :=
 let sq t:=update (update v s (v s - t)) d (v d + t)
 q9 (zs (r:=s) sq (v s) (by simp[sq,ne]) (fun _ _=>by simp[sq,ne];omega) fun _ _ =>
  q9 (QS d _ (by simp[sq,ne.symm];omega)) rfl (funext fun _=>by
  simp only[sq,update_apply];split_ifs<;>omega)) (funext fun _=>by
   simp only[sq,update_apply];split_ifs<;>subst_vars<;>omega) (by simp only[tsub_self,sq])
private inductive v1Q : ℕ → Type
 | zro {a} : v1Q a | prj {a} (i : Fin a) : v1Q a
 | suc {a} (u : v1Q a) : v1Q a | prd {a} (u : v1Q a) : v1Q a
 | itr {a} (z c : v1Q a) (s : v1Q (a + 2)) : v1Q a
private def Kn : {a : ℕ} → v1Q a → (Fin a → ℕ) → ℕ
 | _, .zro, _ => 0 | _, .prj i, x => x i
 | _, .suc u, x => Kn u x + 1 | _, .prd u, x => Kn u x - 1
 | _, .itr z c s, x => v1N (Kn z x) (fun t r => Kn s (snoc (snoc x t) r)) (Kn c x)
private def Wl (B : ℕ) : {a : ℕ} → v1Q a → (Fin a → ℕ) → Prop
 | _, .zro, _ => True | _, .prj i, x => x i < 2 ^ B
 | _, .suc u, x => Wl B u x ∧ Kn u x + 1 < 2 ^ B | _, .prd u, x => Wl B u x
 | _, .itr z c s, x => Wl B z x ∧ Wl B c x ∧ ∀ t < Kn c x, Wl B s (snoc (snoc x t) (v1N
  (Kn z x) (fun i r => Kn s (snoc (snoc x i) r)) t))
private lemma WR {B : ℕ} : ∀ {a} {e : v1Q a} {x}, Wl B e x → Kn e x < 2 ^ B
 | _, .zro, _, _ => Nat.pow_pos (by omega) | _, .prj _, _, h => h | _, .suc _, _, h => h.2
 | _, .prd u, _, h => (sub_le ..).trans_lt (WR (e:=u) h)
 | _, .itr z c s, x, h => Nat.rec (motive:=fun n => n ≤ Kn c x → v1N (Kn z x) (fun i r =>
  Kn s (snoc (snoc x i) r)) n < 2 ^ B) (fun _ => WR (e:=z) h.1) (fun n _ hn => WR (e
 :=s) (h.2.2 n hn)) (Kn c x) le_rfl
private lemma WF {B B' : ℕ} (hl : B ≤ B') : ∀ {a} {e : v1Q a} {x}, Wl B e x → Wl B' e x
 | _, .zro, _, h => h | _, .prj _, _, h => h.trans_le (Kx hl)
 | _, .suc u, _, h => ⟨WF hl (e:=u) h.1, h.2.trans_le (Kx hl)⟩
 | _, .prd u, _, o => WF hl (e:=u) o
 | _, .itr z c s, _, h => ⟨WF hl (e:=z) h.1, WF hl (e:=c) h.2.1, fun t ht => WF hl (e
 :=s) (h.2.2 t ht)⟩
private def WP : {a : ℕ} → v1Q a → (Fin a → ℕ) → ℕ → ℕ → v1H
 | _, .zro, _, _, _ => .nop
 | _, .prj i, g, d, m => .seq (.lp (g i) (.seq (.inc d) (.inc m))) (.lp m (.inc (g i)))
 | _, .suc u, g, d, m => .seq (WP u g d m) (.inc d)
 | _, .prd u, g, d, m => .seq (WP u g d m) (.dec d)
 | _, .itr z c s, g, d, m => .seq (WP z g d m) (.seq (WP c g (m + 1) (m + 2)) (.seq (.lp (m +
  1) (.seq (WP s (snoc (snoc g m) d) (m + 2) (m + 3)) (.seq (.lp d .nop) (.seq (.lp (m + 2)
  (.inc d)) (.inc m))))) (.lp m .nop)))
private lemma qo {B : ℕ} : ∀ {a} (e : v1Q a) (x : Fin a → ℕ), Wl B e x → ∀ (g : Fin a → ℕ) (d
 m : ℕ), d < m → (∀ i, g i < m ∧ g i ≠ d) → ∀ v : ℕ → ℕ, (∀ i, v (g i) = x i) → v d = 0 → (∀ u, m ≤
 u → v u = 0) → WE B (WP e g d m) v (update v d (Kn e x))
 | _, .zro, _, _, _, _, _, _, _, _, _, hd0, _ => fun _ _ _ hb =>
  ⟨0, Prod.ext rfl (funext fun _ => by
   simp only [Kn, update_apply]; split_ifs with e <;> [exact e.symm ▸ hd0; rfl]), fun t _ i
   => by simpa [show t = 0 by omega] using hb i⟩
 | _, .suc u, x, h, g, d, m, hd, hg, v, hv, hd0, hz => q9 (Wy (qo u x h.1 g d m hd hg v hv
  hd0 hz) (QS d _ (by simpa using h.2))) rfl (by simp only[update_self,update_idem,Kn])
 | _, .prd u, x, o, g, d, m, hd, hg, v, hv, hd0, hz =>
  q9 (Wy (qo u x o g d m hd hg v hv hd0 hz) (v1f d _)) rfl (by simp only[update_self,update_idem,
    Kn])
 | _, .prj i, x, h, g, d, m, hd, hg, v, hv, hd0, hz => by
  have ⟨h1, h2⟩:=hg i; have hB:x i < 2 ^ B:=h; have ne : g i ≠ m:=h1.ne
  let sq t:=update (update (update v (g i) (x i - t)) d t) m t
  exact Wy (q9 (zs sq (x i) (by simp only[ne_eq,ne,not_false_eq_true,update_of_ne,tsub_self,h2,
    update_self,sq])
   (fun _ _=>by simp[sq,h2,ne];omega) fun _ _=>Wy (QS d _ (by
   simp only[sq,update_apply];split_ifs<;>omega)) (q9 (QS m _ (by
    simp only[sq,update_apply];split_ifs<;>omega)) rfl (funext fun _=>by
     simp only[sq,update_apply];split_ifs<;>omega))) (funext fun u=>by
      simp only[sq,Nat.sub_zero,update_apply];split_ifs<;>subst_vars <;>
   first | rfl | omega | simp[hv] | simp[hd0] | exact (hz u (by omega)).symm) rfl)
   (q9 (Zc ne.symm _ (by simpa [sq,h2,ne] using hB)) rfl (funext fun u=>by
    simp only[sq,Kn,tsub_self,update_apply];split_ifs<;>subst_vars <;>
     first | rfl | omega | simp[hv] | exact (hz u (by omega)).symm))
 | _,.itr z c s,x,h,g,d,m,hd,hg,v,hv,hd0,hz=>by
  rcases h with ⟨oz,oc,os⟩;have hcB:=WR oc
  let it:=v1N (Kn z x) fun t r=>Kn s (snoc (snoc x t) r)
  let sq t:=update (update (update v d (it t)) (m + 1) (Kn c x - t)) m t
  have z1 {u} (h:m ≤ u) : update v d (Kn z x) u = 0:=by
   rw[update_of_ne (by omega)];exact hz u h
  have z2 {t u} (h:m + 2 ≤ u) : sq t u = 0:=by
   simp only[sq,update_apply];split_ifs<;>first | omega | exact hz u (by omega)
  exact Wy (qo z x oz g d m hd hg v hv hd0 hz) (Wy (qo c x oc g (m + 1) (m + 2) (by
   omega) (fun i=>by have:=hg i;omega) _ (fun i=>by simp only[ne_eq,(hg i).2,not_false_eq_true,
     update_of_ne,hv i]) (z1 (by
   omega)) fun _ h=>z1 (by omega)) (Wy (q9 (zs (r:=m + 1) sq (Kn c x) (by
   simp[sq]) (fun _ _=>by simp[sq];omega) fun t ht=>Wy (qo s (snoc (snoc x t) (it
    t)) (os t ht) (snoc (snoc g m) d) (m + 2) (m + 3) (by omega) (lastCases (by simp;omega)
   (lastCases (by simp) fun i=>by have:=hg i;simp;omega)) (update (sq t) (m + 1) (sq t (m
   + 1) - 1)) (lastCases (by simp only[ne_eq,Nat.add_eq_left,one_ne_zero,not_false_eq_true,
     update_of_ne,update_self,snoc_last,show d ≠ m + 1 by omega,hd.ne,sq]) (lastCases (by
   simp[sq]) fun i=>by
    have:=hg i;simp only[snoc_castSucc,sq,update_apply,hv i];split_ifs<;>omega))
    (by rw[update_of_ne (by omega)];exact z2 le_rfl)
    fun _ h=>by rw[update_of_ne (by omega)];exact z2 (by omega))
   (Wy (Zn d _) (Wy (Zc (s:=m + 2) (d:=d) (by omega) _ (by
    simpa [show m + 2 ≠ d by omega] using WR (os t ht))) (q9 (QS m _ (by
     simp[sq,hd.ne.symm];omega)) rfl (funext fun u=>by
    simp only[sq,it,v1N,update_apply]
    split_ifs<;>first | rfl | omega | exact (hz u (by omega)).symm)))))
   (funext fun u=>by simp only[sq,it,Nat.sub_zero,update_apply];split_ifs <;>
    first | rfl | omega | exact (hz u (by omega)).symm) rfl)
   (q9 (Zn m _) rfl (funext fun u=>by
    simp only[sq,Kn,it,tsub_self,update_apply];(
    split_ifs<;>first | rfl | omega | exact (hz u (by omega)).symm)))))
private def WQ : ∀ {a b}, (Fin a → Fin b) → v1Q a → v1Q b
 | _, _, _, .zro => .zro | _, _, f, .prj i => .prj (f i)
 | _, _, f, .suc u => .suc (WQ f u) | _, _, f, .prd u => .prd (WQ f u)
 | _, _, f, .itr z c s => .itr (WQ f z) (WQ f c) (WQ (lastCases (last _) (lastCases (last
  _).castSucc fun i => (f i).castSucc.castSucc)) s)
private lemma qS {B : ℕ} : ∀ {a b} (e : v1Q a) (f : Fin a → Fin b) (x : Fin b → ℕ), Kn (WQ f
 e) x = Kn e (x ∘ f) ∧ (Wl B e (x ∘ f) → Wl B (WQ f e) x)
 | _, _, .zro, _, _ | _, _, .prj _, _, _ => ⟨rfl, id⟩
 | _, _, .suc u, f, x => let ⟨e, o⟩:=qS (B:=B) u f x
  ⟨by simp only[WQ,Kn,e],fun h=>⟨o h.1,e.symm ▸ h.2⟩⟩
 | _,_,.prd u,f,x=>let ⟨e,o⟩:=qS (B:=B) u f x;⟨by simp only[WQ,Kn,e],o⟩
 | _,_,.itr z c s,f,x=>by
  have iz:=qS (B:=B) z f x;have ic:=qS (B:=B) c f x
  let f' : Fin (_ + 2) → Fin (_ + 2) :=
   lastCases (last _) (lastCases (last _).castSucc fun i=>(f i).castSucc.castSucc)
  have es (t r):snoc (snoc x t) r ∘ f' = snoc (snoc (x ∘ f) t) r:=funext (lastCases (by
   simp[f']) (lastCases (by simp[f']) fun _=>by simp[f']))
  have he (n):v1N (Kn (WQ f z) x) (fun t r=>Kn (WQ f' s) (snoc (snoc x t) r)) n =
   v1N (Kn z (x ∘ f)) (fun t r=>Kn s (snoc (snoc (x ∘ f) t) r)) n:=by
   induction n with
   | zero=>exact iz.1
   | succ _ ih =>
    simp only[v1N] at ih ⊢;exact (qS (B:=0) s f' _).1.trans (by rw[es,ih])
  exact ⟨by
   simp only[WQ,Kn,ic.1];exact he _,fun ⟨oz,oc,os⟩=>⟨iz.2 oz,ic.2 oc,fun t ht =>
    (qS s f' _).2 (by rw[es,he];exact os t (ic.1 ▸ ht))⟩⟩
private lemma Zj {d : ℕ} (hd : 0 < d) (p : v1H) (f bd : ℕ → ℕ) (hp : ∀ x B, x < 2 ^ B → bd x ≤ B
 → ∃ v, WE B p (fun j => if j = 0 then x else 0) v ∧ v d = f x ∧ f x < 2 ^ B) : ∃ M :
 TuringMachine, (∀ q a, (M.trans q a).1.1 ≠ 0) ∧ ∀ x B S, x < 2 ^ B → bd x ≤ B → B + 1 ≤ S → ∃ T,
 ((tmStep M)^[T]) (tmInitConfig M x) = K4 M (f x) ∧ (∀ t ≤ T, (((tmStep M)^[t])
 (tmInitConfig M x)).head ≤ S) ∧ tmDecodePrefix (K4 M (f x)).tape S 1 = f x:=by
 let q : v1H:=.seq p (.seq (.lp 0 .nop) (.lp d (.inc 0)))
 set k:=Qy q;have hk : 0 < k:=by dsimp[k,q,Qy];omega
 let cd:=WG k q 0
 refine ⟨QN hk cd,fun u a=>by
  unfold QN;dsimp only;split_ifs
  exacts [succ_ne_zero _,by cases (wD hk cd _ a).1<;>exact succ_ne_zero _,by simp only[ne_eq,
    one_ne_zero,not_false_eq_true]],
  fun x B S hx hb hS=>?_⟩
 rcases hp x B hx hb with ⟨v,rv,ev,fv⟩
 rcases Wy (u:=fun j=>if j = 0 then x else 0) rv (Wy (Zn 0 v) (Zc (s:=d) (d:=0)
  hd.ne' _ (by simpa [ev,hd.ne'] using fv))) (k:=k) le_rfl [] [] (fun _=>by
  dsimp only;split_ifs<;>[exact hx;positivity]) with ⟨N,eN,bN⟩
 simp only[List.nil_append,List.append_nil,List.length_nil,zero_add] at eN bN
 have eN' : ((wK cd)^[N]) (0,Q1 k x) = (cd.length,_):=eN
 simpa [eN',ev,hd.ne'] using v0K hk cd x B S N hS bN (by rw[eN'])
private def q4 (L : Bool) (g : ℕ → ℕ) : Prop := (∀ B, B ≤ g B) ∧ Monotone g ∧ (L = true → ∃ C ≥
 1,∀ B,g B ≤ C * (B + 1))
private lemma QP {L g1 g2} (h1 : q4 L g1) (h2 : q4 L g2) : q4 L fun B => g1 B + g2 B :=
 ⟨fun B=>(h1.1 B).trans (le_self_add),fun _ _ h=>Nat.add_le_add (h1.2.1 h) (h2.2.1 h),
  fun hL=>let ⟨C1,_,l1⟩:=h1.2.2 hL;let ⟨C2,_,l2⟩:=h2.2.2 hL
   ⟨C1 + C2,by omega,fun B=>(Nat.add_le_add (l1 B) (l2 B)).trans_eq (Nat.add_mul C1 C2 (B +
     1)).symm⟩⟩
private lemma zl {L g1 g2} (h1 : q4 L g1) (h2 : q4 L g2) : q4 L fun B => g1 (g2 B) :=
 ⟨fun B=>(h2.1 B).trans (h1.1 _),h1.2.1.comp h2.2.1,fun hL =>
  let ⟨C1,_,l1⟩:=h1.2.2 hL;let ⟨C2,_,l2⟩:=h2.2.2 hL
  ⟨C1 * (C2 + 1),Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)),fun B=>(h1.2.1 (l2
    B)).trans ((l1 _).trans
   (by rw[Nat.mul_assoc];exact Nat.mul_le_mul_left _ (by rw[Nat.add_mul];omega)))⟩⟩
private lemma zp {L} (d : ℕ) : q4 L fun B => B + d := ⟨fun _ => le_self_add, fun _ _ h =>
 Nat.add_le_add_right h d,fun _=>⟨d + 1,by omega,fun x=>by
  dsimp;rw[Nat.add_mul,Nat.one_mul,Nat.mul_add];omega⟩⟩
private lemma jy {L} (K : ℕ) : q4 L fun B => (K + 1) * (B + 1) := ⟨fun x => by
 dsimp;rw[Nat.add_mul,Nat.one_mul];omega,
 fun _ _ h=>mul_le_mul_left _ (by omega),fun _=>⟨K + 1,by omega,fun _=>le_rfl⟩⟩
private def MC (L : Bool) {a} (f : (Fin a → ℕ) → ℕ) : Prop := ∃ g, q4 L g ∧ ∃ e : v1Q a, (∀ x,
 Kn e x = f x) ∧ ∀ x B,(∀ i,x i < 2 ^ B) → Wl (g B) e x
private abbrev Kc {a} (f : (Fin a → ℕ) → ℕ) := MC true f
private abbrev Wg {a} (f : (Fin a → ℕ) → ℕ) := MC false f
private lemma qU {L a} {f : (Fin a → ℕ) → ℕ} : MC L f → ∃ g, q4 L g ∧ ∀ x B, (∀ i, x i < 2 ^
 B) → f x < 2 ^ g B
 | ⟨g, o, _, r, h⟩ => ⟨g, o, fun x B hx => r x ▸ WR (h x B hx)⟩
private def Qv {a} (u v : v1Q a) : v1Q a := .itr u v (.suc (.prj (last _)))
private lemma zn {a B} (u v : v1Q a) (x : Fin a → ℕ) : Kn (Qv u v) x = Kn u x + Kn v x ∧
 (Wl B u x → Wl B v x → Kn u x + Kn v x < 2 ^ B → Wl B (Qv u v) x):=by
 have he (n) : v1N (Kn u x) (fun t r=>Kn (.suc (.prj (last _))) (snoc (snoc x t) r)) n =
  Kn u x + n:=by
  induction n with
  | zero=>rfl
  | succ _ ih=>simp only[v1N,Kn,snoc_last] at ih ⊢;rw[ih];rfl
 exact ⟨he _,fun ou ov h=>⟨ou,ov,fun t ht=>⟨by
  change _ < _;rw[snoc_last,he];omega,by rw[Kn,snoc_last,he];omega⟩⟩⟩
private lemma kJ {L a} (c : ℕ) : MC L (a := a) fun _ => c := by
 let ec : ℕ → v1Q a:=Nat.rec .zro fun _=>.suc
 have ev (n x) : Kn (ec n) x = n:=by induction n<;>[rfl;simp[ec,Kn, *]]
 refine ⟨_,zp c,ec c,ev c,fun x B _=>?_⟩
 have hc:=lt_two_pow_self.trans_le (Kx (Nat.le_add_left c B))
 exact Nat.rec (motive:=fun n=>n ≤ c → Wl (B + c) (ec n) x) (fun _=>trivial) (fun n ih hn
 =>⟨ih (by omega),by rw[ev];omega⟩) c le_rfl
private lemma KL {L a} (i : Fin a) : MC L (a := a) fun x => x i := ⟨_, zp 0, .prj i, fun _ =>
 rfl,fun _ _ hx=>hx i⟩
private lemma Kw {L a} {u v : (Fin a → ℕ) → ℕ} : MC L u → MC L v → MC L (fun x => u x + v x)
 | ⟨g1, o1, e1, r1, h1⟩, ⟨g2, o2, e2, r2, h2⟩ => ⟨_, zl (zp 1) (QP o1 o2), Qv e1 e2, fun
  x => (zn (B:=0) e1 e2 x).1.trans (by rw [r1, r2]), fun x B hx => (zn e1 e2 x).2
  (WF (by omega) (h1 x B hx)) (WF (by omega) (h2 x B hx)) (by
  have:=(WR (h1 x B hx)).trans_le (Kx (Nat.le_add_right _ (g2 B)))
  have:=(WR (h2 x B hx)).trans_le (Kx (Nat.le_add_left _ (g1 B)))
  rw[pow_succ'];omega)⟩
private lemma Wn {L a} {u v : (Fin a → ℕ) → ℕ} : MC L u → MC L v → MC L (fun x => u x - v x)
 | ⟨g1, o1, e1, r1, h1⟩, ⟨g2, o2, e2, r2, h2⟩ => by
  have he (x n):v1N (Kn e1 x) (fun i r => Kn (.prd (.prj (last _))) (snoc (snoc x i) r)) n
   = Kn e1 x - n:=by
   induction n with
   | zero=>rfl
   | succ _ ih=>simp only[v1N,Kn,snoc_last] at ih ⊢;rw[ih];rfl
  exact ⟨_,QP o1 o2,.itr e1 e2 (.prd (.prj (last _))),fun x=>(he x _).trans (by
   rw[r1,r2]),fun x B hx=>⟨WF (le_self_add) (h1 x B hx),WF (le_add_self) (h2 x B
    hx),fun t _=>by
    change _ < _;rw[snoc_last,he];exact (sub_le ..).trans_lt ((WR (h1 x B hx)).trans_le
     (Kx (Nat.le_add_right _ (g2 B))))⟩⟩
private lemma W7 {L a} {f : (Fin a → ℕ) → ℕ} : MC L f → MC L (a := a + 1) (fun y => f (init y))
 | ⟨g, o, e, r, h⟩ => ⟨g, o, WQ Fin.castSucc e, fun y => (qS (B:=0) e _ y).1.trans (r _),
  fun y B hy => (qS e _ y).2 (h _ B fun i => hy i.castSucc)⟩
private lemma QQ {L a} {stp : (Fin (a + 2) → ℕ) → ℕ} {ct z : (Fin a → ℕ) → ℕ} (hs : MC L stp) (hc
 : MC L ct) (hz : MC L z) (gr : ℕ → ℕ) (og' : q4 L gr) (hb' : ∀ x B, (∀ i, x i < 2 ^ B) → ∀ t ≤
 ct x, v1N (z x) (fun i c => stp (snoc (snoc x i) c)) t < 2 ^ gr B) : MC L fun x => v1N (z x)
 (fun i c => stp (snoc (snoc x i) c)) (ct x):=by
 rcases hs with ⟨gs,os,es,rs,hs⟩;rcases hc with ⟨gc,oc,ec,rc,hc⟩
 rcases hz with ⟨gz,oz,ez,rz,hz⟩
 have he (x n) : v1N (Kn ez x) (fun t r=>Kn es (snoc (snoc x t) r)) n = v1N (z x) (fun t r
 =>stp (snoc (snoc x t) r)) n:=by
  induction n with
  | zero=>exact rz x | succ _ ih=>simp only[v1N] at ih ⊢;exact (rs _).trans (by rw[ih])
 refine ⟨fun B=>gs (gc B + gz B + gr B),zl os (QP (QP oc oz) og'),.itr ez ec es,fun x
 =>by simp only[Kn,rc,he],fun x B hx=>?_⟩
 have hM:=os.1 (gc B + gz B + gr B)
 have h1 : gc B ≤ gc B + gz B + gr B:=(le_self_add).trans (le_self_add)
 have h2 : gz B ≤ gc B + gz B + gr B:=(le_add_self).trans (le_self_add)
 exact ⟨WF (h2.trans hM) (hz x B hx),WF (h1.trans hM) (hc x B hx),fun t ht=>by
  rw[he];rw[rc] at ht
  exact hs _ _ (lastCases (by simpa using (hb' x B hx t ht.le).trans_le (Kx le_add_self))
   (lastCases (by simpa using (ht.trans (rc x ▸ WR (hc x B hx))).trans_le (Kx h1)) fun i =>
   by simpa using (hx i).trans_le (Kx ((oc.1 B).trans h1))))⟩
private lemma qN {L a} {f : (Fin (a + 1) → ℕ) → ℕ} {ct : (Fin a → ℕ) → ℕ} (hf : MC L f) (hc : MC L
 ct) : MC L fun x => ∑ t ∈ range (ct x), f (snoc x t):=by
 rcases qU hf with ⟨gf,oF,bf⟩;rcases qU hc with ⟨gc,oc,bc⟩
 have he (x : Fin a → ℕ) (n) : v1N 0 (fun t c=>c + f (snoc x t)) n = ∑ t ∈ range n,f (snoc x t)
 :=by induction n<;>[rfl;simp_all [v1N,sum_range_succ]]
 convert QQ (Kw (KL (last _)) (W7 hf)) hc (kJ 0) _ (QP oc (zl oF oc)) (fun x B hx
  n hn=>by
  simp only[snoc_last,init_snoc];rw[he,pow_add];refine ((sum_le_card_nsmul (range n) _ _
   fun t ht=>(bf _ (gc B) (lastCases (by
   simpa using (lt_of_lt_of_le (mem_range.mp ht) hn).trans (bc x B hx)) fun i=>by
    simpa using (hx i).trans_le (Kx (oc.1 B)))).le).trans (by simp only[card_range,smul_eq_mul,
      Std.le_refl])).trans_lt
   (Nat.mul_lt_mul_of_pos_right (hn.trans_lt (bc x B hx)) (by positivity))) using 1
 ext x;simpa only [snoc_last,init_snoc] using (he x _).symm
private lemma KG {L a} {u v : (Fin a → ℕ) → ℕ} (hu : MC L u) (hv : MC L v) : MC L fun x => u x * v
 x:=by
 convert qN (W7 hu) hv using 1;ext;simp only[init_snoc,sum_const,card_range,smul_eq_mul,
   mul_comm]
private lemma wN {L a} {u v t e : (Fin a → ℕ) → ℕ} (hu : MC L u) (hv : MC L v) (ht : MC L t) (he :
 MC L e) : MC L fun x => if u x ≤ v x then t x else e x:=by
 have c1 : MC L (a:=a) _:=kJ 1;have hc:=Wn c1 (Wn c1 (Wn hu hv))
 convert Kw (KG (Wn c1 hc) ht) (KG hc he) using 1
 ext x;by_cases h : u x ≤ v x<;>simp[h,show ¬ u x ≤ v x → 1 - (u x - v x) = 0 by omega]
private lemma WO {L a} {u v t e : (Fin a → ℕ) → ℕ} (hu : MC L u) (hv : MC L v) (ht : MC L t) (he :
 MC L e) : MC L fun x => if u x = v x then t x else e x:=by
 convert wN hu hv (wN hv hu ht he) he using 1
 ext x;by_cases h1 : u x ≤ v x<;>by_cases h2 : v x ≤ u x<;>simp[h1,h2]<;>omega
private lemma Zh (n k : ℕ) (h : k ≤ n) : ∑ q ∈ range n, (if q < k then 1 else 0) = k := by
 rw[← sum_filter,show (range n).filter (· < k) = range k by ext;simp;omega];simp
private lemma wC {L a} {u v : (Fin a → ℕ) → ℕ} (hu : MC L u) (hv : MC L v) : MC L fun x => u x / v
 x:=by
 convert WO hv (kJ 0) (kJ 0) (qN (wN (KG (Kw (KL (last a)) (kJ 1)) (W7 hv))
  (W7 hu) (kJ 1) (kJ 0)) hu) using 1
 ext x;by_cases h : v x = 0;· simp only[h,Nat.div_zero,↓reduceIte]
 simp only[h,ite_false,init_snoc,snoc_last,← le_div_iff_mul_le (Nat.pos_of_ne_zero h),
  Nat.add_one_le_iff];exact (Zh _ _ (div_le_self ..)).symm
private lemma Ww {L a} {u v : (Fin a → ℕ) → ℕ} (hu : MC L u) (hv : MC L v) : MC L fun x => u x % v
 x:=by
 convert Wn hu (KG hv (wC hu hv)) using 1;ext x;have:=div_add_mod (u x) (v x);omega
private lemma zq {a} {stp : (Fin (a + 2) → ℕ) → ℕ} {ct z : (Fin a → ℕ) → ℕ} (hs : Kc stp) (hc :
 Kc ct) (hz : Kc z) (K : ℕ) (hb' : ∀ x B, (∀ i, x i < 2 ^ B) → ∀ t ≤ ct x, v1N (z x) (fun i c
 => stp (snoc (snoc x i) c)) t < 2 ^ (K * (B + 1))) : Kc fun x => v1N (z x) (fun i c => stp
 (snoc (snoc x i) c)) (ct x):=QQ hs hc hz _ (jy K) fun x B hx t ht => (hb' x B hx t
 ht).trans_le (Kx (by linarith))
private lemma QO {a} {f : (Fin a → ℕ) → ℕ} (hf : Kc f) : Kc fun x => (f x).size := by
 rcases qU hf with ⟨gf,og,bf⟩
 have he (n t : ℕ) : v1N n (fun _ c=>c / 2) t = n / 2 ^ t:=by
  induction t with
  | zero=>simp | succ t ih=>simp only[v1N] at ih ⊢;rw[ih,div_div_eq_div_mul,pow_succ]
 have hq : Kc (a:=a + 1) fun y=>f (init y) / 2 ^ y (last a):=by
  convert QQ (wC (KL (last (a + 2))) (kJ 2)) (KL (last a)) (W7 hf) gf og (fun y B hy
   t _=>by simp only[snoc_last];rw[he];exact
   (div_le_self ..).trans_lt (bf _ B fun i=>hy i.castSucc)) using 1
  ext y;simp only[snoc_last,he]
 convert qN (wN (kJ 1) hq (kJ 1) (kJ 0)) hf using 1
 ext x;simp only[init_snoc,snoc_last,show ∀ q,1 ≤ f x / 2 ^ q ↔ q < (f x).size from fun q =>
  (le_div_iff_mul_le (Nat.pow_pos (by omega))).trans (by rw[one_mul];exact
  ⟨fun h=>not_le.mp fun c=>((f x).lt_size_self.trans_le (Kx c)).not_ge h,fun h =>
   not_lt.mp fun c=>(size_le.mpr c).not_gt h⟩)]
 exact (Zh _ _ (size_le.mpr lt_two_pow_self)).symm
private lemma jz {L a} {u v : (Fin a → ℕ) → ℕ} (hu : MC L u) (hv : MC L v) (gr : ℕ → ℕ) (og :
 q4 L gr) (hb' : ∀ x B, (∀ i, x i < 2 ^ B) → u x ^ v x < 2 ^ gr B) : MC L fun x => u x ^ v x :=
 by
 have he (x : Fin a → ℕ) (n) : v1N 1 (fun _ c=>c * u x) n = u x ^ n:=by
  induction n<;>[rfl;simp_all [v1N,pow_succ]]
 convert QQ (KG (KL (last _)) (W7 (W7 hu))) hv (kJ 1) _ (zl (zp 1) og) (fun x B
  hx t ht=>by
  simp only[snoc_last,init_snoc];rw[he];rcases (u x).eq_zero_or_pos with h | h
  · cases t<;>[exact one_lt_two_pow (by dsimp;omega);simp[h]]
  · exact ((pow_le_pow_right h ht).trans_lt (hb' x B hx)).trans (Wz (lt_succ_self _)))
  using 1
 ext x;simpa only [snoc_last,init_snoc] using (he x _).symm
private lemma zt {a} {u v : (Fin a → ℕ) → ℕ} (hu : Kc u) (hv : Kc v) (K : ℕ) (hb' : ∀ x B, (∀
 i, x i < 2 ^ B) → u x ^ v x < 2 ^ (K * (B + 1))) : Kc fun x => u x ^ v x:=jz hu hv _ (jy
 K) fun x B hx=>(hb' x B hx).trans_le (Kx (by linarith))
private lemma js {a} {u v : (Fin a → ℕ) → ℕ} (hu : Wg u) (hv : Wg v) : Wg fun x => u x ^ v
 x:=by
 rcases qU hu with ⟨g1,o1,b1⟩;rcases qU hv with ⟨g2,o2,b2⟩
 exact jz hu hv (fun B=>(g1 B + 1) * 2 ^ g2 B) ⟨fun B=>le_trans (by have:=o1.1 B;omega)
  (le_mul_of_pos_right _ (by positivity)),fun _ _ h=>Nat.mul_le_mul (Nat.add_le_add_right
  (o1.2.1 h) 1) (Kx (o2.2.1 h)),by simp only[Bool.false_eq_true,ge_iff_le,
    IsEmpty.forall_iff]⟩ fun x B hx=>(pow_le_pow_left ((b1 x B hx).trans
  (Wz (g1 B).lt_succ_self)).le _).trans_lt (by
  rw[← pow_mul];exact Wz (Nat.mul_lt_mul_of_pos_left (b2 x B hx) (succ_pos _)))
private lemma jr {a} {stp : (Fin (a + 2) → ℕ) → ℕ} {ct z : (Fin a → ℕ) → ℕ} (hs : Wg stp) (hc :
 Wg ct) (hz : Wg z) : Wg fun x => v1N (z x) (fun i c => stp (snoc (snoc x i) c)) (ct x) :=
 by
 rcases qU hs with ⟨gs,os,bs⟩;rcases qU hc with ⟨gc,oc,bc⟩
 rcases qU hz with ⟨gz,oz,bz⟩
 let it (B t : ℕ) : ℕ:=v1N (gz B) (fun _ r=>gs (gc B + r)) t
 have hi (B) : Monotone (it B):=monotone_nat_of_le_succ fun _=>(le_add_self).trans (os.1 _)
 refine QQ hs hc hz (fun B=>it B (2 ^ gc B)) ⟨fun B=>(oz.1 B).trans (hi B (zero_le _)),fun
  B1 B2 h=>le_trans (Nat.rec (motive:=fun t=>it B1 t ≤ it B2 t) (oz.2.1 h) (fun _ ih =>
  os.2.1 (Nat.add_le_add (oc.2.1 h) ih)) (2 ^ gc B1)) (hi B2 (Kx (oc.2.1 h))),by simp⟩ fun x B
  hx t ht=>lt_of_lt_of_le ?_ (Kx (hi B (ht.trans (bc x B hx).le)))
 induction t with
 | zero=>exact bz x B hx
 | succ t ih=>exact bs _ (gc B + it B t) (lastCases (by
  simpa using (ih (by omega)).trans_le (Kx (by omega))) (lastCases (by
  have hl:t < 2 ^ (gc B + it B t):=(lt_of_lt_of_le t.lt_succ_self ht).trans ((bc x B
   hx).trans_le (Kx (by omega)))
  simpa using hl)
  fun i=>by simpa using (hx i).trans_le (Kx ((oc.1 B).trans (by omega)))))
private def Q8 : v1Q 1 := .itr (.suc .zro) (.prj 0) (Qv (.prj 2) (.prj 2))
private lemma jp (n B : ℕ) : Kn Q8 ![n] = 2 ^ n ∧ (n < B → Wl B Q8 ![n]) := by
 have he (t) : v1N 1 (fun i r=>Kn (Qv (.prj 2) (.prj 2)) (snoc (snoc ![n] i) r)) t = 2 ^ t
 :=by
  induction t with
  | zero=>rfl
  | succ t ih =>
   simp only[v1N] at ih ⊢;exact (zn (B:=0) ..).1.trans (by
    dsimp only[Kn];rw[ih,show (2 : Fin 3) = last 2 from rfl,snoc_last,pow_succ',
     two_mul])
 exact ⟨he n,fun h=>⟨⟨trivial,one_lt_two_pow (by omega)⟩,n.lt_two_pow_self.trans_le (Kx
  h.le),fun t (ht : t < n)=>by
  let r:=v1N 1
   (fun i r=>Kn (Qv (.prj 2) (.prj 2)) (snoc (snoc ![n] i) r)) t
  have p1:r < 2 ^ B:=by dsimp only[r];rw[he t];exact Wz (ht.trans h)
  exact (zn (B:=B) (.prj 2) (.prj 2) (snoc (snoc ![n] t) r)).2 p1 p1 (by
   change r + r < 2 ^ B;dsimp only[r];rw[he t,← two_mul,← pow_succ']
   exact Wz (by omega))⟩⟩
private lemma Zd {B} (n s d) (hn : n < B) (hs : s < d) (v : ℕ → ℕ) (hv : v s = n) (hz : ∀ u ≥ d,
 v u = 0) : WE B (WP Q8 ![s] d (d + 1)) v (update v d (2 ^ n)):=(jp n 0).1 ▸ qo
 Q8 ![n] ((jp n B).2 hn) ![s] d (d + 1) d.lt_succ_self (fun i=>by simp[eq_zero i];omega)
 v (fun i=>by simp only[eq_zero i,Fin.isValue,Matrix.cons_val_fin_one,
   hv]) (hz d le_rfl) fun u h=>hz u (by omega)
private lemma v0d {F : (Fin 2 → ℕ) → ℕ} : Kc F → ∃ (M : TuringMachine) (C : ℕ), 1 ≤ C ∧ (∀ q a,
 (M.trans q a).1.1 ≠ 0) ∧ ∀ x S, C * (x + 1) ≤ S → ∃ T, ((tmStep M)^[T]) (tmInitConfig M x) =
 K4 M (F ![x, 2 ^ x]) ∧ (∀ t ≤ T, (((tmStep M)^[t]) (tmInitConfig M x)).head ≤ S)
 | ⟨_, og, eF, rF, hF⟩ => by
  rcases og.2.2 rfl with ⟨C, hC, hCg⟩
  rcases Zj (d:=2) (by omega) (.seq (WP Q8 ![0] 1 2) (WP eF ![0, 1] 2 3)) (fun x => F
   ![x, 2 ^ x]) (fun x => C * (x + 2)) (fun x B hx hB => by
   have ok:=WF ((hCg (x + 1)).trans hB) (hF ![x, 2 ^ x] (x + 1) fun i => by
    fin_cases i<;>[exact lt_two_pow_self.trans (Wz x.lt_succ_self);exact Wz
     x.lt_succ_self])
   let v0 j:=if j = 0 then x else 0
   exact ⟨_,Wy (Zd x 0 1 (le_trans (by omega) ((Nat.le_mul_of_pos_left (x + 2) hC).trans hB))
    (by omega) v0 rfl fun _ h=>if_neg (by omega))
    (qo eF ![x,2 ^ x] ok ![0,1] 2 3 (by omega) (fun i=>by fin_cases i<;>simp) (update
    v0 1 (2 ^ x)) (fun i=>by fin_cases i<;>simp[v0]) (by simp[v0]) fun u h=>by
    simp only[ne_eq,show u ≠ 1 ∧ u ≠ 0 by omega,not_false_eq_true,update_of_ne,↓reduceIte,
      v0]),by simp only[rF,update_self],rF _ ▸ WR ok⟩) with ⟨M,hno,hM⟩
  exact ⟨M,2 * C + 1,by omega,hno,fun x S hS =>
   let ⟨T,hT,hhd,_⟩:=hM x (2 * C * (x + 1)) S
    (lt_two_pow_self.trans_le (Kx (le_trans (by omega)
     (Nat.le_mul_of_pos_left (x + 1) (by positivity)))))
    (by rw[Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add];omega)
    (by rw[Nat.add_mul,Nat.one_mul] at hS;omega)
   ⟨T,hT,hhd⟩⟩
private lemma zi {F : (Fin 3 → ℕ) → ℕ} : Kc F → ∃ (M : TuringMachine) (C : ℕ), ∀ m,
 ComputesInSpace M m (C * 2 ^ m) (F ![m, 2 ^ m, 2 ^ 2 ^ m])
 | ⟨_, og, eF, rF, hF⟩ => by
  rcases og.2.2 rfl with ⟨C, hC, hCg⟩
  rcases Zj (d:=3) (by omega) (.seq (WP Q8 ![0] 1 2) (.seq (WP Q8 ![1] 2 3) (WP
   eF ![0, 1, 2] 3 4))) (fun m => F ![m, 2 ^ m, 2 ^ 2 ^ m]) (fun m => C * (2 ^ m + 2)) (fun m B
   _ hB => by
   have h2:2 ^ m < B:=
    (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (2 ^ m + 2) hC)).trans_le hB
   have h22:2 ^ m < 2 ^ 2 ^ m:=lt_two_pow_self
   have ok:=WF ((hCg (2 ^ m + 1)).trans hB) (hF ![m,2 ^ m,2 ^ 2 ^ m] _ fun i=>by
    fin_cases i;exacts [(lt_two_pow_self.trans h22).trans (Wz (by omega)),h22.trans
     (Wz (by omega)),Wz (by omega)])
   let v0 j:=if j = 0 then m else 0;let v1:=update v0 1 (2 ^ m)
   exact ⟨_,Wy (Zd m 0 1 (lt_two_pow_self.trans h2) (by omega) v0 rfl fun _ h=>if_neg
    (by omega)) (Wy (Zd (2 ^ m) 1 2 h2 (by omega) v1 (by simp only[update_self,v1]) fun u h=>by
    simp only[ne_eq,show u ≠ 1 ∧ u ≠ 0 by omega,not_false_eq_true,update_of_ne,↓reduceIte,v1,
      v0]) (qo eF ![m,2 ^ m,2 ^ 2 ^ m] ok ![0,1,2]
     3 4 (by omega) (fun i=>by fin_cases i<;>simp) (update v1 2 (2 ^ 2 ^ m)) (fun i=>by
     fin_cases i<;>simp[v1,v0]) (by simp[v1,v0]) fun u h=>by
     simp only[ne_eq,show u ≠ 2 ∧ u ≠ 1 ∧ u ≠ 0 by omega,not_false_eq_true,update_of_ne,↓reduceIte,
       v1,v0])),by simp only[rF,update_self],rF _ ▸ WR ok⟩)
    with ⟨M,_,hM⟩
  refine ⟨M,3 * C + 1,fun m=>?_⟩
  have:1 ≤ 2 ^ m:=one_le_two_pow;have : m < 2 ^ m:=lt_two_pow_self
  rcases hM m (3 * C * 2 ^ m) ((3 * C + 1) * 2 ^ m) (lt_two_pow_self.trans_le (Kx
   (le_trans (by omega) (Nat.le_mul_of_pos_left (2 ^ m) (by positivity)))))
   (by have:=Nat.le_mul_of_pos_right C (show 0 < 2 ^ m by omega)
       rw[Nat.mul_add,show 3 * C = C + (C + C) by omega,Nat.add_mul,Nat.add_mul];omega)
   (by rw[Nat.add_mul,Nat.one_mul];omega) with ⟨T,hT,hhd,hdc⟩
  exact ⟨T,hT ▸ rfl,hhd,hT ▸ hdc⟩
private lemma v0q {f : ℕ → ℕ} : Wg (a := 1) (fun x => f (x 0)) → ∃ M : TuringMachine, ∀ x,
 Computes M x (f x)
 | ⟨g, og, e, r, he⟩ => by
  rcases Zj (d:=1) (by omega) (WP e ![0] 1 2) f g (fun x B _ hB => by
   have ok:=WF hB (he ![x] x fun i => by simpa [eq_zero i] using x.lt_two_pow_self)
   exact ⟨_,qo e ![x] ok ![0] 1 2 (by omega) (fun i=>by simp[eq_zero i]) (fun j=>if j =
    0 then x else 0) (fun i=>by simp only[eq_zero i,Fin.isValue,Matrix.cons_val_fin_one,
      ↓reduceIte]) rfl fun _ h=>if_neg (by omega),by
    simp[r ![x]],by have:=WR ok;rwa [r ![x]] at this⟩) with ⟨M,_,hM⟩
  exact ⟨M,fun x=>(hM x (g x) (g x + 1) (lt_two_pow_self.trans_le (Kx (og.1 x))) le_rfl
   le_rfl).elim fun T ⟨e,b,d⟩=>⟨g x + 1,T,e ▸ rfl,b,e ▸ d⟩⟩
private def qB : TapeMove → ℕ | .left => 0 | .stay => 1 | .right => 2
private def Qi (v : ℕ) : TapeMove := if v = 0 then .left else if v = 1 then .stay else .right
private lemma qa {P a b : ℕ} (ha : a < P) : (a + P * b) / P = b := by
 rw[add_comm,mul_add_div (by omega),div_eq_zero_iff.mpr (Or.inr ha),add_zero]
private lemma qO {P Q a b : ℕ} (ha : a < P) (hb : b < Q) : a + P * b < P * Q := by
 have:=mul_le_mul_left P hb;rw[Nat.mul_succ] at this;omega
private lemma zk (E n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < E) : 0 < E → ∑ i ∈ range n, f i * E ^
 i < E ^ n:=fun _ => by
 induction n with
 | zero=>simp only[range_zero,sum_empty,pow_zero,Order.lt_one_iff]
 | succ n ih =>
  rw[sum_range_succ,pow_succ];linarith [ih fun i hi=>hf i (by omega),mul_le_mul_right (E ^
   n) (hf n n.lt_succ_self)]
private lemma Qj (E n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < E) (j : ℕ) (hj : j < n) : (∑ i ∈ range
 n, f i * E ^ i) / E ^ j % E = f j:=by
 have sp (d) : ∑ i ∈ range (j + 1 + d),f i * E ^ i = (∑ i ∈ range j,f i * E ^ i) + E ^ j * (f j +
  E * ∑ t ∈ range d,f (j + 1 + t) * E ^ t):=by
  induction d with
  | zero=>simp only[add_zero,sum_range_succ,mul_comm (f j),range_zero,sum_empty,mul_zero]
  | succ d ih=>rw[← add_assoc,sum_range_succ,ih,sum_range_succ,pow_add,pow_succ];ring
 rw[show n = j + 1 + (n - j - 1) by
  omega,sp,qa (zk E j f (fun i hi=>hf i (by omega)) (by have:=hf j hj;omega)),
   add_mul_mod_self_left,mod_eq_of_lt (hf j hj)]
private def qw (M : TuringMachine) : ℕ :=
 let Q':=M.numStates + 2;let A':=M.numSyms + 4;let E:=Q' * A' * 3
 ∑ i ∈ range (Q' * A'),(if h : i / A' < Q' then
  let r:=M.trans ⟨i / A',h⟩ ⟨i % A',mod_lt i (by omega)⟩
  r.1.1 + Q' * (r.2.1.1 + A' * qB r.2.2) else 0) * E ^ i
private lemma v1b (M : TuringMachine) (q : Fin (M.numStates + 2)) (a : Fin (M.numSyms + 4)) :
 let Q':=M.numStates + 2; let A':=M.numSyms + 4; let E:=Q' * A' * 3
 let cd:=qw M / E ^ (q.1 * A' + a.1) % E;let r:=M.trans q a
 cd % Q' = r.1.1 ∧ cd / Q' % A' = r.2.1.1 ∧ Qi (cd / Q' / A') = r.2.2:=by
 intro Q' A' E cd r;have hc : cd = r.1.1 + Q' * (r.2.1.1 + A' * qB r.2.2):=by
  dsimp only[cd,qw];rw[Qj E (Q' * A') _ (fun i _=>by
   split_ifs with h;swap;· positivity
   simpa only [E,mul_assoc] using qO (M.trans ..).1.2 (qO (M.trans ..).2.1.2 (by
    cases (M.trans ..).2.2<;>simp[qB])))
   _ (by have:=a.2;have:=mul_le_mul_right A' (show q.1 + 1 ≤ Q' from q.2);rw[Nat.add_mul,
     Nat.one_mul] at this;omega)]
  have dv:(q.1 * A' + a.1) / A' = q.1:=by rw[add_comm,mul_comm,qa a.2]
  rw[dif_pos (dv.symm ▸ q.2),show (⟨_,_⟩ : Fin Q') = q from Fin.ext dv,show (⟨_,_⟩ : Fin A')
   = a from Fin.ext (by dsimp;rw[mul_comm,mul_add_mod,mod_eq_of_lt a.2])]
 have hd : cd / Q' = r.2.1.1 + A' * qB r.2.2:=hc ▸ qa r.1.2
 exact ⟨by rw[hc,add_mul_mod_self_left,mod_eq_of_lt r.1.2],by
  rw[hd,add_mul_mod_self_left,mod_eq_of_lt r.2.1.2],by
   rw[hd,qa r.2.1.2];cases r.2.2<;>rfl⟩
private def W8 (nQ nS S : ℕ) : ℕ := (nQ + 3) * (nS + 4) ^ (S + 1)
private def Wm (P q h tp : ℕ) : ℕ := q + P * (h + P * tp)
private lemma Zm {P q h tp} (hq : q < P) (hh : h < P) :
 let z:=Wm P q h tp
 z % P = q ∧ z / P % P = h ∧ z / P / P = tp ∧ (tp < P → z < P ^ 3):=by
 exact ⟨by simp only[Wm,add_mul_mod_self_left,mod_eq_of_lt hq],by simp only[Wm,qa hq,
   add_mul_mod_self_left,mod_eq_of_lt hh],by
  simp only[Wm,qa hq,qa hh],fun ht=>by
   simpa [Wm,pow_succ'] using qO hq (qO hh ht)⟩
private def qv (A' x S : ℕ) : ℕ := 3 + A' * ∑ i ∈ range S, (if x + 1 ≤ 2 ^ i then 0 else 1 + x / 2
 ^ i % 2) * A' ^ i
private def qQ (nQ nS tbl S z : ℕ) : ℕ :=
 let Q':=nQ + 2;let A':=nS + 4;let E:=Q' * A' * 3;let P:=W8 nQ nS S
 let q:=z % P;let h:=z / P % P;let tp:=z / P / P
 if q = 1 then z else if q + 1 ≤ Q' then if h ≤ S then
  let pA:=A' ^ (if h ≤ S then h else 0);let a:=tp / pA % A'
  let cd:=tbl / E ^ (if q * A' + a ≤ Q' * A' then q * A' + a else 0) % E
  let mv:=cd / Q' / A';let h':=if mv = 0 then h - 1 else if mv = 1 then h else h + 1
  if S + 1 ≤ h' then Q' else Wm P (cd % Q') h' (tp - a * pA + cd / Q' % A' * pA)
 else z else z
private def zM (A' S tp : ℕ) : ℕ := v1N 0 (fun t o =>
 let a:=tp / A' ^ (S - t) % A';if a = 1 then 2 * o else if a = 2 then 2 * o + 1 else 0) S
private def QY (nQ nS tbl x S : ℕ) : ℕ := v1N (Wm (W8 nQ nS S) 0 0 (qv (nS + 4) x S)) (fun _
=>qQ nQ nS tbl S) ((nQ + 2) * (S + 1) * (nS + 4) ^ (S + 1))
private def Q6 (nQ nS tbl x S : ℕ) : ℕ :=
 let P:=W8 nQ nS S;let z:=QY nQ nS tbl x S
 if z % P = 1 then zM (nS + 4) S (z / P / P) + 1 else 0
private lemma jw (nQ nS tbl x S : ℕ) : (∀ t, v1N (Wm (W8 nQ nS S) 0 0 (qv (nS + 4) x S))
 (fun _ => qQ nQ nS tbl S) t < W8 nQ nS S ^ 3) ∧
  ∀ tp t, v1N 0 (fun i o => let a:=tp / (nS + 4) ^ (S - i) % (nS + 4)
   if a = 1 then 2 * o else if a = 2 then 2 * o + 1 else 0) t < 2 ^ t:=by
 set A':=nS + 4;set P:=W8 nQ nS S
 have hP {z} (h : z ≤ nQ + 2 ∨ z ≤ S ∨ z < A' ^ (S + 1)) : z < P:=by
  have:S + 1 < A' ^ (S + 1):=(S + 1).lt_two_pow_self.trans_le (pow_le_pow_left (by omega) _)
  have:=Nat.le_mul_of_pos_right (nQ + 3) (@Nat.pow_pos (nS + 4) (S + 1) (Nat.succ_pos _))
  have:=Nat.le_mul_of_pos_left ((nS + 4) ^ (S + 1)) (show 0 < nQ + 3 by omega)
  rcases h with h | h | h<;>(dsimp[P,W8,A'] at *;omega)
 have inv (t) : ∃ q h tp,q ≤ nQ + 2 ∧ h ≤ S ∧ tp < A' ^ (S + 1) ∧ v1N (Wm P 0 0 (qv A' x S))
  (fun _=>qQ nQ nS tbl S) t = Wm P q h tp:=by
  induction t with
  | zero =>
   refine ⟨0,0,_,by omega,by omega,?_,rfl⟩
   have:=zk A' S (fun i=>if x + 1 ≤ 2 ^ i then 0 else 1 + x / 2 ^ i % 2) (fun _ _=>by
    dsimp[A'];split_ifs<;>omega) (by omega)
   unfold qv;rw[pow_succ'];have:=mul_le_mul_left A' this
   rw[Nat.mul_succ] at this;omega
  | succ t ih =>
   rcases ih with ⟨q,h,tp,hq,hh,htp,he⟩
   rcases Zm (P:=P) (tp:=tp) (hP (Or.inl hq)) (hP (Or.inr (Or.inl hh))) with ⟨e1,e2,e3,
    _⟩
   simp only[v1N] at he ⊢;rw[he]
   unfold qQ;simp only[show W8 nQ nS S = P from rfl,e1,e2,e3]
   by_cases cf : q ≠ 1 ∧ q + 1 ≤ nQ + 2 ∧ h ≤ S
   · rcases cf with ⟨c1,c2,c3⟩;simp only[c1,c2,c3,ite_true,ite_false]
     set pA:=A' ^ h;set a:=tp / pA % A';set r:=tp / pA / A'
     rw[if_pos (show q * A' + a ≤ (nQ + 2) * A' from (Nat.add_le_add_left (mod_lt (tp / pA) (by
      omega : 0 < A')).le _).trans (by rw[← add_one_mul];exact mul_le_mul_right _ c2))]
     let mv:=tbl / ((nQ + 2) * A' * 3) ^ (q * A' + a) % ((nQ + 2) * A' * 3) / (nQ + 2) / A'
     let h':=if mv = 0 then h - 1 else if mv = 1 then h else h + 1
     by_cases ho : S + 1 ≤ h'
     · rw[if_pos ho]
       exact ⟨nQ + 2,0,0,le_rfl,zero_le _,Nat.pow_pos (by omega),by simp only[Wm,mul_zero,
         add_zero]⟩
     rw[if_neg ho];refine ⟨_,h',_,(mod_lt _ (by omega)).le,by omega,?_,rfl⟩
     have hpA:0 < pA:=by positivity
     have he:tp - a * pA = tp % pA + pA * (A' * r):=Nat.sub_eq_of_eq_add <| by
       have d1:=div_add_mod tp pA;rw[← div_add_mod (tp / pA) A'] at d1
       exact d1.symm.trans (by ring)
     have hS:pA * (A' * A' ^ (S - h)) = A' ^ (S + 1):=by
       rw[← mul_assoc,← pow_succ,← pow_add,show h + 1 + (S - h) = S + 1 by omega]
     rw[he,← hS,show ∀ w,tp % pA + pA * (A' * r) + w * pA = tp % pA + pA * (w + A' * r) from
       fun _=>by ring]
     exact qO (mod_lt _ hpA) (qO (mod_lt _ (by omega)) (div_lt_of_lt_mul (div_lt_of_lt_mul
       (by rwa [hS]))))
   · exact ⟨q,h,tp,hq,hh,htp,by split_ifs<;>first | rfl | omega⟩
 refine ⟨fun t=>let ⟨q,h,tp,hq,hh,htp,he⟩:=inv t;he ▸ (Zm (hP (Or.inl hq))
  (hP (Or.inr (Or.inl hh)))).2.2.2 (hP (Or.inr (Or.inr htp))),fun tp t=>?_⟩
 induction t with
 | zero=>simp only[Nat.rec_zero,pow_zero,Order.lt_one_iff]
 | succ t ih =>
  set pr:=v1N 0 (fun i o =>
   let a:=tp / (nS + 4) ^ (S - i) % (nS + 4)
   if a = 1 then 2 * o else if a = 2 then 2 * o + 1 else 0) t
  have:pr < 2 ^ t:=ih
  change (if tp / (nS + 4) ^ (S - t) % (nS + 4) = 1 then 2 * pr else if tp / (nS + 4) ^ (S - t) %
   (nS + 4) = 2 then 2 * pr + 1 else 0) < 2 ^ (t + 1)
  rw[pow_succ'];split_ifs<;>omega
private def wg {s : ℕ} (S : ℕ) (tp : ℕ → Fin (s + 4)) : ℕ := ∑ i ∈ range (S + 1), (tp i).1 * (s +
 4) ^ i
private lemma z9 (M : TuringMachine) (x S ot : ℕ) : ComputesInSpace M x S ot ↔ Q6 M.numStates
 M.numSyms (qw M) x S = ot + 1:=by
 set nQ:=M.numStates;set nS:=M.numSyms;set Q':=nQ + 2;set A':=nS + 4
 set P:=W8 nQ nS S;set stp:=qQ nQ nS (qw M) S;let c0:=tmInitConfig M x
 set st:=tmStep M
 have hlt (tp : ℕ → Fin A') : wg S tp < A' ^ (S + 1):=zk A' (S + 1) _ (fun i _=>(tp i).2)
  (by omega)
 have hdg (tp : ℕ → Fin A') {i} (hi : i ≤ S) : wg S tp / A' ^ i % A' = (tp i).1:=Qj A' (S +
  1) _ (fun j _=>(tp j).2) i (by omega)
 have hin : qv A' x S = wg S (tmInitTape M x):=by
  unfold wg qv;rw[sum_range_succ',mul_sum,add_comm _ (_ * _)]
  refine congrArg₂ (· + ·) (by simp only[tmInitTape,pow_zero,mul_one]) (sum_congr rfl fun i _=>?_)
  by_cases h1 : x < 2 ^ i;· simp only[show x + 1 ≤ 2 ^ i by omega,↓reduceIte,zero_mul,mul_zero,
    tmInitTape,h1,Fin.zero_eta,Fin.coe_ofNat_eq_mod,Nat.zero_mod]
  rcases mod_two_eq_zero_or_one (x / 2 ^ i) with h | h<;>simp[tmInitTape,h1,show ¬ x + 1 ≤ 2
   ^ i by omega,testBit_eq_decide_div_mod_eq,h,pow_succ']<;>ring
 have hdc' (tp : ℕ → Fin A') : zM A' S (wg S tp) = tmDecodePrefix tp S 1:=by
  suffices ∀ t ≤ S,v1N 0 (fun i o=>let a:=wg S tp / A' ^ (S - i) % A'
   if a = 1 then 2 * o else if a = 2 then 2 * o + 1 else 0) t = tmDecodePrefix tp t (S + 1 - t)
   by simpa [zM] using this S le_rfl
  intro t;induction t with
  | zero=>intro _;rfl
  | succ t ih =>
   intro _;simp only[v1N] at ih ⊢;rw[ih (by omega),hdg tp (by omega),show S + 1 - (t + 1)
    = S - t by omega,tmDecodePrefix,show S - t + 1 = S + 1 - t by omega]
 have upk (q h tp) (_ : q ≤ Q') (_ : h ≤ S) :=
  have:S + 1 < A' ^ (S + 1):=(S + 1).lt_two_pow_self.trans_le (pow_le_pow_left (by omega) _)
  have:=Nat.le_mul_of_pos_right (nQ + 3) (@Nat.pow_pos (nS + 4) (S + 1) (Nat.succ_pos _))
  have:=Nat.le_mul_of_pos_left ((nS + 4) ^ (S + 1)) (show 0 < nQ + 3 by omega)
  Zm (P:=P) (q:=q) (h:=h) (tp:=tp) (by dsimp[P,W8,Q',A'] at *;omega)
   (by dsimp[P,W8,A'] at *;omega)
 have hfx (z) (hz : z % P = 1 ∨ Q' ≤ z % P) (d) : (stp^[d]) z = z:=by
  induction d with | zero=>rfl | succ _ ih =>
   rw[iterate_succ_apply',ih];dsimp[stp,qQ];rcases hz with h | h <;>
    simp[show W8 nQ nS S = P from rfl,h,show Q' ≤ z % P → ¬ z % P + 1 ≤ nQ + 2 by omega]
 have hst (c : TMConfig M) (hcS : c.head ≤ S) (hh : c.state.1 ≠ 1) : stp (Wm P c.state.1 c.head
  (wg S c.tape)) = if S + 1 ≤ (st c).head then Q' else Wm P (st c).state.1 (st c).head (wg S
  (st c).tape):=by
  rcases upk c.state.1 c.head (wg S c.tape) c.state.2.le hcS with ⟨e1,e2,e3,_⟩
  rcases v1b M c.state (c.tape c.head) with ⟨eq,ea,em⟩
  set tr:=M.trans c.state (c.tape c.head)
  have hix:c.state.1 * A' + (c.tape c.head).1 ≤ Q' * A':=by
   have:(c.tape c.head).1 < A':=(c.tape c.head).2
   have:=mul_le_mul_right A' (show c.state.1 + 1 ≤ Q' from c.state.2);rw[Nat.add_mul,
     Nat.one_mul] at this;omega
  have hm' (mv h):(if mv = 0 then h - 1 else if mv = 1 then h else h + 1) = (Qi mv).moveHead h
  :=by unfold Qi;split_ifs<;>rfl
  dsimp only[stp,qQ];simp only[show W8 nQ nS S = P from rfl,e1,e2,e3,hh,hcS,show nQ
   + 2 = Q' from rfl,show nS + 4 = A' from rfl,show c.state.1 + 1 ≤ Q' from c.state.2,hix,
   ite_true,ite_false,hdg c.tape hcS,show st c = ⟨tr.1,tr.2.2.moveHead c.head,update c.tape
   c.head tr.2.1⟩ from if_neg hh]
  rw[eq,ea,hm',em];split_ifs;· rfl
  congr 1;have hm:c.head ∈ range (S + 1):=mem_range.mpr (by omega);unfold wg
  have e1:=(add_sum_erase _ (fun i=>(c.tape i).1 * A' ^ i) hm).symm
  have e2:=(add_sum_erase _ (fun i=>(update c.tape c.head tr.2.1 i).1 * A' ^ i) hm).symm
  have es:∑ i ∈ (range (S + 1)).erase c.head,(update c.tape c.head tr.2.1 i).1 * A' ^ i = ∑ i ∈
   (range (S + 1)).erase c.head,(c.tape i).1 * A' ^ i:=sum_congr rfl fun i hi=>by
   rw[update_of_ne (ne_of_mem_erase hi)]
  rw[update_self,es] at e2;rw[e1,e2];dsimp only[A',nS];omega
 let z0:=Wm P 0 0 (qv A' x S)
 have hcr : ∀ t,(∀ u ≤ t,((st^[u]) c0).head ≤ S) →
  let c:=(st^[t]) c0;(stp^[t]) z0 = Wm P c.state.1 c.head (wg S c.tape):=by
  intro t;induction t with
  | zero=>intro _;simp only[hin,iterate_zero,id_eq,tmInitConfig,Fin.zero_eta,
      Fin.coe_ofNat_eq_mod,Nat.zero_mod,z0,c0]
  | succ t ih =>
   intro hhd;dsimp only;rw[iterate_succ_apply',iterate_succ_apply',ih fun u hu=>hhd u (by
    omega)]
   set c:=(st^[t]) c0;have hc1:(st c).head ≤ S:=by
    simpa [iterate_succ_apply'] using hhd _ le_rfl
   by_cases hh : c.state.1 = 1
   · simpa only [iterate_one,show st c = c from if_pos hh] using hfx _ (Or.inl ((upk _ _ _
      c.state.2.le (hhd t t.le_succ)).1.trans hh)) 1
   · rw[hst c (hhd t t.le_succ) hh,if_neg (by omega)]
 set Tm:=Q' * (S + 1) * A' ^ (S + 1)
 have hrn : QY nQ nS (qw M) x S = (stp^[Tm]) z0:=Nat.rec (motive:=fun k=>v1N z0 (fun _ =>
  stp) k = (stp^[k]) z0) rfl (fun _ ih=>by rw[iterate_succ_apply',← ih]) Tm
 constructor
 · rintro ⟨T,hht,hhd,hdc⟩
   have hex:∃ t ≤ T,((st^[t]) c0).state.1 = 1:=⟨T,le_rfl,hht⟩
   set T0:=find hex;rcases find_spec hex with ⟨hT0,hq0⟩
   have hd0 (u) (hu:u ≤ T0):((st^[u]) c0).head ≤ S:=hhd u (hu.trans hT0)
   have hle:T0 ≤ Tm:=not_lt.mp fun hgt=>by
    let f (t : Fin (Tm + 1)) : Fin Q' × Fin (S + 1) × Fin (A' ^ (S + 1)) :=
     let c:=(st^[t.1]) c0
     (c.state,⟨c.head,Nat.lt_succ_of_le (hd0 t.1 (by omega))⟩,⟨wg S c.tape,hlt c.tape⟩)
    rcases Fintype.exists_ne_map_eq_of_card_lt f (by simp only[Fintype.card_prod,Fintype.card_fin,
      mul_assoc,lt_add_iff_pos_right,Order.lt_one_iff,Tm]) with
     ⟨i,j,hij,heq⟩
    wlog hlt' : i.1 < j.1 generalizing i j
    · exact this j i hij.symm heq.symm (by have:=val_ne_of_ne hij;omega)
    have hlp (m):(stp^[i.1 + m * (j.1 - i.1)]) z0 = (stp^[i.1]) z0:=by
      induction m with
      | zero=>simp only[zero_mul,add_zero]
      | succ m ih =>
       rw[show i.1 + (m + 1) * (j.1 - i.1) = j.1 - i.1 + (i.1 + m * (j.1 - i.1)) by
        ring,iterate_add_apply,ih,← iterate_add_apply,show j.1 - i.1 + i.1 = j.1 by
         omega,hcr j.1 fun u hu=>hd0 u (by omega),hcr i.1 fun u hu=>hd0 u (by omega)]
       simp only[f,Prod.mk.injEq,Fin.ext_iff] at heq;rw[heq.1,heq.2.1,heq.2.2]
    have h1:(stp^[i.1 + T0 * (j.1 - i.1)]) z0 % P = 1:=by
      rw[show i.1 + T0 * (j.1 - i.1) = _ + T0 from (Nat.sub_add_cancel (by
       have:=le_mul_of_pos_right T0 (by omega : 0 < j.1 - i.1);omega)).symm,
       iterate_add_apply,hcr T0 hd0,hq0]
      have u1:=(upk 1 _ (wg S ((st^[T0]) c0).tape) (by omega) (hd0 T0 le_rfl)).1
      rwa [hfx _ (Or.inl u1)]
    rw[hlp T0,hcr i.1 fun u hu=>hd0 u (by omega),(upk _ _ _ ((st^[i.1]) c0).state.2.le (hd0
      i.1 (by omega))).1] at h1
    exact find_min hex (by omega : i.1 < T0) ⟨by omega,h1⟩
   set cT:=(st^[T0]) c0;have u0:=upk 1 cT.head (wg S cT.tape) (by omega) (hd0 T0 le_rfl)
   have hf:QY nQ nS (qw M) x S = Wm P 1 cT.head (wg S cT.tape):=by
    rw[hrn,show Tm = Tm - T0 + T0 by
     omega,iterate_add_apply,hcr T0 hd0,hq0,hfx _ (Or.inl u0.1)]
   have hsT (d):(st^[d + T0]) c0 = (st^[T0]) c0:=by
    induction d with
    | zero=>simp only[zero_add]
    | succ d ih=>rw[Nat.succ_add,iterate_succ_apply',ih];exact if_pos hq0
   simp only[Q6,show W8 nQ nS S = P from rfl,hf,u0.1,u0.2.2.1,ite_true]
   rw[hdc',← hdc];dsimp only[cT];rw[← hsT (T - T0),Nat.sub_add_cancel hT0]
 · intro hs;simp only[Q6,show W8 nQ nS S = P from rfl,hrn] at hs
   have hq1:(stp^[Tm]) z0 % P = 1:=by split_ifs at hs with h;exact h
   rw[if_pos hq1,Nat.add_right_cancel_iff] at hs
   have hhd:∀ u ≤ Tm,((st^[u]) c0).head ≤ S:=fun u=>by
    induction u using Nat.strong_induction_on with | h u ih =>
    cases u with
    | zero=>intro _;exact zero_le S
    | succ u =>
     intro hu;by_contra hgt;set c:=(st^[u]) c0
     have hgt':S + 1 ≤ (st c).head:=by simpa [iterate_succ_apply'] using hgt
     by_cases hh : c.state.1 = 1
     · have:c.head ≤ S:=ih u u.lt_succ_self (by omega)
       dsimp only[st,tmStep] at hgt';rw[if_pos hh] at hgt';omega
     · have hQ:Q' % P = Q':=mod_eq_of_lt (lt_of_lt_of_le (by omega) (le_mul_of_pos_right _
        (by positivity)))
       rw[show Tm = Tm - (u + 1) + (u + 1) by
        omega,iterate_add_apply,iterate_succ_apply',hcr u fun v hv=>ih v (by omega) (by
         omega),hst c (ih u u.lt_succ_self (by omega)) hh,if_pos hgt',hfx Q' (Or.inr hQ.ge),
        hQ] at hq1;omega
   rcases upk _ _ (wg S ((st^[Tm]) c0).tape) ((st^[Tm]) c0).state.2.le (hhd Tm le_rfl) with ⟨e1,
    _,e3,_⟩
   rw[hcr Tm hhd] at hq1 hs;exact ⟨Tm,e1 ▸ hq1,hhd,by rwa [e3,hdc'] at hs⟩
private lemma jx {L k} {qF sF tF xF pF : (Fin k → ℕ) → ℕ} (hq : MC L qF) (hs : MC L sF) (ht : MC
 L tF) (hx : MC L xF) (hS : MC L pF) (hl : L = true → ∃ K Q0 S0, ∀ v B, (∀ i, v i < 2 ^ B) → pF v +
 1 ≤ K * (B + 1) ∧ qF v ≤ Q0 ∧ sF v ≤ S0) : MC L fun v => Q6 (qF v) (sF v) (tF v) (xF v) (pF v)
:=by
 have pw {m} {u w : (Fin m → ℕ) → ℕ} (hu : MC L u) (hw : MC L w) (hb : L = true → ∃ K,∀ y B,(∀ i,
  y i < 2 ^ B) → u y ^ w y < 2 ^ (K * (B + 1))) : MC L fun y=>u y ^ w y:=by
  cases L<;>[exact js hu hw;exact (hb rfl).elim (zt hu hw)]
 have rc {m} {st : (Fin (m + 2) → ℕ) → ℕ} {cn z : (Fin m → ℕ) → ℕ} (h1 : MC L st) (h2 : MC L cn)
  (h3 : MC L z) (hb : L = true → ∃ K,∀ y B,(∀ i,y i < 2 ^ B) → ∀ t ≤ cn y,v1N (z y) (fun i c
 =>st (snoc (snoc y i) c)) t < 2 ^ (K * (B + 1))) : MC L fun y=>v1N (z y) (fun i c=>st
  (snoc (snoc y i) c)) (cn y):=by
  cases L<;>[exact jr h1 h2 h3;exact (hb rfl).elim (zq h1 h2 h3)]
 have pk {m} {p q h t : (Fin m → ℕ) → ℕ} (hp : MC L p) (hq : MC L q) (hh : MC L h) (ht : MC L t) :
  MC L fun y=>Wm (p y) (q y) (h y) (t y):=Kw hq (KG hp (Kw hh (KG hp ht)))
 have lf2 {f : (Fin k → ℕ) → ℕ} (hf : MC L f) : MC L (a:=k + 2) fun y=>f (init (init y)) :=
  W7 (W7 hf)
 have hAp (hL : L = true) : ∃ KA,∀ v B,(∀ i,v i < 2 ^ B) → (sF v + 4) ^ (pF v + 1) < 2 ^ (KA *
  (B + 1)):=by
  rcases hl hL with ⟨K,_,S0,hb⟩;refine ⟨(S0 + 4) * (K + 1),fun v B hv=>?_⟩
  rcases hb v B hv with ⟨b1,_,b3⟩
  exact ((pow_le_pow_left (by omega) _).trans_lt (pow_lt_pow_left (S0 + 4).lt_two_pow_self (pF
   v).succ_ne_zero)).trans_le (by
    rw[← pow_mul];exact Kx (by
     rw[Nat.mul_assoc];exact Nat.mul_le_mul_left _ (b1.trans (mul_le_mul_right _ K.le_succ))))
 have hA:=Kw hs (kJ 4);have hQ:=Kw hq (kJ 2);have hAS:=pw hA (Kw hS (kJ 1)) hAp
 have hP : MC L fun v=>W8 (qF v) (sF v) (pF v):=KG (Kw hq (kJ 3)) hAS
 have pA2 {e : (Fin (k + 2) → ℕ) → ℕ} (he : MC L e) (hle : ∀ y,e y ≤ pF (init (init y))) :=
  pw (lf2 hA) he fun hL=>let ⟨KA,hb⟩:=hAp hL;⟨KA,fun y B hy =>
   (pow_le_pow_right (by omega) (Nat.le_succ_of_le (hle y))).trans_lt (hb (init (init y)) B fun i
   =>hy i.castSucc.castSucc)⟩
 have hin : MC L fun v=>qv (sF v + 4) (xF v) (pF v):=by
  have he:=wN (KL (last k)) (W7 hS) (KL (last k)) (kJ 0)
  have h2e:=pw (kJ 2) he fun hL=>let ⟨K,_,_,hb⟩:=hl hL;⟨K + 1,fun y B hy =>
   Wz (by have:=(hb (init y) B fun i=>hy i.castSucc).1;split_ifs<;>linarith)⟩
  have hAe:=pw (W7 hA) he fun hL=>let ⟨KA,hb⟩:=hAp hL;⟨KA,fun y B hy =>
   (pow_le_pow_right (by omega) (by split_ifs<;>omega)).trans_lt (hb (init y) B fun i=>hy
    i.castSucc)⟩
  convert Kw (kJ 3) (KG hA (qN (KG (wN (Kw (W7 hx) (kJ 1)) h2e (kJ 0) (Kw
   (kJ 1) (Ww (wC (W7 hx) h2e) (kJ 2)))) hAe) hS)) using 1
  ext;unfold qv;congr 2;exact sum_congr rfl fun _ h=>by
   simp only[Order.add_one_le_iff,ite_mul,zero_mul,init_snoc,snoc_last,(mem_range.mp h).le,
     ↓reduceIte]
 have hsp' : MC L (a:=k + 2) fun y=>let u:=init (init y)
  qQ (qF u) (sF u) (tF u) (pF u) (y (last _)):=by
  have py:=lf2 hP;have qy:=lf2 hQ;have ay:=lf2 hA;have sy:=lf2 hS
  have z : MC L _:=KL (a:=k + 2) (last _);have ey:=KG (KG qy ay) (kJ 3)
  have q:=Ww z py;have h:=Ww (wC z py) py;have tp:=wC (wC z py) py
  have pA:=pA2 (wN h sy h (kJ 0)) fun _=>by split_ifs<;>omega
  have a:=Ww (wC tp pA) ay;have ix:=Kw (KG q ay) a
  have pE:=pw ey (wN ix (KG qy ay) ix (kJ 0)) fun hL=>by
   rcases hl hL with ⟨_,Q0,S0,hb⟩
   let N:=(Q0 + 2) * (S0 + 4);set M:=(N * 3) ^ N;refine ⟨M + 1,fun y B hy=>?_⟩
   let u:=init (init y);rcases hb u B fun i=>hy i.castSucc.castSucc with ⟨_,b2,b3⟩
   have h1 : (qF u + 2) * (sF u + 4) ≤ N:=Nat.mul_le_mul (by omega) (by omega)
   have h2 (x) : (if x ≤ (qF u + 2) * (sF u + 4) then x else 0) ≤ N:=by split_ifs<;>omega
   exact ((pow_le_pow_left (mul_le_mul_right 3 h1) _).trans (pow_le_pow_right (by positivity)
    (h2 _))).trans_lt (M.lt_two_pow_self.trans_le (Kx
     (le_trans (by omega) (Nat.le_mul_of_pos_right (M + 1) (Nat.succ_pos _)))))
  have cd:=Ww (wC (lf2 ht) pE) ey;have mv:=wC (wC cd qy) ay
  have h':=WO mv (kJ 0) (Wn h (kJ 1)) (WO mv (kJ 1) h (Kw h (kJ 1)))
  exact WO q (kJ 1) z (wN (Kw q (kJ 1)) qy (wN h sy (wN (Kw sy (kJ 1)) h' qy (pk
   py (Ww cd qy) h' (Kw (Wn tp (KG a pA)) (KG (Ww (wC cd qy) ay) pA)))) z) z)
 have mr : MC L fun v=>QY (qF v) (sF v) (tF v) (xF v) (pF v):=by
  convert rc hsp' (KG (KG hQ (Kw hS (kJ 1))) hAS) (pk hP (kJ 0) (kJ 0) hin) (fun hL =>
   by
   rcases hl hL with ⟨_,Q0,_,hb⟩;rcases hAp hL with ⟨KA,hAb⟩
   set C:=KA + Q0 + 3;refine ⟨3 * C,fun v B hv t _=>?_⟩
   simp only[init_snoc,snoc_last];have b2:=(hb v B hv).2.1
   have hPb : W8 (qF v) (sF v) (pF v) < 2 ^ (C * (B + 1)):=(Nat.mul_lt_mul_of_le_of_lt ((qF
    v + 3).lt_two_pow_self.le.trans (Kx (show qF v + 3 ≤ Q0 + 3 by omega))) (hAb v B hv)
    (by positivity)).trans_le (by rw[← pow_add];exact Kx (by
     dsimp[C]
     rw[Nat.add_mul,Nat.add_mul,Nat.mul_add Q0,Nat.mul_add 3];omega))
   exact (((jw ..).1 t).trans (pow_lt_pow_left hPb (by omega))).trans_le
    (by rw[← pow_mul];exact Kx (by linarith))) using 1
  ext;simp only[init_snoc,snoc_last];rfl
 have pA:=pA2 (Wn (lf2 hS) (KL (last k).castSucc)) fun _=>sub_le ..
 have dg:=Ww (wC (lf2 (wC (wC mr hP) hP)) pA) (lf2 hA)
 have o2 : MC L _:=KG (kJ 2) (KL (a:=k + 2) (last _))
 have mdc : MC L fun v=>zM (sF v + 4) (pF v) (QY (qF v) (sF v) (tF v) (xF v) (pF v) / W8 (qF
  v) (sF v) (pF v) / W8 (qF v) (sF v) (pF v)):=by
  convert rc (WO dg (kJ 1) o2 (WO dg (kJ 2) (Kw o2 (kJ 1)) (kJ 0))) hS (kJ 0)
   (fun hL=>let ⟨K,_,_,hb⟩:=hl hL;⟨K,fun v B hv t _=>by
    simp only[init_snoc,snoc_castSucc,snoc_last]
    exact ((jw (qF v) _ (tF v) (xF v) _).2 _ t).trans_le (Kx (by
     have:=(hb v B hv).1;omega))⟩) using 1
  ext;simp only[init_snoc,snoc_castSucc,snoc_last];rfl
 exact WO (Ww mr hP) (kJ 1) (Kw mdc (kJ 1)) (kJ 0)
private lemma Zf (n : ℕ) : (2 ^ n).size = n + 1 := le_antisymm (size_le.mpr (Wz
 n.lt_succ_self)) (not_lt.mp fun h=>(Kx (by omega)).not_gt (2 ^ n).lt_size_self)
private lemma Qx {a} {u : (Fin a → ℕ) → ℕ} (hu : Kc u) (n : ℕ) : Kc fun v => u v ^ n := by
 induction n with | zero=>exact kJ 1 | succ _ ih=>simpa only [pow_succ] using KG ih hu
private lemma jD {a} {e : (Fin a → ℕ) → ℕ} (he : Kc e) (i : Fin a) : Kc fun y => 2 ^ (if e y
 ≤ (y i).size then e y else 0):=zt (kJ 2) (wN he (QO (KL i)) he (kJ 0)) 1 fun y B hy
=>Wz (by have:=size_le.mpr (hy i);split_ifs<;>omega)
private lemma jA {p : Polynomial ℚ} (hp : p ≠ 0) : ∃ (D : ℕ) (cs : ℕ → ℤ), 0 < D ∧ cs p.natDegree
 ≠ 0 ∧ ∀ x : ℝ, ∑ i ∈ range (p.natDegree + 1), (cs i : ℝ) * x ^ i = D * aeval x p:=by
 let D : ℕ:=∏ i ∈ range (p.natDegree + 1),(p.coeff i).den
 have hD : 0 < D:=prod_pos fun i _=>(p.coeff i).pos
 have hc (i) (hi : i ≤ p.natDegree) : (((D : ℚ) * p.coeff i).num : ℚ) = D * p.coeff i:=by
  rcases dvd_prod_of_mem (fun j=>(p.coeff j).den) (mem_range.mpr (Nat.lt_succ_of_le hi)) with
   ⟨u,hu⟩
  have hq:(D : ℚ) * p.coeff i = ((p.coeff i).num * u : ℤ):=mul_right_cancel₀ (mod_cast
   (p.coeff i).pos.ne' : ((p.coeff i).den : ℚ) ≠ 0) (by
   rw[mul_assoc,Rat.mul_den_eq_num,show (D : ℚ) = (p.coeff i).den * u from mod_cast hu]
   push_cast;ring)
  simpa [show ((D : ℚ) * p.coeff i).den = 1 from hq ▸ Rat.den_intCast _] using Rat.num_div_den ((D
   : ℚ) * p.coeff i)
 refine ⟨D,fun i=>((D : ℚ) * p.coeff i).num,hD,fun hz=>mul_ne_zero (Nat.cast_ne_zero.mpr
  hD.ne') (leadingCoeff_ne_zero.mpr hp) (by
  have h:=hc _ le_rfl;dsimp only at hz;rw[hz,Int.cast_zero] at h;exact h.symm),fun x =>
  ?_⟩
 rw[aeval_eq_sum_range,mul_sum];refine sum_congr rfl fun i hi=>?_
 simpa [Algebra.smul_def,Rat.smul_one_eq_cast,mul_assoc] using congrArg (fun q : ℚ=>(q : ℝ) * x
  ^ i) (hc i (by have:=mem_range.mp hi;omega))
private lemma ju (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ (a / b
 : ℕ) + 1:=by
 have hbr : (0 : ℝ) < b:=by exact_mod_cast hb
 exact ⟨(le_div_iff₀ hbr).mpr (mod_cast Nat.div_mul_le_self a b),(div_le_iff₀ hbr).mpr (mod_cast
  show a ≤ (a / b + 1) * b by linarith [div_add_mod a b,mod_lt a hb])⟩
private lemma jo (a b : ℕ) (hb : 0 < b) : |((a / b : ℕ) : ℝ) - (a : ℝ) / b| ≤ 1 :=
 let ⟨l,u⟩:=ju a b hb;abs_le.mpr ⟨by linarith,by linarith⟩
private lemma KE {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : IsExpSpaceReal r) :
    ∃ (M : TuringMachine) (c : ℕ), 1 ≤ c ∧
      (∀ q a, (M.trans q a).1.1 ≠ 0) ∧
      ∀ j : ℕ, 1 ≤ j → ∃ b T : ℕ,
        ((tmStep M)^[T]) (tmInitConfig M j) = K4 M b ∧
        (∀ t ≤ T, (((tmStep M)^[t]) (tmInitConfig M j)).head ≤ c * j) ∧
        |(b : ℝ) - (j : ℝ) / r| ≤ 2:=by
 have _:=hr1;rcases h with ⟨M0,c0,hM0⟩;obtain ⟨m0,hm0⟩:=exists_nat_ge (4 / r)
 have hm0' : (4 : ℝ) ≤ r * 2 ^ m0:=(div_le_iff₀' hr0).mp (hm0.trans (mod_cast
  m0.lt_two_pow_self.le))
 let K0:=2 ^ (2 * m0 + 5);let mf (v : Fin 2 → ℕ):=(v 0).size + (2 * m0 + 4)
 have h2s (n : ℕ) : 2 ^ n.size ≤ 2 * n + 1:=by
  rcases eq_or_ne n.size 0 with h | h;· simp only[h,pow_zero,le_add_iff_nonneg_left,_root_.zero_le]
  have:2 ^ (n.size - 1) ≤ n:=not_lt.mp fun l=>(size_le.mpr l).not_gt (by omega)
  rw[show n.size = n.size - 1 + 1 by omega,pow_succ'];omega
 have hmf : Kc mf:=Kw (QO (KL 0)) (kJ _)
 have h2m : Kc fun v=>2 ^ mf v:=zt (kJ 2) hmf (2 * m0 + 8) fun v B hv=>by
  have h1:2 ^ (v 0).size < 2 ^ (B + 2):=(h2s _).trans_lt (by
   have:=hv 0;rw[pow_succ',pow_succ'];omega)
  dsimp[mf];rw[pow_add];exact (Nat.mul_lt_mul_of_pos_right h1 (by positivity)).trans_le (by
   rw[← pow_add];exact Kx (by rw[mul_add,add_mul];omega))
 let cK:=(c0 + 1) * K0;have c2:=KG (kJ c0) h2m
 let Sf (v : Fin 2 → ℕ):=if c0 * 2 ^ mf v ≤ cK * (v 1).size then c0 * 2 ^ mf v else 0
 have hqm:=Wn (jx (kJ M0.numStates) (kJ M0.numSyms) (kJ (qw M0)) hmf (wN c2 (KG
  (kJ cK) (QO (KL 1))) c2 (kJ 0)) fun _=>⟨cK + 1,_,_,fun v B hv=>⟨by
  have:=mul_le_mul_left cK (size_le.mpr (hv 1))
  rw[Nat.add_mul,Nat.one_mul,Nat.mul_add];split_ifs<;>omega,le_rfl,le_rfl⟩⟩) (kJ 1)
 rcases v0d (wC (KG (KL 0) h2m) hqm) with ⟨M,C,_,hno,hM⟩
 refine ⟨M,2 * C,by omega,hno,fun j hj=>?_⟩
 rcases hM j (2 * C * j) (by
  have:=le_mul_of_pos_right C hj;rw[mul_add,two_mul,add_mul];omega) with ⟨T,hT,hhd⟩
 set m:=j.size + (2 * m0 + 4);rcases hM0 m with ⟨qm,hcp,hqe⟩
 have hSe : Sf ![j,2 ^ j] = c0 * 2 ^ m:=if_pos (by
  change c0 * 2 ^ m ≤ cK * (2 ^ j).size;rw[Zf];dsimp[cK];have:2 ^ m ≤ K0 * (j + 1):=by
   have:=h2s j;have:K0 = 2 * 2 ^ (2 * m0 + 4):=pow_succ' 2 _
   rw[pow_add,‹K0 = _›,Nat.mul_right_comm];exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.mul_le_mul (Nat.le_succ c0) this).trans_eq (Nat.mul_assoc ..).symm)
 have hrm : (4 : ℝ) ≤ r * 2 ^ m:=by
  linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ m0 ≤ 2 ^ m by
   exact_mod_cast Kx (by omega)) hr0.le]
 have hqg : r * 2 ^ m / 2 ≤ qm:=by linarith [(abs_le.mp hqe).1]
 have hqr : (0 : ℝ) < qm:=by linarith
 have hqp : 0 < qm:=by exact_mod_cast hqr
 refine ⟨j * 2 ^ m / qm,T,by
  change _ = K4 M (j * 2 ^ m / (Q6 _ _ _ m (Sf ![j,2 ^ j]) - 1)) at hT
  rwa [hSe,(z9 M0 m _ qm).mp hcp,Nat.add_sub_cancel] at hT,hhd,?_⟩
 have hf1 : |((j * 2 ^ m / qm : ℕ) : ℝ) - j * 2 ^ m / qm| ≤ 1:=by
  simpa [cast_mul,cast_pow] using jo (j * 2 ^ m) qm hqp
 have hf2 : |j * 2 ^ m / qm - (j : ℝ) / r| ≤ 1:=by
  rw[show j * 2 ^ m / qm - (j : ℝ) / r = (j : ℝ) * (r * 2 ^ m - qm) / (qm * r) by
   field_simp,abs_div,abs_mul,abs_of_nonneg j.cast_nonneg,abs_of_pos (mul_pos hqr hr0),
    div_le_one (mul_pos hqr hr0),abs_sub_comm]
  have hgt:j * 2 ^ (2 * m0 + 4) ≤ (2 : ℝ) ^ m:=by
   exact_mod_cast (pow_add 2 j.size (2 * m0 + 4)) ▸ mul_le_mul_right _ j.lt_size_self.le
  have hr2:(16 : ℝ) ≤ r ^ 2 * (2 : ℝ) ^ (2 * m0):=by
   rw[mul_comm 2,pow_mul,← mul_pow]
   exact (by norm_num : (16 : ℝ) = 4 ^ 2) ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) hm0' 2
  have h1:=mul_le_mul_of_nonneg_left hgt (sq_nonneg r);rw[pow_add] at h1;norm_num at h1
  linarith [mul_le_of_le_one_right j.cast_nonneg hqe,mul_le_mul_of_nonneg_left hr2
   j.cast_nonneg,mul_le_mul_of_nonneg_right hqg hr0.le]
 linarith [abs_sub_le ((j * 2 ^ m / qm : ℕ) : ℝ) (j * 2 ^ m / qm) ((j : ℝ) / r)]
private lemma Ka :
    liouvilleNumber 4 ∈ Set.Icc (0 : ℝ) 1 ∧
      Transcendental ℚ (liouvilleNumber 4) ∧
      IsExpSpaceReal (liouvilleNumber 4):=by
 have h41 : (1 : ℝ) < 4:=by norm_num
 have hs1:=partialSum_add_remainder h41 1;have hrl:=remainder_lt' 1 h41
 simp only[partialSum,sum_range_succ,range_zero,sum_empty,factorial] at hs1 hrl
 norm_num at hs1 hrl;have:=remainder_pos h41 1
 refine ⟨⟨by linarith,by linarith⟩,fun ⟨p,hp0,hpe⟩=>by
  rcases jA hp0 with ⟨_,cs,_,hcn,hce⟩
  exact (liouville_liouvilleNumber (m:=4) (by norm_num)).transcendental ⟨∑ i ∈ range
   (p.natDegree + 1),monomial i (cs i),fun h0=>hcn (by
   simpa [finsetSum_coeff,coeff_monomial] using congrArg (·.coeff p.natDegree) h0),
   by simpa [map_sum,Algebra.algebraMap_eq_smul_one,hpe] using hce (liouvilleNumber 4)⟩,?_⟩
 let cf (m i : ℕ) : ℕ:=v1N 1 (fun t a=>if a * (t + 1) ≤ m + 1 then a * (t + 1) else m + 1) i
 have hcfe (m i) : cf m i = min i.factorial (m + 1):=by
  induction i with
  | zero=>simp only[Nat.rec_zero,Nat.factorial_zero,le_add_iff_nonneg_left,_root_.zero_le,
      inf_of_le_left,cf]
  | succ i ih =>
   rw[show cf m (i + 1) = min (cf m i * (i + 1)) (m + 1) from (min_def ..).symm,ih,
    Nat.factorial_succ,mul_comm (i + 1)]
   rcases le_total i.factorial (m + 1) with h | h <;>
    simp[h,le_mul_of_pos_right _ i.succ_pos,h.trans (le_mul_of_pos_right _ i.succ_pos)]
 have hcf : Kc (a:=4) fun y=>cf (y 0) (y 3) :=
  let ml:=KG (KL (5 : Fin 6)) (Kw (KL 4) (kJ 1))
  let m1:=Kw (KL (0 : Fin 6)) (kJ 1)
  zq (wN ml m1 ml m1) (KL 3) (kJ 1) 2 fun y B hy t _=>by
   change cf (y 0) t < _;rw[hcfe]
   have:2 * 2 ^ B ≤ 2 ^ (2 * (B + 1)):=by rw[← pow_succ'];exact Kx (by omega)
   have:=hy 0;have:=min_le_right t.factorial (y 0 + 1);omega
 have hd:=Wn (KL (a:=4) 0) (KG (kJ 2) hcf);have hpw:=jD hd 1
 let lF (v : Fin 3 → ℕ):=∑ i ∈ range (v 0),if 2 * cf (v 0) i ≤ v 0 then
  2 ^ (if v 0 - 2 * cf (v 0) i ≤ (v 1).size then v 0 - 2 * cf (v 0) i else 0) else 0
 have mlF : Kc lF:=qN (wN (KG (kJ 2) hcf) (KL 0) hpw (kJ 0)) (KL 0)
 rcases zi (WO (KL 0) (kJ 1) (kJ 1) mlF) with ⟨M,C,hMC⟩
 refine ⟨M,C,fun m=>⟨_,hMC m,?_⟩⟩;rcases m with _ | _ | m'
 · simpa [lF] using abs_le.mpr ⟨by linarith,by linarith⟩
 · simpa using abs_le.mpr ⟨by linarith,by linarith⟩
 set m:=m' + 2;classical
 have hex : ∃ t,m < 2 * factorial t:=⟨m,by have:=m.self_le_factorial;omega⟩
 set N:=find hex;have hNg : m < 2 * N.factorial:=find_spec hex
 have hNl (i) (hi : i < N) : 2 * i.factorial ≤ m:=not_lt.mp (find_min hex hi)
 have hNp : 1 ≤ N:=not_lt.mp fun h=>by simp[show N = 0 by omega] at hNg;omega
 let ac:=∑ i ∈ range N,2 ^ (m - 2 * i.factorial)
 have hoe : lF ![m,2 ^ m,2 ^ 2 ^ m] = ac:=by
   simp only[lF,Matrix.cons_val_zero,Matrix.cons_val_one,hcfe,Zf]
   refine (sum_subset (range_mono (find_min' hex (by have:=m.self_le_factorial;omega))) fun i _
    hi=>if_neg ?_).symm.trans (sum_congr rfl fun i hi=>?_)
   · have:=hNg.trans_le (mul_le_mul_left 2 (Nat.factorial_le (not_lt.mp (mem_range.not.mp hi))))
     rcases le_total i.factorial (m + 1) with h | h<;>simp[h]<;>omega
   · have:=hNl i (mem_range.mp hi)
     rw[min_eq_left (by omega),if_pos (by omega),if_pos (by omega)]
 rw[Matrix.cons_val_zero,if_neg (by omega),hoe];set k:=N - 1;have hk : k + 1 = N:=by omega
 have h4p (n) : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n):=by
   rw[show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,← pow_mul]
 have har : (ac : ℝ) = partialSum 4 k * 2 ^ m:=by
   simp only[ac,partialSum,hk,Nat.cast_sum,sum_mul,h4p];refine sum_congr rfl fun i hi=>?_
   rw[cast_pow,Nat.cast_ofNat,one_div_mul_eq_div,eq_div_iff (pow_pos two_pos _).ne',← pow_add,
    Nat.sub_add_cancel (hNl i (mem_range.mp hi))]
 rw[abs_sub_comm,show liouvilleNumber 4 * 2 ^ m - ac = remainder 4 k * 2 ^ m by
   rw[har,← partialSum_add_remainder h41 k];ring,
   abs_of_pos (mul_pos (remainder_pos h41 k) (pow_pos two_pos m))]
 have hr':=mul_lt_mul_of_pos_right (remainder_lt' k h41) (pow_pos two_pos m)
 rw[hk,h4p] at hr'
 have : (2 : ℝ) ^ m / 2 ^ (2 * N.factorial) ≤ 1 / 2:=(div_le_div_iff₀ (pow_pos two_pos _)
   two_pos).mpr (by rw[one_mul,← pow_succ];exact_mod_cast Kx hNg)
 linarith [show (1 - (1 : ℝ) / 4)⁻¹ * (1 / (2 : ℝ) ^ (2 * N.factorial)) * 2 ^ m = 4 / 3 * ((2 : ℝ)
   ^ m / 2 ^ (2 * N.factorial)) by ring]
private lemma kx (p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) :
    IsExpSpaceReal ((p : ℝ) / (q : ℝ)):=by
 have _:=hpq;rcases zi (wC (KG (kJ p) (KL (1 : Fin 3))) (kJ q)) with ⟨M,C,hMC⟩
 exact ⟨M,C,fun m=>⟨p * 2 ^ m / q,hMC m,by
  simpa [div_mul_eq_mul_div,cast_mul,cast_pow] using jo (p * 2 ^ m) q hq⟩⟩
private lemma Kr (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (halg : IsAlgebraic ℚ r) : IsExpSpaceReal r:=by
 let P:=minpoly ℚ r;set d:=P.natDegree;have hPi:=minpoly.irreducible halg.isIntegral
 have hd1 : 1 ≤ d:=minpoly.natDegree_pos halg.isIntegral
 have hP' : aeval r P.derivative ≠ 0:=fun h0=>(natDegree_le_of_dvd (minpoly.dvd ℚ r h0) fun hz
 =>by
  have hc:=congrArg (·.coeff (d - 1)) hz
  rw[coeff_derivative,coeff_zero,show d - 1 + 1 = d by omega] at hc
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hPi.ne_zero) (by positivity) hc).not_gt
  (natDegree_derivative_lt (by omega))
 rcases jA hPi.ne_zero with ⟨D,c0,hDp,_,hcP⟩
 let sg : ℤ:=if 0 < aeval r P.derivative then 1 else -1;let cs i : ℤ:=sg * c0 i
 let Qr (x : ℝ):=∑ i ∈ range (d + 1),(cs i : ℝ) * x ^ i
 have hQe (x) : Qr x = sg * D * aeval x P:=by
  simp only[Qr,cs,Int.cast_mul,mul_assoc,← mul_sum];rw[hcP]
 have hQ0 : Qr r = 0:=by rw[hQe,minpoly.aeval,mul_zero]
 set g : ℝ:=sg * D * aeval r P.derivative;have hgp : 0 < g:=by
  have hD:(0 : ℝ) < D:=by exact_mod_cast hDp
  dsimp[g,sg];split_ifs with h
  · simpa using mul_pos hD h
  · simpa using mul_neg_of_pos_of_neg hD (lt_of_le_of_ne (not_lt.mp h) hP')
 have hQd : HasDerivAt Qr g r:=by
  have e (f:Polynomial ℚ) (x : ℝ) : (f.map (algebraMap ℚ ℝ)).eval x = aeval x f:=by
   rw[eval_map,aeval_def]
  simpa [funext hQe,derivative_map,e] using ((P.map (algebraMap ℚ ℝ)).hasDerivAt r).const_mul
   ((sg : ℝ) * D)
 rcases Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hQd) (g / 2) (by
  linarith) with ⟨dl,hdl,hsl⟩
 have hsg (x) (hx : |x - r| < dl) : Qr x ≤ 0 ↔ x ≤ r:=by
  by_cases he : x = r;· simp only[he,hQ0,Std.le_refl]
  have hq:0 < Qr x / (x - r):=by
   linarith [(abs_lt.mp (show |Qr x / (x - r) - g| < g / 2 by
    simpa [slope_def_field,hQ0,dist_eq] using hsl he hx)).1]
  rw[show Qr x = (x - r) * (Qr x / (x - r)) from (mul_div_cancel₀ _ (sub_ne_zero.mpr he)).symm]
  exact ⟨fun h=>sub_nonpos.mp (nonpos_of_mul_nonpos_left h hq),
   fun h=>mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hq.le⟩
 obtain ⟨m0,hm0⟩:=exists_nat_gt (1 / dl);let a0:=⌊r * 2 ^ m0⌋₊
 have hmd : 1 / (2 : ℝ) ^ m0 < dl:=(div_lt_iff₀' (pow_pos two_pos _)).mpr <| (div_lt_iff₀ hdl).mp
  (hm0.trans (mod_cast m0.lt_two_pow_self))
 let pS (pos : Bool) (md p2 : ℕ):=∑ i ∈ range (d + 1),
  (if pos then (cs i).toNat else (-cs i).toNat) * (md ^ i * p2 ^ (d - i))
 have hpS (pos) {um up : (Fin 5 → ℕ) → ℕ} (u1 : Kc um) (u2 : Kc up) : Kc fun y=>pS pos (um
  y) (up y):=by
  dsimp only[pS];generalize d + 1 = k;induction k with
  | zero=>simpa using kJ 0
  | succ n ih=>simpa only [sum_range_succ] using Kw ih (KG (kJ _) (KG (Qx u1 n) (Qx
   u2 _)))
 let bSt (cp t a : ℕ) : ℕ :=
  let md:=2 * a + 1;let p2:=2 ^ (if m0 + t + 1 ≤ cp then m0 + t + 1 else 0)
  if pS true md p2 ≤ pS false md p2 then md else 2 * a
 have s1 : Kc (a:=5) _:=Kw (Kw (kJ m0) (KL 3)) (kJ 1);have hp2:=jD s1 1
 have a2 : Kc (a:=5) _:=KG (kJ 2) (KL 4);have md:=Kw a2 (kJ 1)
 let rcF (v : Fin 3 → ℕ) : ℕ :=
  v1N a0 (bSt (v 1).size) (if v 0 - m0 ≤ (v 1).size then v 0 - m0 else 0)
 have dm : Kc (a:=3) _:=Wn (KL 0) (kJ m0)
 have mrc : Kc rcF:=zq (wN (hpS true md hp2) (hpS false md hp2) md a2) (wN dm (QO
  (KL 1)) dm (kJ 0)) (kJ a0) (m0 + 3) fun v B hv t ht=>by
  have ha0:a0 < 2 ^ m0 + 1:=(floor_lt (mul_nonneg hr.1 (pow_nonneg zero_le_two _))).mpr
   (by push_cast;linarith [mul_le_of_le_one_left (pow_nonneg (zero_le_two (α:=ℝ)) m0) hr.2])
  have hb (k):v1N a0 (bSt (v 1).size) k < 2 ^ (m0 + 1 + k):=by
   induction k with
   | zero=>dsimp;rw[pow_succ'];linarith [@one_le_two_pow m0]
   | succ k ih =>
    set pr:=v1N a0 (bSt (v 1).size) k;have:pr < _:=ih;change bSt _ k pr < _
    rw[← add_assoc,pow_succ'];dsimp only[bSt];split_ifs<;>omega
  have:t ≤ B:=by have:=size_le.mpr (hv 1);split_ifs at ht<;>omega
  exact (hb t).trans_le (Kx (by rw[add_mul,mul_add];omega))
 rcases zi (wN (KL 0) (kJ m0) (wC (kJ a0) (zt (kJ 2) (Wn (kJ m0) (KL 0)) (m0
  + 1) fun v B _=>Wz (by have:=sub_le m0 (v 0);rw[mul_add];omega))) mrc) with ⟨M,C,hMC⟩
 refine ⟨M,C,fun m=>⟨⌊r * 2 ^ m⌋₊,?_,abs_le.mpr ⟨by
  linarith [lt_floor_add_one (r * 2 ^ m)],by linarith [floor_le (mul_nonneg hr.1 (by
   positivity : (0 : ℝ) ≤ 2 ^ m))]⟩⟩⟩
 suffices (if m ≤ m0 then a0 / 2 ^ (m0 - m) else rcF ![m,2 ^ m,2 ^ 2 ^ m]) = ⌊r * 2 ^ m⌋₊ from
  this ▸ hMC m
 by_cases hm : m ≤ m0
 · rw[if_pos hm];have h0 : 0 ≤ r * 2 ^ m0:=mul_nonneg hr.1 (pow_nonneg zero_le_two _)
   have he:r * 2 ^ m0 = r * 2 ^ m * (2:ℝ) ^ (m0 - m):=by
    rw[mul_assoc,← pow_add,Nat.add_sub_of_le hm]
   exact le_antisymm (Nat.le_of_lt_succ ((div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
     ((floor_lt h0).mpr
    (he ▸ by push_cast;exact mul_lt_mul_of_pos_right (lt_floor_add_one _) (pow_pos two_pos _)))))
    ((le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr ((le_floor_iff h0).mpr (he ▸ by
    push_cast;exact mul_le_mul_of_nonneg_right (floor_le (mul_nonneg hr.1 (pow_nonneg zero_le_two
      _))) (by
     positivity))))
 · simp only[hm,ite_false,rcF,Matrix.cons_val_zero,Matrix.cons_val_one,Zf,show m - m0 ≤ m
    + 1 by omega,ite_true]
   suffices ∀ t ≤ m - m0,v1N a0 (bSt (m + 1)) t = ⌊r * 2 ^ (m0 + t)⌋₊ by
    simpa [show m0 + (m - m0) = m by omega] using this (m - m0) le_rfl
   intro t;induction t with
   | zero=>intro _;rfl
   | succ t ih =>
    intro ht;set s:=m0 + t;set a:=⌊r * 2 ^ s⌋₊;set mc:=2 * a + 1
    simp only[v1N] at ih ⊢;rw[ih (by omega)];dsimp only[bSt]
    rw[show m0 + t + 1 = s + 1 by omega,if_pos (by omega : s + 1 ≤ m + 1)]
    set x:ℝ:=mc / 2 ^ (s + 1);have hp1:(0 : ℝ) < 2 ^ (s + 1):=by positivity
    have hfl:=floor_le (mul_nonneg hr.1 (show 0 ≤ (2:ℝ) ^ s by positivity))
    have hfh:=lt_floor_add_one (r * 2 ^ s)
    have hcl:|x - r| < dl:=((le_div_iff₀ hp1).mpr (by
     rw[← abs_of_pos hp1,← abs_mul,sub_mul,div_mul_cancel₀ _ hp1.ne',pow_succ']
     dsimp[mc];push_cast;exact abs_le.mpr ⟨by linarith,by linarith⟩)).trans_lt
     ((one_div_le_one_div_of_le (by positivity) (mod_cast Kx (by
      omega : m0 ≤ s + 1))).trans_lt hmd)
    have hpd:(pS true mc (2 ^ (s + 1)):ℝ) - pS false mc (2 ^ (s + 1)) = Qr x * 2 ^ (d * (s +
     1)):=by
     simp only[pS,Qr,ite_true,Bool.false_eq_true,ite_false,Nat.cast_sum,← sum_sub_distrib,
      sum_mul]
     refine sum_congr rfl fun i hi=>?_
     rw[cast_mul,cast_mul ((-cs i).toNat),← sub_mul,show ((cs i).toNat : ℝ) - (-cs i).toNat =
      cs i by exact_mod_cast (by omega : ((cs i).toNat : ℤ) - (-cs i).toNat = cs i),mul_assoc]
     congr 1
     push_cast;rw[← pow_mul,div_pow,← pow_mul,show d * (s + 1) = (s + 1) * i + (s + 1) * (d
      - i) by
      rw[← mul_add,Nat.add_sub_of_le (by have:=mem_range.mp hi;omega),mul_comm],pow_add,
       ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have hn_:0 ≤ r * 2 ^ (s + 1):=mul_nonneg hr.1 hp1.le
    have hif:pS true mc (2 ^ (s + 1)) ≤ pS false mc (2 ^ (s + 1)) ↔ mc ≤ ⌊r * 2 ^ (s + 1)⌋₊ :=
     by
     rw[← Nat.cast_le (α:=ℝ),← sub_nonpos,hpd,← zero_mul ((2 : ℝ) ^ (d * (s + 1))),
      mul_le_mul_iff_left₀ (by positivity),hsg x hcl,div_le_iff₀ hp1,le_floor_iff hn_]
    have:2 * a ≤ ⌊r * 2 ^ (s + 1)⌋₊:=(le_floor_iff hn_).mpr
     (by rw[pow_succ'];push_cast;linarith)
    have:⌊r * 2 ^ (s + 1)⌋₊ < 2 * a + 2:=(floor_lt hn_).mpr
     (by rw[pow_succ'];push_cast;linarith)
    rw[show m0 + (t + 1) = s + 1 by omega]
    split_ifs with hc<;>[have:=hif.mp hc;have:=mt hif.mpr hc]<;>omega
private def Qh (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1) - 1
private def WA (n : ℕ) : ℕ := ∑ k ∈ range n, if (n + 1) % 2 ^ (k + 1) = 0 then 1 else 0
private def Wh (n : ℕ) : ℕ := (n + 1) / 2 ^ WA n / 2
private lemma v0h (a b : ℕ) : WA (Qh a b) = a ∧ Wh (Qh a b) = b := by
 have he : Qh a b + 1 = 2 ^ a * (2 * b + 1):=Nat.sub_add_cancel (Nat.mul_pos (by positivity) (by
  omega))
 have ha : WA (Qh a b) = a:=by
  have hif (k):(2 ^ a * (2 * b + 1)) % 2 ^ (k + 1) = 0 ↔ k < a:=⟨fun h=>not_le.mp fun c =>
   by
   rcases Nat.dvd_of_mod_eq_zero h with ⟨u,hu⟩
   rw[show k + 1 = a + (k - a + 1) by omega,pow_add,pow_succ',mul_assoc,mul_assoc] at hu
   have:=mul_left_cancel₀ (by positivity : 2 ^ a ≠ 0) hu;omega,
   fun h=>Nat.mod_eq_zero_of_dvd ⟨2 ^ (a - k - 1) * (2 * b + 1),by
   rw[← mul_assoc,← pow_add,show k + 1 + (a - k - 1) = a by omega]⟩⟩
  unfold WA;simp only[he,hif];exact Zh _ _ (by
   have:=a.lt_two_pow_self.trans_le (le_mul_of_pos_right _ (by omega : 0 < 2 * b + 1));omega)
 exact ⟨ha,by unfold Wh;rw[ha,he,Nat.mul_div_cancel_left _ (by positivity)];omega⟩
private def qD (me e mk : ℕ) : ℕ := ∑ i ∈ range e, mk / 2 ^ i % 2 * 2 ^ (me - (4 * i + 3))
private def Wq (e mk : ℕ) : ℕ :=
 let r1:=Wh e;let r2:=Wh r1;let me:=4 * e + 5
 mk + (if qD me e mk + 3 ≤ Q6 (WA r1) (WA r2) (Wh r2) me (WA e * 2 ^ me) then 0 else 1) *
  2 ^ e
private def wV (n : ℕ) : ℕ := v1N 0 Wq n
private def W3 (e : ℕ) : ℕ := wV (e + 1) / 2 ^ e % 2
private lemma Zg (e : ℕ) : wV e < 2 ^ e ∧ W3 e ≤ 1 ∧ ∀ i < e, wV e / 2 ^ i % 2 = W3 i :=
 by
 have hl (n) : wV n < 2 ^ n:=by
  induction n with
  | zero=>simp only[wV,Nat.rec_zero,pow_zero,Order.lt_one_iff]
  | succ n ih =>
   change Wq n (wV n) < _;unfold Wq;dsimp only;rw[pow_succ'];split_ifs<;>omega
 refine ⟨hl e,by have:=mod_lt (wV (e + 1) / 2 ^ e) (by omega : 0 < 2);unfold W3;omega,?_⟩
 induction e with
 | zero=>simp only[not_lt_zero,IsEmpty.forall_iff,implies_true]
 | succ n ih =>
  intro i hi;rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h;· rfl
  change Wq n (wV n) / 2 ^ i % 2 = _;unfold Wq;dsimp only
  set d:=if qD (4 * n + 5) n (wV n) + 3 ≤ Q6 (WA (Wh n)) (WA (Wh (Wh n))) (Wh (Wh
   (Wh n))) (4 * n + 5) (WA n * 2 ^ (4 * n + 5)) then 0 else 1
  rw[show d * 2 ^ n = 2 ^ i * (2 * (d * 2 ^ (n - i - 1))) by
   rw[show 2 ^ n = 2 ^ (i + 1 + (n - i - 1)) from congrArg (2 ^ ·) (by omega),pow_add,
    pow_succ];ring,add_comm,mul_add_div (Nat.pow_pos (by omega)),mul_add_mod,ih i h]
private lemma K8 :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, IsComputableReal r ∧ ¬ IsExpSpaceReal r:=by
 let tm (e : ℕ) : ℝ:=W3 e / 2 ^ (4 * e + 3)
 let mj (e : ℕ) : ℝ:=1 / 8 * (1 / 16 : ℝ) ^ e
 have hnn (e) : 0 ≤ tm e:=by positivity
 have hle (e) : tm e ≤ mj e:=by
  have:(W3 e : ℝ) ≤ 1:=by exact_mod_cast (Zg e).2.1
  dsimp[tm,mj];rw[div_eq_mul_inv,pow_add,mul_inv,pow_mul,← inv_pow];norm_num
  linarith [mul_le_of_le_one_left (show (0 : ℝ) ≤ (16⁻¹ : ℝ) ^ e by positivity) this]
 have hsm : Summable mj:=(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
 have hs : Summable tm:=.of_nonneg_of_le hnn hle hsm
 have htl (N) : ∑' k,tm (k + N) ≤ 2 / 15 / 2 ^ (4 * N):=(((summable_nat_add_iff N).mpr
  hs).tsum_le_tsum (fun k=>hle (k + N)) ((summable_nat_add_iff N).mpr hsm)).trans_eq <| by
  simp_rw [mj,pow_add,← mul_assoc];rw[tsum_mul_right,tsum_mul_left,
   tsum_geometric_of_lt_one (by norm_num) (by norm_num),show ((1 : ℝ) / 16) ^ N = ((2 : ℝ) ^
   (4 * N))⁻¹ by rw[pow_mul,← inv_pow];norm_num];ring
 have hps (m n) (h : 4 * n ≤ m + 1) : ((∑ i ∈ range n,W3 i * 2 ^ (m - (4 * i + 3)) : ℕ) : ℝ) =
  (∑ i ∈ range n,tm i) * 2 ^ m:=by
  simp only[tm,Nat.cast_sum,sum_mul];refine sum_congr rfl fun i hi=>by
   rw[div_mul_eq_mul_div,eq_div_iff (by positivity),cast_mul,mul_assoc,cast_pow,
    Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel (by have:=mem_range.mp hi;omega)]
 let r : ℝ:=∑' e,tm e
 refine ⟨r,⟨tsum_nonneg hnn,by simpa using (htl 0).trans (by norm_num)⟩,?_,?_⟩
 · have p2 {k} {f : (Fin k → ℕ) → ℕ} (h : Wg f):=js (kJ 2) h
   have i4 {k} (i:Fin k):Wg _:=Kw (KG (kJ 4) (KL i)) (kJ 3)
   have uA {k} {f:(Fin k → ℕ) → ℕ} (hf:Wg f) : Wg fun y=>WA (f y):=by
    convert qN (WO (Ww (Kw (W7 hf) (kJ 1)) (p2 (Kw (KL (last k)) (kJ 1)))) (kJ
     0) (kJ 1) (kJ 0)) hf using 1
    ext;simp only[WA,sum_boole,Nat.cast_id,init_snoc,snoc_last]
   have uB {k} {f:(Fin k → ℕ) → ℕ} (hf:Wg f) : Wg fun y=>Wh (f y):=wC (wC (Kw hf
    (kJ 1)) (p2 (uA hf))) (kJ 2)
   have he:Wg (a:=4) _:=KL 2;have me:=Kw (KG (kJ 4) he) (kJ 5)
   have mpf:Wg (a:=4) fun y=>qD (4 * y 2 + 5) (y 2) (y 3):=qN (KG (Ww (wC (KL
    3) (p2 (KL 4))) (kJ 2)) (p2 (Wn (W7 me) (i4 4)))) he
   have hnx:Wg (a:=4) fun y=>Wq (y 2) (y 3):=Kw (KL 3) (KG (wN (Kw mpf (kJ
    3)) (jx (uA (uB he)) (uA (uB (uB he))) (uB (uB (uB he))) me (KG (uA he) (p2 me)) (by
    simp only[Bool.false_eq_true,Fin.isValue,Order.add_one_le_iff,
      IsEmpty.forall_iff])) (kJ 0) (kJ 1)) (p2 he))
   have mdg:Wg (a:=2) fun y=>W3 (y 1):=Ww (wC (jr hnx (Kw (KL 1) (kJ 1))
    (kJ 0)) (p2 (KL 1))) (kJ 2)
   let fn m:=∑ i ∈ range ((m + 1) / 4),W3 i * 2 ^ (m - (4 * i + 3))
   rcases v0q (f:=fn) (qN (KG mdg (p2 (Wn (KL 0) (i4 1)))) (wC (Kw (KL 0) (kJ
    1)) (kJ 4))) with ⟨M,hM⟩
   refine ⟨M,fun m=>⟨fn m,hM m,?_⟩⟩;set K:=(m + 1) / 4
   rw[abs_sub_comm,show r * 2 ^ m - fn m = (∑' k,tm (k + K)) * 2 ^ m by
    dsimp[r];rw[hps m K (by omega),← hs.sum_add_tsum_nat_add K];ring,
    abs_of_nonneg (mul_nonneg (tsum_nonneg fun _=>hnn _) (by positivity))]
   have hpw:(2:ℝ) ^ m ≤ 4 * 2 ^ (4 * K):=by
    have:(2 : ℝ) ^ m ≤ 2 ^ (4 * K + 2):=by exact_mod_cast Kx (by omega)
    rw[pow_add] at this;linarith
   have:=mul_le_mul (htl K) hpw (by positivity) (by positivity)
   rw[div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)] at this;linarith
 · rintro ⟨M,c,hM⟩
   obtain ⟨e,he⟩ : ∃ e,e = Qh c (Qh M.numStates (Qh M.numSyms (qw M))):=⟨_,rfl⟩
   obtain ⟨me,hme⟩ : ∃ me,me = 4 * e + 5:=⟨_,rfl⟩
   rcases hM me with ⟨q,hcp,her⟩;set pr:=qD me e (wV e)
   have hsp:r * 2 ^ me = pr + 4 * (W3 e:ℝ) + (∑' k,tm (k + (e + 1))) * 2 ^ me:=by
    dsimp[r];rw[← hs.sum_add_tsum_nat_add (e + 1),sum_range_succ,add_mul,add_mul];congr 2
    · rw[← hps me e (by omega)];exact_mod_cast sum_congr rfl fun i hi =>
       by rw[(Zg e).2.2 i (mem_range.mp hi)]
    · dsimp[tm];rw[div_mul_eq_mul_div,div_eq_iff (by positivity),show me = 4 * e + 3 + 2 by
       omega,pow_add];ring
   set tl:=(∑' k,tm (k + (e + 1))) * 2 ^ me
   have ht0:0 ≤ tl:=mul_nonneg (tsum_nonneg fun _=>hnn _) (by positivity)
   have ht1:tl ≤ 4 / 15:=by
    have h:=mul_le_mul_of_nonneg_right (htl (e + 1)) (show 0 ≤ (2:ℝ) ^ me by positivity)
    dsimp only[tl];rw[show me = 4 * (e + 1) + 1 by omega,pow_succ] at h ⊢
    rw[← mul_assoc (_ / _),div_mul_cancel₀ _ (by positivity)] at h;linarith
   have hde:W3 e = if pr + 2 ≤ q then 0 else 1:=by
    change Wq e (wV e) / 2 ^ e % 2 = _;unfold Wq
    have hu:WA e = c ∧ WA (Wh e) = M.numStates ∧ WA (Wh (Wh e)) = M.numSyms ∧ Wh (Wh
     (Wh e)) = qw M:=by simp only[he,v0h,and_self]
    simp only[hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,← hme,(z9 M me (c * 2 ^ me) q).mp hcp,
     mul_comm _ (2 ^ e),qa (Zg e).1];split_ifs<;>omega
   rcases abs_le.mp her with ⟨h1,h2⟩;rw[hsp,hde] at h1 h2;split_ifs at h1 h2 with hge
   · norm_num at h2;linarith [show (pr : ℝ) + 2 ≤ q by exact_mod_cast hge]
   · norm_num at h1;linarith [show (q : ℝ) ≤ (pr : ℝ) + 1 by
      exact_mod_cast (by omega : q ≤ _ + 1)]
private lemma Kf {r : ℝ} (hr1 : 1 < r) :
    ¬ IsRealizableExponent r:=by
 rintro ⟨_,_,_,_,_,w,φ,x,hw,hca,hcons,hwt,r0,_,hr0,_,hfr,_⟩
 rcases growth_linear_upper_bound hw hca hcons hwt with ⟨R,hlin⟩
 let K : ℝ:=r0 * (2 * R * r0 + width x + 2);have hK : 0 < K:=by positivity
 obtain ⟨n,hn⟩:=exists_nat_gt (max 1 (K ^ (1 / (r - 1))))
 have hn1 : (1 : ℝ) < n:=(le_max_left ..).trans_lt hn;have hml : K * n < (n : ℝ) ^ r:=by
  simpa [← rpow_mul hK.le,inv_mul_cancel₀ (sub_ne_zero.mpr hr1.ne'),rpow_one,sub_add_cancel,←
   rpow_add_one (by linarith : (n : ℝ) ≠ 0)] using mul_lt_mul_of_pos_right (rpow_lt_rpow (by
   positivity) ((le_max_right (1 : ℝ) _).trans_lt hn) (sub_pos.mpr hr1)) (by
   linarith : (0 : ℝ) < n)
 have : (n : ℝ) ^ r < powerGrowth r n:=by
  unfold powerGrowth;linarith [lt_floor_add_one (1 + (n : ℝ) ^ r)]
 have h2 : (powerGrowth r n : ℝ) ≤ r0 * (width x + 2 * R * (r0 * n)):=by
  exact_mod_cast (hfr n).trans (mul_le_mul_left r0 (hlin (r0 * n)))
 dsimp only[K] at hml;have hrp : (0 : ℝ) < r0:=Nat.cast_pos.mpr hr0
 nlinarith only [hml,this,h2,hrp,le_mul_of_one_le_right (width x).cast_nonneg hn1.le]
private def Kp (K B st s : ℕ) : ℕ := st / B ^ s % B / K
private def Qw (M K L B : ℕ) (y : ℤ → Fin K) (st : ℕ) : Prop := 0 < K ∧ (L + 1) * K ≤ B ∧ ∃ k ≤ M,
 st < B ^ k ∧ (∀ i j,i < k → j < k → Kp K B st i = Kp K B st j → i = j) ∧ ∀ s < k,1 ≤ Kp K B
 st s ∧ Kp K B st s ≤ L ∧ (y (Kp K B st s)).1 ≠ 0 ∧ st / B ^ s % B % K = (y (Kp K B st s)).1
private def Qu (M K L B : ℕ) (y : ℤ → Fin K) (st : ℕ) : Prop := Qw M K L B y st ∧ ∀ z : ℤ, (y
 z).1 ≠ 0 → ∃ s < M,1 ≤ Kp K B st s ∧ z = Kp K B st s
private lemma zr {K B k st s} (hB : 0 < B) (ht : st < B ^ k) (hs : k ≤ s) : Kp K B st s = 0 :=
 by simp only[Kp,div_eq_zero_iff.mpr (Or.inr (ht.trans_le (pow_le_pow_right hB hs))),Nat.zero_mod,
   Nat.zero_div]
private def Qc (M K B st p : ℕ) : ℕ := (List.range M).foldl (fun a s => if Kp K B st s = p then st
 / B ^ s % B % K else a) 0
private lemma jC {M K L B} {y : ℤ → Fin K} {st p} (h : Qw M K L B y st) (hp : 1 ≤ p) : Qc M K
 B st p = if ∃ s < M, Kp K B st s = p then (y p).1 else 0:=by
 rcases h with ⟨hK,hB,k,hk,ht,_,ho⟩;clear hk
 have : 0 < B:=lt_of_lt_of_le (by positivity) hB
 unfold Qc;induction M with | zero=>simp | succ n ih =>
 rw[range_succ,foldl_append,foldl_cons,foldl_nil,ih];by_cases e : Kp K B st n = p
 · rw[if_pos e,if_pos ⟨n,lt_succ_self n,e⟩,(ho n (not_le.mp fun c=>by
    rw[zr ‹_› ht c] at e;omega)).2.2.2,e]
 · rw[if_neg e];exact if_congr ⟨fun ⟨s,_,h⟩=>⟨s,by omega,h⟩,fun ⟨s,_,h⟩=>⟨s,
    lt_of_le_of_ne (by omega) fun r=>e (r ▸ h),h⟩⟩ rfl rfl
private def qY (M K B st p a : ℕ) : ℕ := if a = 0 then st else if Qc M K B st p = 0 then p * K + a
 + B * st else st
private lemma jn {M K L B} {y : ℤ → Fin K} {sf : Finset ℤ} (hcd : sf.card ≤ M) (hsf : ∀ z, (y z).1
 ≠ 0 → z ∈ sf) {st c : ℕ} (h : Qw M K L B y st) (c1 : 1 ≤ c) (cL : c ≤ L) :
  let u:=qY M K B st c (y c).1
  Qw M K L B y u ∧ ((y c).1 ≠ 0 → ∃ s < M,Kp K B u s = c) ∧ ∀ s < M,1 ≤ Kp K B st s → ∃ t <
   M,Kp K B u t = Kp K B st s:=by
 dsimp only;unfold qY;by_cases ha : (y c).1 = 0
 · rw[if_pos ha];exact ⟨h,fun n=>(n ha).elim,fun s l _=>⟨s,l,rfl⟩⟩
 rw[if_neg ha,jC h c1];by_cases hx : ∃ s < M,Kp K B st s = c
 · rw[if_pos hx,if_neg ha];exact ⟨h,fun _=>hx,fun s l _=>⟨s,l,rfl⟩⟩
 simp only[hx,ite_false];rcases h with ⟨hK,hB,k,hk,ht,hj,ho⟩
 have hd : c * K + (y c).1 < B:=by
  have:=(y c).2;have:=Nat.mul_le_mul_right K cL;rw[Nat.succ_mul] at hB;omega
 set u:=c * K + (y c).1 + B * st;have d0 : u / B ^ 0 % B = c * K + (y c).1:=by
   rw[pow_zero,Nat.div_one,add_mul_mod_self_left,mod_eq_of_lt hd]
 have p0 : Kp K B u 0 = c:=by
   rw[Kp,d0,mul_comm c,mul_add_div hK,div_eq_zero_iff.mpr (Or.inr (y c).2),add_zero]
 have ds (s) : u / B ^ (s + 1) = st / B ^ s:=by rw[pow_succ',← div_div_eq_div_mul,qa hd]
 have ps (s) : Kp K B u (s + 1) = Kp K B st s:=by simp only[Kp,ds]
 have ho' : ∀ s < k + 1,1 ≤ Kp K B u s ∧ Kp K B u s ≤ L ∧ (y (Kp K B u s)).1 ≠ 0 ∧ u / B ^ s %
   B % K = (y (Kp K B u s)).1
   | 0,_=>⟨p0 ▸ c1,p0 ▸ cL,p0.symm ▸ ha,by
    rw[d0,p0,add_comm,Nat.add_mul_mod_self_right,mod_eq_of_lt (y c).2]⟩
   | s + 1,_=>by simpa [ps,ds] using ho s (by omega)
 have hj' : ∀ i j,i < k + 1 → j < k + 1 → Kp K B u i = Kp K B u j → i = j
   | 0,0,_,_,_=>rfl
   | 0,j + 1,_,_,e=>(hx ⟨j,by omega,ps j ▸ p0 ▸ e.symm⟩).elim
   | i + 1,0,_,_,e=>(hx ⟨i,by omega,ps i ▸ p0 ▸ e⟩).elim
   | i + 1,j + 1,_,_,e=>congrArg (· + 1) (hj i j (by omega) (by omega) (by
    simpa [ps] using e))
 have hk' : k + 1 ≤ M:=(Fintype.card_fin (k + 1) ▸ Fintype.card_le_of_injective (fun i : Fin (k +
   1)=>(⟨_,hsf _ (ho' i.1 i.2).2.2.1⟩ : sf)) fun i j e=>Fin.ext (hj' i.1 j.1 i.2 j.2 (by
   simpa [Subtype.ext_iff] using e))).trans (by simpa)
 exact ⟨⟨hK,hB,k + 1,hk',by rw[pow_succ'];exact qO hd ht,hj',ho'⟩,fun _=>⟨0,by
   omega,p0⟩,fun s _ hp=>⟨s + 1,(Nat.succ_lt_succ (not_le.mp fun r=>by
   rw[zr (by omega) ht r] at hp;omega)).trans_le hk',ps s⟩⟩
private def QZ (M K B st : ℕ) : ℕ := (List.range M).foldl (fun a s => max a (Kp K B st s)) 0 +
 (List.range M).foldl (fun a s=>max a (if 1 ≤ Kp K B st s then B - Kp K B st s else 0)) 0 - B
private lemma v0U {M K L B} {y : ℤ → Fin K} {st} (h : Qu M K L B y st) (sf : Finset ℤ) (hne :
 sf.Nonempty) (hsf : ∀ z, z ∈ sf ↔ (y z).1 ≠ 0) : (QZ M K B st : ℤ) = sf.max' hne - sf.min' hne :=
 by
 rcases h with ⟨⟨hK,hB,k,hk,ht,_,ho⟩,hcv⟩
 have : 0 < B:=lt_of_lt_of_le (by positivity) hB
 have fm (m) (f : ℕ → ℕ) : (List.range m).foldl (fun a s=>max a (f s)) 0 = (range m).sup f:=by
  induction m with | zero=>simp | succ _ ih =>
   simp only[range_succ,foldl_append,ih,foldl_cons,max_comm,foldl_nil,range_add_one,sup_insert]
 have hP (s) (p : 1 ≤ Kp K B st s) : (Kp K B st s : ℤ) ∈ sf ∧ Kp K B st s < B:=by
  rcases ho s (not_le.mp fun c=>by rw[zr ‹_› ht c] at p;omega) with ⟨_,_,a,_⟩
  exact ⟨(hsf _).mpr a,lt_of_lt_of_le (by omega) ((Nat.le_mul_of_pos_right _ hK).trans hB)⟩
 rcases hcv _ ((hsf _).mp (max'_mem sf hne)) with ⟨s2,m2,_,_⟩
 rcases hcv _ ((hsf _).mp (min'_mem sf hne)) with ⟨s1,m1,p1,_⟩;have:=(hP s1 p1).2
 have u2 : (range M).sup (Kp K B st) = (sf.max' hne).toNat:=le_antisymm (Finset.sup_le fun s _
 =>if p : 1 ≤ Kp K B st s then by have:=le_max' sf _ (hP s p).1;omega else by omega) (by
  have:=le_sup (f:=Kp K B st) (mem_range.mpr m2);omega)
 let fn s:=if 1 ≤ Kp K B st s then B - Kp K B st s else 0
 have u1 : (range M).sup fn = B - (sf.min' hne).toNat:=le_antisymm (Finset.sup_le fun s _=>by
  dsimp[fn];split_ifs with p<;>[(have:=min'_le sf _ (hP s p).1;omega);omega]) (by
  have h1:fn s1 ≤ (range M).sup fn:=le_sup (mem_range.mpr m1)
  rw[show fn s1 = B - Kp K B st s1 from if_pos p1] at h1;omega)
 have:=min'_le sf _ (max'_mem sf hne);have:=(hP s2 (by omega)).1
 unfold QZ;rw[fm,fm];change (((range M).sup _ + (range M).sup fn - B : ℕ) : ℤ) = _;omega
private def Zl (M R K : ℕ) (tb : ℕ → ℕ) (B st a : ℕ) (u : ℕ × ℕ) : ℕ :=
 if 1 ≤ Kp K B st u.1 then let c:=Kp K B st u.1 + u.2
  let w:=(List.range (2 * R + 1)).foldl (fun w d =>
   w + (if 2 * R + 1 ≤ c + d then Qc M K B st (c + d - 2 * R) else 0) * K ^ d) 0
  qY M K B a c ((List.range (K ^ (2 * R + 1))).foldl (fun r i=>if w = i then tb i else r) 0)
 else a
private def zN (M R K : ℕ) (tb : ℕ → ℕ) (B st : ℕ) : ℕ := ((List.range M).product (List.range (2 *
 R + 1))).foldl (Zl M R K tb B st) 0
private lemma v0k {M R K L B tb} {y y' : ℤ → Fin K} {st} (hr : Qu M K L B y st) (hB : (L + 2 *
 R + 1) * K ≤ B) (sf : Finset ℤ) (hc : sf.card ≤ M) (hsf : ∀ z, (y' z).1 ≠ 0 → z ∈ sf) (hsp : ∀ z,
 (y' z).1 ≠ 0 → ∃ k, (y k).1 ≠ 0 ∧ k ≤ z ∧ z ≤ k + 2 * R) (hrl : ∀ c : ℕ, (y' c).1 = tb (∑ d ∈
 range (2 * R + 1), (y (c + d - 2 * R)).1 * K ^ d)) : Qu M K (L + 2 * R) B y' (zN M R K tb B
 st):=by
 rcases hr with ⟨ok_,hc_⟩
 have hwn (c m) : (List.range m).foldl (fun w d=>w + (if 2 * R + 1 ≤ c + d then Qc M K B st (c +
  d - 2 * R) else 0) * K ^ d) 0 = ∑ d ∈ range m,(y (c + d - 2 * R)).1 * K ^ d:=by
  induction m with | zero=>simp | succ n ih =>
   rw[range_succ,foldl_append,foldl_cons,foldl_nil,sum_range_succ,ih];congr 2;split_ifs
   · rw[jC ok_ (by omega)];split_ifs with hx
     · exact congrArg (fun z=>(y z).1) (by omega)
     · symm;by_contra hn;rcases hc_ _ hn with ⟨s,l,_,_⟩;exact hx ⟨s,l,by omega⟩
   · symm;by_contra hn;rcases hc_ _ hn with ⟨_,_,_,_⟩;omega
 have htb (w n) : (List.range n).foldl (fun r i=>if w = i then tb i else r) 0 = if w < n then tb
  w else 0:=by induction n with | zero=>simp | succ n ih =>
  rw[range_succ,foldl_append,foldl_cons,foldl_nil,ih];by_cases e : w = n<;>[simp
   [e];(split_ifs<;>first | rfl | omega)]
 rcases ok_ with ⟨hK,hB0,k0,_,ht0,_,ho0⟩;have : 0 < B:=lt_of_lt_of_le (by positivity) hB0
 have hls (ps : List (ℕ × ℕ)) (hm : ∀ u ∈ ps,u.1 < M ∧ u.2 < 2 * R + 1) :
  let r:=ps.foldl (Zl M R K tb B st) 0;Qw M K (L + 2 * R) B y' r ∧
   ∀ u ∈ ps,1 ≤ Kp K B st u.1 → (y' (Kp K B st u.1 + u.2 : ℕ)).1 ≠ 0 → ∃ s < M,Kp K B r s
    = Kp K B st u.1 + u.2:=by
  induction ps using reverseRecOn with
  | nil=>exact ⟨⟨hK,hB,0,zero_le _,by simp,by simp,by simp⟩,by simp⟩
  | append_singleton ps u ih =>
   rcases ih fun v hv=>hm v (by simp[hv]) with ⟨hl,cv⟩;have:=(hm u (by simp)).2
   dsimp only;rw[foldl_append,foldl_cons,foldl_nil];unfold Zl
   by_cases hp : 1 ≤ Kp K B st u.1;swap
   · rw[if_neg hp];exact ⟨hl,fun v hv pv nv=>(mem_append.mp hv).elim (cv v · pv nv) fun e =>
      by rw[List.mem_singleton.mp e] at pv;omega⟩
   have:=(ho0 u.1 (not_le.mp fun c=>by rw[zr ‹_› ht0 c] at hp;omega)).2.1
   rw[if_pos hp];dsimp only;rw[hwn,htb,if_pos (zk K _ _ (fun _ _=>(y _).2) hK),← hrl]
   rcases jn hc hsf hl (c:=Kp K B st u.1 + u.2) (by omega) (by omega) with ⟨hl',c',s'⟩
   exact ⟨hl',fun v hv pv nv=>(mem_append.mp hv).elim
     (fun m=>let ⟨s,l,e⟩:=cv v m pv nv;let ⟨t,l',e'⟩:=s' s l (by omega)
      ⟨t,l',e'.trans e⟩) fun e=>by rw[List.mem_singleton.mp e] at nv ⊢;exact c' nv⟩
 rcases hls _ fun u h=>⟨List.mem_range.mp (mem_product.mp h).1,List.mem_range.mp (mem_product.mp
  h).2⟩ with ⟨hl,cv⟩
 refine ⟨hl,fun z hz=>?_⟩;rcases hsp z hz with ⟨k,hk,_,_⟩
 rcases hc_ k hk with ⟨s,hs,hp,rfl⟩;set d:=(z - Kp K B st s).toNat
 have he : z = ((Kp K B st s + d : ℕ) : ℤ):=by omega
 rcases cv (s,d) (mem_product.mpr ⟨List.mem_range.mpr hs,List.mem_range.mpr (by omega)⟩) hp (he ▸
  hz) with ⟨t,ht,e⟩
 exact ⟨t,ht,(show 1 ≤ Kp K B st s + d by omega).trans_eq e.symm,he.trans (congrArg _ e.symm)⟩
private lemma v0T (M R K : ℕ) (tb : ℕ → ℕ) : (∀ {a} {b s p v : (Fin a → ℕ) → ℕ}, Kc b → Kc s →
 Kc p → Kc v → Kc fun x => qY M K (b x) (s x) (p x) (v x)) ∧ (∀ {a} {b s : (Fin a → ℕ) → ℕ},
 Kc b → Kc s → Kc fun x => QZ M K (b x) (s x)) ∧ ∀ {a} {b s : (Fin a → ℕ) → ℕ}, Kc b →
 Kc s → Kc fun x => zN M R K tb (b x) (s x):=by
 have fl {a α} (ls : List α) (fn : α → (Fin a → ℕ) → ℕ → ℕ) {z : (Fin a → ℕ) → ℕ} (hz : Kc z) (hf
  : ∀ e {r : (Fin a → ℕ) → ℕ},Kc r → Kc (fun x=>fn e x (r x))) : Kc fun x=>ls.foldl
  (fun r e=>fn e x r) (z x):=by
  induction ls using reverseRecOn<;>[exact hz;simpa using hf ‹_› ‹_›]
 have dg {a} (s) {b st : (Fin a → ℕ) → ℕ} (hb : Kc b) (hs : Kc st):=Ww (wC hs (Qx hb
  s)) hb
 have gp {a} (s) {b st : (Fin a → ℕ) → ℕ} (hb : Kc b) (hs : Kc st):=wC (dg s hb hs) (kJ
  K)
 have lk {a} {b st p : (Fin a → ℕ) → ℕ} (hb : Kc b) (hs : Kc st) (hp : Kc p) : Kc fun x =>
  Qc M K (b x) (st x) (p x):=fl (List.range M) _ (kJ 0) fun s {_} hr=>WO (gp s hb hs) hp
  (Ww (dg s hb hs) (kJ K)) hr
 have mI {a} {b st p v : (Fin a → ℕ) → ℕ} (hb : Kc b) (hs : Kc st) (hp : Kc p) (hv : Kc v)
  : Kc fun x=>qY M K (b x) (st x) (p x) (v x):=WO hv (kJ 0) hs (WO (lk hb hs hp)
  (kJ 0) (Kw (Kw (KG hp (kJ K)) hv) (KG hb hs)) hs)
 have mx {a} (g : ℕ → (Fin a → ℕ) → ℕ) (hg : ∀ s,Kc (g s)):=fl (List.range M) (fun s x r =>
  max r (g s x)) (kJ 0) fun s {_} hr=>by simpa only [← max_def] using wN hr (hg s) (hg s) hr
 refine ⟨mI,fun hb hs=>Wn (Kw (mx _ fun s=>gp s hb hs) (mx _ fun s=>wN (kJ 1) (gp s
  hb hs) (Wn hb (gp s hb hs)) (kJ 0))) hb,fun {_ b st} hb hs=>fl ((List.range M).product
  (List.range (2 * R + 1))) _ (kJ 0) fun u {_} ha=>?_⟩
 have hp:=gp u.1 hb hs;have hc:=Kw hp (kJ u.2);let cv x:=Kp K (b x) (st x) u.1 + u.2
 have wn:=fl (List.range (2 * R + 1)) (fun d x r=>r + (if 2 * R + 1 ≤ cv x + d then Qc M K (b
  x) (st x) (cv x + d - 2 * R) else 0) * K ^ d) (kJ 0) fun d {_} hr=>Kw hr (KG (wN (kJ
  (2 * R + 1)) (Kw hc (kJ d)) (lk hb hs (Wn (Kw hc (kJ d)) (kJ (2 * R)))) (kJ 0))
  (kJ (K ^ d)))
 exact wN (kJ 1) hp (mI hb ha hc (fl (List.range (K ^ (2 * R + 1))) _ (kJ 0) fun i {_} hr =>
  WO wn (kJ i) (kJ (tb i)) hr)) ha
private lemma v0w {r : ℝ} {g : ℕ → ℕ} (hr0 : 0 < r) (hr1 : r < 1) (he : AsympEquiv (powerGrowth
 r) g) : ∃ D : ℕ, 0 < D ∧ ∃ hT : ℕ → ℕ, (∀ W, (∀ n < hT W, ¬ W ≤ g n) ∧ W ≤ g (hT W)) ∧ ∀ j, D ≤ j →
 |((hT (2 ^ j)).size : ℝ) - j / r| ≤ D ∧ hT (2 ^ j) < 2 ^ (D * j) ∧ 1 ≤ hT (2 ^ j):=by
 classical
 rcases he with ⟨r0,s0,hr0',hs0,hfr,hgs⟩
 let nu W:=⌊((r0 * W : ℕ) : ℝ) ^ (1 / r)⌋₊ + 1
 have hnu (W) : W ≤ g (r0 * nu W):=Nat.le_of_mul_le_mul_left (((le_floor_iff (by
   positivity)).mpr (by
   have h1:=rpow_le_rpow (by positivity) (lt_floor_add_one (((r0 * W:ℕ):ℝ) ^ (1 / r))).le
    hr0.le
   rw[← rpow_mul (Nat.cast_nonneg _),one_div_mul_cancel hr0.ne',rpow_one] at h1
   dsimp only[nu];rw[Nat.cast_add,Nat.cast_one];linarith)).trans (hfr (nu W))) hr0'
 have hhx (W) : ∃ n,W ≤ g n:=⟨_,hnu W⟩;let hT W:=find (hhx W)
 obtain ⟨D1,hD1⟩:=exists_nat_gt (max (max ((r0 : ℝ) * ((r0 : ℝ) ^ (1 / r) + 1)) ((s0 : ℝ) * (2 *
  s0) ^ (1 / r))) (max (4 * s0) (1 / r)))
 let D:=2 * D1 + 8;have h1r : (1 : ℝ) ≤ 1 / r:=(one_le_div hr0).mpr hr1.le
 refine ⟨D,by omega,hT,fun W=>⟨fun _=>find_min (hhx W),find_spec (hhx W)⟩,fun j hj=>?_⟩
 set H:=hT (2 ^ j);simp only[max_lt_iff] at hD1;rcases hD1 with ⟨⟨hc0,hd0⟩,hs4,hrD⟩
 have hD2 : (D1 : ℝ) < 2 ^ (D1 : ℝ):=by rw[rpow_natCast];exact_mod_cast D1.lt_two_pow_self
 have hup : (H : ℝ) < 2 ^ ((j : ℝ) / r + D1):=by
  have hfl:(nu (2 ^ j) : ℝ) ≤ (r0 : ℝ) ^ (1 / r) * 2 ^ ((j : ℝ) / r) + 1:=by
   have h1:=floor_le (show 0 ≤ ((r0 * 2 ^ j:ℕ):ℝ) ^ (1 / r) by positivity)
   dsimp only[nu];rw[Nat.cast_add,Nat.cast_one]
   push_cast at h1 ⊢;rw[mul_rpow (by positivity) (by positivity),← rpow_natCast 2 j,←
    rpow_mul zero_le_two,mul_one_div] at h1 ⊢;linarith
  have p1:(1 : ℝ) ≤ 2 ^ ((j : ℝ) / r):=one_le_rpow one_le_two (by positivity)
  have p2:(H : ℝ) ≤ r0 * (nu (2 ^ j) : ℝ):=by exact_mod_cast find_min' (hhx _) (hnu _)
  rw[rpow_add two_pos];nlinarith only [p1,p2,mul_le_mul_of_nonneg_left hfl r0.cast_nonneg,
   mul_lt_mul_of_pos_left (hc0.trans hD2) (rpow_pos_of_pos two_pos ((j : ℝ) / r))]
 have hlo : (2 : ℝ) ^ ((j : ℝ) / r - D1) ≤ H:=by
  have h1:(2 : ℝ) ^ j ≤ s0 * (powerGrowth r (s0 * H) : ℝ):=by
   exact_mod_cast (find_spec (hhx (2 ^ j))).trans (hgs H)
  have h2:(powerGrowth r (s0 * H) : ℝ) ≤ ((s0 * H : ℕ) : ℝ) ^ r + 1:=by
   unfold powerGrowth;linarith [floor_le (by positivity : (0 : ℝ) ≤ 1 + ((s0 * H : ℕ) : ℝ) ^ r)]
  have h4s:4 * (s0 : ℝ) ≤ 2 ^ j:=hs4.le.trans (mod_cast (show D1 ≤ D by omega).trans
   (D.lt_two_pow_self.le.trans (Kx hj)))
  have h3:=rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity:(0 : ℝ) < 2 * s0)).mpr
   (by have:=mul_le_mul_of_nonneg_left h2 s0.cast_nonneg;linarith [mul_nonneg (rpow_nonneg (s0 *
     H).cast_nonneg r) s0.cast_nonneg] : (2 : ℝ) ^ j ≤ ((s0 * H : ℕ) : ℝ) ^ r * (2 * s0)))
     (one_div_nonneg.mpr hr0.le)
  rw[← rpow_mul (Nat.cast_nonneg _),mul_one_div_cancel hr0.ne',rpow_one,div_rpow (by positivity)
   (by positivity),← rpow_natCast 2 j,← rpow_mul zero_le_two,mul_one_div] at h3
  rw[rpow_sub two_pos];exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
   (hd0.trans hD2).le).trans (by
   rw[mul_comm (s0 : ℝ),div_mul_eq_div_div,div_le_iff₀ (mod_cast hs0)];push_cast at h3
   linarith)
 have hjr : (2 : ℝ) * D1 + 8 ≤ j:=by dsimp[D] at hj;exact_mod_cast hj
 have hHp : 1 ≤ H:=by
  exact_mod_cast (one_le_rpow one_le_two (by
    rw[div_eq_mul_one_div];linarith [le_mul_of_one_le_right j.cast_nonneg h1r])).trans hlo
 have rp {a b : ℝ} : (2 : ℝ) ^ a < 2 ^ b → a < b:=(rpow_lt_rpow_left_iff one_lt_two).mp
 have hhi:=rp <| lt_of_le_of_lt (by
  rw[rpow_natCast];exact_mod_cast show 2 ^ (H.size - 1) ≤ H from not_lt.mp fun h=>by
   have:=size_pos.mpr hHp;have:=size_le.mpr h;omega) hup
 rw[Nat.cast_sub (size_pos.mpr hHp),Nat.cast_one] at hhi
 have hli:=rp <| hlo.trans_lt (by rw[rpow_natCast];exact_mod_cast H.lt_size_self)
 have : (D : ℝ) = 2 * D1 + 8:=by dsimp[D];push_cast;linarith
 exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by
  exact_mod_cast (hup.trans_le (rpow_le_rpow_of_exponent_le one_le_two (by
   have:=mul_le_mul_of_nonneg_right hrD.le j.cast_nonneg
   have h2:=mul_le_mul_of_nonneg_right (show (D1:ℝ) + 1 ≤ D from by linarith) j.cast_nonneg
   rw[add_mul,one_mul] at h2;push_cast;rw[div_eq_mul_one_div,mul_comm (j : ℝ)]
   linarith))).trans_eq
     (rpow_natCast 2 (D * j)),hHp⟩
private lemma v0s {r : ℝ} {D C m b : ℕ} (hr0 : 0 < r) (hr1 : r < 1) (hb : 0 < b) (hCa : 4 * ((D :
 ℝ) + 2) ≤ r * 2 ^ C) (hse : |(b : ℝ) - (2 ^ (m + C) : ℕ) / r| ≤ D) :
 |(((2 * (2 ^ (m + C) * 2 ^ m) + b) / (2 * b) : ℕ) : ℝ) - r * 2 ^ m| ≤ 1:=by
 set j:=2 ^ (m + C);set ot:=(2 * (j * 2 ^ m) + b) / (2 * b)
 have h4j : 4 * ((D : ℝ) + 2) ≤ j:=hCa.trans ((mul_le_of_le_one_left (by positivity)
  hr1.le).trans (mod_cast Kx le_add_self))
 have hbp : (0 : ℝ) < b:=mod_cast hb
 have hbg : (j : ℝ) / (2 * r) ≤ b:=by
  have:(D : ℝ) ≤ (j : ℝ) / (2 * r):=(le_div_iff₀ (by positivity)).mpr (by
   linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) D) hr1.le])
  linarith [(abs_le.mp hse).1,show (j : ℝ) / r = 2 * ((j : ℝ) / (2 * r)) by ring]
 have hf1 : |(ot : ℝ) - j * 2 ^ m / b| ≤ 1 / 2:=by
  rcases ju (2 * (j * 2 ^ m) + b) (2 * b) (by omega) with ⟨l,u⟩
  rw[show ((2 * (j * 2 ^ m) + b : ℕ) : ℝ) / (2 * b : ℕ) = (j : ℝ) * 2 ^ m / b + 1 / 2 by
   push_cast;field_simp] at l u;exact abs_le.mpr ⟨by linarith,by linarith⟩
 have hf2 : |j * 2 ^ m / b - r * 2 ^ m| ≤ 1 / 2:=by
  rw[show j * 2 ^ m / b - r * 2 ^ m = r * 2 ^ m * (j / r - b) / b by
   field_simp,abs_div,abs_mul,abs_of_pos (by positivity),abs_of_pos hbp,div_le_iff₀ hbp,
   abs_sub_comm]
  have h2:r * 2 ^ m * D ≤ (j : ℝ) / (4 * r):=(le_div_iff₀ (by positivity)).mpr <| by
   have:4 * (D : ℝ) * (r * r) ≤ 2 ^ C:=(mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ hr1.le hr0.le hr1.le)).trans
    (by linarith [hCa.trans (mul_le_of_le_one_left (by positivity) hr1.le)])
   rw[show (j : ℝ) = (2 : ℝ) ^ m * 2 ^ C by dsimp[j];push_cast;rw[pow_add]]
   linarith [mul_le_mul_of_nonneg_left this (pow_nonneg (zero_le_two (α:=ℝ)) m)]
  linarith [mul_le_mul_of_nonneg_left hse (show 0 ≤ r * 2 ^ m by positivity),
   show (j : ℝ) / (4 * r) = (j : ℝ) / (2 * r) / 2 by rw[div_div];congr 1;ring]
 linarith [abs_sub_le (ot : ℝ) (j * 2 ^ m / b) (r * 2 ^ m)]
private lemma K6 (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : IsRealizableExponent r) : IsExpSpaceReal r:=by
 rcases eq_or_lt_of_le hr.1 with rfl | hr0
 · simpa using kx 0 1 (by omega) (by omega)
 rcases eq_or_lt_of_le hr.2 with rfl | hr1
 · simpa using kx 1 1 (by omega) (by omega)
 classical
 rcases h with ⟨A,_,_,_,_,w,G0,x0,hw,hca,hcons,hwt,r0,s0,hr0',hs0,hfr,hgs⟩
 have pg1 : 1 ≤ powerGrowth r 1:=by simp only[powerGrowth,Nat.cast_one,one_rpow,
   Nat.one_le_floor_iff,le_add_iff_nonneg_right,zero_le_one]
 set K:=card A;have hK0 : 0 < K:=not_le.mp fun _=>by
   have:Subsingleton A:=Fintype.card_le_one_iff_subsingleton.mp (by omega)
   have:=hfr 1;simp[growth,width,Subsingleton.elim _ (0 : A)] at this;omega
 let eA:=(equivFin A).trans (Equiv.swap (equivFin A 0) ⟨0,hK0⟩)
 have ez {a : A} : (eA a).1 = 0 ↔ a = 0:=⟨fun h=>eA.injective (Fin.ext (by
   simpa [eA] using h)),fun h=>by simp only[Fin.mk_zero',h,Equiv.trans_apply,
     Equiv.swap_apply_left,Fin.coe_ofNat_eq_mod,Nat.zero_mod,eA]⟩
 rcases (isCellularAutomaton_iff_hasRadius G0).mp hca with ⟨R,F0,hF0⟩
 have hF_ : F0 (fun _=>0) = 0:=by simpa [hF0] using congrFun (w3 hw hcons) 0
 set M:=(totalWeight w x0).toNat;have hMe : totalWeight w x0 = M:=(ENat.natCast_toNat
   hwt).symm
 have : 1 ≤ M:=not_lt.mp fun _=>by
   have:=hfr 1;rw[growth_eq_zero_of_weight_le_one hw ‹_›
    (by rw[hMe,show M = 0 by omega];simp only[CharP.cast_eq_zero,_root_.zero_le])] at this
   omega
 have hs0' (t) : ∃ s : Finset ℤ,s.Nonempty ∧ s.card ≤ M ∧ ∀ z,z ∈ s ↔ ((G0^[t]) x0) z ≠ 0:=by
   rcases kl hw ((kI hcons t x0).trans hMe) with ⟨s,m,c,
    u⟩
   exact ⟨s,nonempty_iff_ne_empty.mpr fun e=>by simp only[e,sum_empty] at u;omega,c,m⟩
 rcases hs0' 0 with ⟨sx,hsx,_,hxm⟩
 let zm:=sx.min' hsx;let W0:=(sx.max' hsx - zm).toNat + 1
 let sh (t : ℕ) : ℤ:=zm - 1 - t * R
 let Y (t : ℕ) (z : ℤ) : Fin K:=eA (((G0^[t]) x0) (z + sh t))
 have hsc (t) : ∃ s : Finset ℤ,s.Nonempty ∧ s.card ≤ M ∧ ∀ z,z ∈ s ↔ (Y t z).1 ≠ 0:=by
   rcases hs0' t with ⟨s,n,c,m⟩
   exact ⟨s.image (· - sh t),n.image _,card_image_le.trans c,fun z=>by
    simp only[mem_image,Y,ne_eq,ez,m];exact ⟨fun ⟨u,h,e⟩=>by
     rwa [← e,_root_.sub_add_cancel],fun h=>⟨_,h,add_sub_cancel_right ..⟩⟩⟩
 have hYs (t z) : Y (t + 1) z = eA (F0 fun i=>eA.symm (Y t (z + i.1 - 2 * R))):=by
   simp only[Y,iterate_succ_apply',hF0,Equiv.symm_apply_apply];congr 2;funext
   dsimp only[sh];rw[Nat.cast_succ,add_one_mul];exact congrArg _ (by omega)
 have hY' (t z) (h : (Y (t + 1) z).1 ≠ 0) : ∃ k,(Y t k).1 ≠ 0 ∧ k ≤ z ∧ z ≤ k + 2 * R:=by
   rw[hYs,ne_eq,ez] at h;by_contra hn;exact h (hF_ ▸ congrArg F0 (funext fun i =>
    eA.symm_apply_eq.mpr (Fin.ext (by
    simpa [eA] using not_not.mp fun h'=>hn ⟨z + i.1 - 2 * R,h',by omega,by
     have:=i.2;omega⟩))))
 have hYp (t) : ∀ z,(Y t z).1 ≠ 0 → 1 ≤ z:=by
   induction t with
   | zero=>intro z h;have:=min'_le sx _ ((hxm _).mpr (ez.not.mp h));dsimp[sh] at this;omega
   | succ t ih=>intro z h;rcases hY' t z h with ⟨k,hk,_,_⟩;have:=ih k hk;omega
 let tbl cd:=(eA (F0 fun i=>eA.symm ⟨cd / K ^ i.1 % K,mod_lt _ hK0⟩)).1
 have hYt (t) (n : ℕ) : (Y (t + 1) n).1 = tbl (∑ d ∈ range (2 * R + 1),(Y t (n + d - 2 * R)).1 * K
   ^ d):=by
   rw[hYs];exact congrArg (fun g=>(eA (F0 g)).1) (funext fun i=>congrArg eA.symm (Fin.ext
    (Qj K _ (fun d=>(Y t (n + d - 2 * R)).1) (fun _ _=>(Y t _).2) i.1 i.2).symm))
 rcases v0w hr0 hr1 ⟨r0,s0,hr0',hs0,hfr,hgs⟩ with ⟨D,hDp,hT,hTs,hDb⟩
 obtain ⟨C,hC0⟩:=exists_nat_ge (4 * (D + 2) / r)
 have hCa : 4 * ((D : ℝ) + 2) ≤ r * 2 ^ C:=(div_le_iff₀' hr0).mp (hC0.trans (mod_cast
   C.lt_two_pow_self.le))
 let C0:=(W0 + 2 * R + 8) * (K + 1);rcases v0T M R K tbl with ⟨mI,mW,mS⟩
 let st0 B:=(List.range W0).foldl (fun a i=>qY M K B a (i + 1) (Y 0 (i + 1)).1) 0
 have hs_ (B) (hB : C0 ≤ B) : Qu M K W0 B (Y 0) (st0 B):=by
   rcases hsc 0 with ⟨s0',_,hc0,hm0⟩
   have go (n) (hn:n ≤ W0) :
    let a:=(List.range n).foldl (fun a i=>qY M K B a (i + 1) (Y 0 (i + 1)).1) 0
    Qw M K W0 B (Y 0) a ∧ ∀ i < n,(Y 0 (i + 1)).1 ≠ 0 → ∃ s < M,Kp K B a s = i + 1:=by
    induction n with
    | zero =>
     exact ⟨⟨hK0,by dsimp[C0] at hB;exact (Nat.mul_le_mul (by omega) K.le_succ).trans hB,
      0,zero_le _,by simp,by simp,by simp⟩,by
      simp⟩
    | succ n ih =>
     rcases ih (by omega) with ⟨ok,cv⟩
     rcases jn hc0 (fun u=>(hm0 u).mpr) ok (c:=n + 1) (by omega) hn with ⟨ok',c',s'⟩
     dsimp only;rw[range_succ,foldl_append,foldl_cons,foldl_nil]
     exact ⟨ok',fun i hi h=>(Nat.lt_succ_iff_lt_or_eq.mp hi).elim
      (fun l=>let ⟨s,sl,e⟩:=cv i l h;let ⟨t,tl,e'⟩:=s' s sl (by omega)
       ⟨t,tl,e'.trans e⟩) fun e=>e ▸ c' (e ▸ h)⟩
   rcases go W0 le_rfl with ⟨ok,cv⟩;refine ⟨ok,fun z hz=>?_⟩
   have:=hYp 0 z hz;have:=le_max' sx _ ((hxm _).mpr (ez.not.mp hz))
   rcases cv (z - 1).toNat (by dsimp[W0,sh] at *;omega) (by convert hz;omega) with ⟨s,sl,e⟩
   exact ⟨s,sl,by dsimp[st0];omega,by dsimp[st0];omega⟩
 let tg (v : Fin 3 → ℕ):=v 2 ^ 2 ^ C;let lm v:=tg v ^ D;let bs v:=C0 * (lm v + 1)
 have htg : Kc tg:=Qx (KL 2) (2 ^ C);have hlm : Kc lm:=Qx htg D
 have hbs : Kc bs:=KG (kJ C0) (Kw hlm (kJ 1))
 have hm0 (k) : Kc fun v=>(List.range k).foldl (fun a i=>qY M K (bs v) a (i + 1) (Y 0 (i +
   1)).1) 0:=by
   induction k with
   | zero=>exact kJ 0
   | succ n ih=>simpa [range_succ] using mI hbs ih (kJ _) (kJ _)
 let lSt (v : Fin 3 → ℕ) (z : ℕ) :=
   let B:=bs v;if tg v ≤ QZ M K B (z / B) then z
   else let s':=zN M R K tbl B (z / B);if s' + 1 ≤ B ^ M then z % B + 1 + B * s' else z
 have hBl:=W7 (W7 hbs);have hz4 : Kc (a:=5) _:=KL (last 4)
 have s':=mS hBl (wC hz4 hBl)
 have mls : Kc (a:=5) fun y=>lSt (init (init y)) (y (last 4)):=wN (W7 (W7 htg))
   (mW hBl (wC hz4 hBl)) hz4 (wN (Kw s' (kJ 1)) (Qx hBl M) (Kw (Kw (Ww hz4 hBl)
   (kJ 1)) (KG hBl s')) hz4)
 set Kb:=C0 + D * 2 ^ C + 2
 let lpF (v : Fin 3 → ℕ):=v1N (bs v * st0 (bs v)) (fun _=>lSt v) (lm v)
 have mlp : Kc lpF:=zq mls hlm (KG hbs (hm0 W0)) ((M + 1) * Kb) fun v B hv k hk=>by
   simp only[init_snoc,snoc_last];have hBp:0 < bs v:=by dsimp[bs,C0];positivity
   have hbb:bs v < 2 ^ (Kb * (B + 1)):=by
    set E:=D * 2 ^ C * (B + 1)
    have:lm v < 2 ^ E:=(pow_lt_pow_left (pow_lt_pow_left (hv 2) (by positivity))
     hDp.ne').trans_le (by simp only[← pow_mul];exact Kx (by
      dsimp[E];linarith [Nat.mul_le_mul_left (D * 2 ^ C) B.le_succ,show B * 2 ^ C * D = D * 2
       ^ C * B by ring]))
    have:1 ≤ 2 ^ E:=one_le_two_pow
    exact (Nat.mul_lt_mul_of_lt_of_le C0.lt_two_pow_self (show lm v + 1 ≤ 2 ^ (E + 1) by
     rw[pow_succ'];omega) (by positivity)).trans_le
     (by rw[← pow_add];exact Kx (by dsimp[Kb,E];rw[add_mul,add_mul,mul_add C0];omega))
   have hb:∀ n ≤ lm v,
    let z:=v1N (bs v * st0 (bs v)) (fun _=>lSt v) n
    z % bs v ≤ n ∧ z / bs v < bs v ^ M:=by
    intro n;induction n with
    | zero =>
     intro _;dsimp only;exact ⟨by simp only[Nat.rec_zero,Nat.mul_mod_right,
       Std.le_refl],(Nat.mul_div_cancel_left _ hBp).symm ▸
      let ⟨⟨_,_,_,hk,ht,_⟩,_⟩:=hs_ _ (le_mul_of_pos_right C0 (succ_pos _))
      ht.trans_le (pow_le_pow_right hBp hk)⟩
    | succ n ih =>
     intro hn;rcases ih (by omega) with ⟨ht,hs⟩;dsimp only at ht hs ⊢
     have es:v1N (bs v * st0 (bs v)) (fun _=>lSt v) (n + 1) = lSt v (v1N (bs v * st0 (bs
      v)) (fun _=>lSt v) n):=rfl
     rw[es];generalize v1N (bs v * st0 (bs v)) (fun _=>lSt v) n = z at ht hs ⊢
     dsimp only[lSt];split_ifs
     · exact ⟨ht.trans n.le_succ,hs⟩
     · have hl:z % bs v + 1 < bs v:=by
        have:=Nat.mul_le_mul_right (lm v + 1)
         (show 8 ≤ C0 from le_trans (by omega) (Nat.le_mul_of_pos_right _ K.succ_pos))
        dsimp[bs] at *;omega
       simp only[add_mul_mod_self_left,mod_eq_of_lt hl,qa hl];omega
     · exact ⟨ht.trans n.le_succ,hs⟩
   have hs:=(hb k hk).2;generalize v1N (bs v * st0 (bs v)) (fun _=>lSt v) k = z at hs ⊢
   have hzl:z < bs v ^ (M + 1):=by
    rw[← div_add_mod z (bs v),add_comm,pow_succ'];exact qO (mod_lt z hBp) hs
   exact (hzl.trans (pow_lt_pow_left hbb (by omega))).trans_le (by
    rw[← pow_mul,mul_comm _ (M + 1),← mul_assoc])
 have msH:=QO (Ww mlp hbs)
 rcases zi (wC (Kw (KG (kJ 2) (KG (KG (kJ (2 ^ C)) (KL 1)) (KL 1))) msH) (KG
   (kJ 2) msH)) with ⟨Mt,Cs,hMC⟩
 refine ⟨Mt,Cs,fun m=>?_⟩;set j:=2 ^ (m + C)
 have h4j : 4 * ((D : ℝ) + 2) ≤ j:=hCa.trans ((mul_le_of_le_one_left (by positivity)
   hr1.le).trans (mod_cast Kx (le_add_self)))
 rcases hDb j (mod_cast (by linarith : (D : ℝ) ≤ j)) with ⟨hse,hHl,hHp⟩
 set H:=hT (2 ^ j);let vm : Fin 3 → ℕ:=![m,2 ^ m,2 ^ 2 ^ m]
 have hgv : tg vm = 2 ^ j:=by dsimp[tg,vm,j];rw[← pow_mul,pow_add]
 have hlv : lm vm = 2 ^ (D * j):=by dsimp[lm];rw[hgv,← pow_mul,mul_comm]
 obtain ⟨Bm,hBm⟩ : ∃ Bm,Bm = bs vm:=⟨_,rfl⟩
 have hBC : Bm = C0 * (2 ^ (D * j) + 1):=by simp only[hBm,hlv,bs]
 have hBp : 0 < Bm:=by rw[hBC];dsimp[C0];positivity
 have inv : ∀ n ≤ 2 ^ (D * j),
    let z:=v1N (Bm * st0 Bm) (fun _=>lSt vm) n
    z % Bm = min n H ∧ Qu M K (W0 + 2 * R * min n H) Bm (Y (min n H)) (z / Bm):=by
   intro n;induction n with
   | zero =>
    intro _;simpa [Nat.mul_div_cancel_left _ hBp] using hs_ Bm (hBC ▸ le_mul_of_pos_right C0
     (succ_pos _))
   | succ n ih =>
    intro hn;rcases ih (by omega) with ⟨ht,hrp⟩;dsimp only at ht hrp ⊢
    have es:v1N (Bm * st0 Bm) (fun _=>lSt vm) (n + 1) = lSt vm (v1N (Bm * st0 Bm) (fun _ =>
     lSt vm) n):=rfl
    rw[es];generalize v1N (Bm * st0 Bm) (fun _=>lSt vm) n = z at ht hrp ⊢
    rcases hsc (min n H) with ⟨sf,hne,_,hsf⟩
    have hwe:QZ M K Bm (z / Bm) = growth G0 x0 (min n H):=by
     rw[growth,← wx (-sh (min n H)),kT (s:=sf) (fun u=>(hsf
      u).trans (by simp only[ne_eq,ez,kC,sub_neg_eq_add,
        Y])) hne,← v0U hrp sf hne hsf,Int.toNat_natCast]
    dsimp only[lSt];rw[hgv,← hBm,hwe];by_cases hl : n < H
    · rw[min_eq_left hl.le] at ht hrp ⊢
      rw[if_neg ((hTs (2 ^ j)).1 _ hl),min_eq_left hl]
      have hBn:(W0 + 2 * R * n + 2 * R + 1) * K ≤ Bm ∧ n + 1 < Bm:=by
       have h1:W0 + 2 * R * n + 2 * R + 1 ≤ (W0 + 2 * R + 8) * (2 ^ (D * j) + 1) :=
        le_trans (by have:(W0 + 2 * R + 8) * (n + 1) =
          W0 * n + W0 + 2 * R * n + 2 * R + 8 * n + 8:=(by
            simp only[Nat.add_mul,Nat.mul_add];omega);omega)
        (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hn))
       rw[hBC];exact ⟨(Nat.mul_le_mul h1 K.le_succ).trans_eq (Nat.mul_right_comm ..),
        (Nat.lt_succ_of_le hn).trans_le (Nat.le_mul_of_pos_left _ (by dsimp[C0];positivity))⟩
      rcases hsc (n + 1) with ⟨sf',_,hc,hm⟩
      have hr':Qu M K (W0 + 2 * R * (n + 1)) Bm (Y (n + 1)) (zN M R K tbl Bm (z / Bm)):=by
       rw[show W0 + 2 * R * (n + 1) = W0 + 2 * R * n + 2 * R from (by rw[Nat.mul_succ];omega)]
       exact v0k hrp hBn.1 sf' hc (fun u=>(hm u).mpr) (hY' n) (hYt n)
      rw[if_pos (show _ + 1 ≤ Bm ^ M from let ⟨⟨_,_,_,hk,ht,_⟩,_⟩:=hr'
       ht.trans_le (pow_le_pow_right hBp hk)),ht,add_mul_mod_self_left,
       mod_eq_of_lt hBn.2,qa hBn.2]
      exact ⟨rfl,hr'⟩
    · rw[min_eq_right (by omega : H ≤ n)] at ht hrp ⊢
      rw[if_pos (hTs (2 ^ j)).2,min_eq_right (by omega)];exact ⟨ht,hrp⟩
 set b:=H.size;set ot:=(2 * (j * 2 ^ m) + b) / (2 * b);refine ⟨ot,?_,?_⟩
 · convert hMC m using 1
   have hi:(lpF vm % Bm).size = b:=congrArg Nat.size
    (by dsimp only[lpF];rw[← hBm,hlv];exact (inv _ le_rfl).1.trans (min_eq_right hHl.le))
   change ot = (2 * (2 ^ C * 2 ^ m * 2 ^ m) + (lpF vm % bs vm).size) / (2 * (lpF vm % bs vm).size)
   rw[← hBm,hi,← pow_add,add_comm C]
 exact v0s hr0 hr1 (size_pos.mpr hHp) hCa hse
end
section
open Function Finset
private def Wp {A : Type*} [Zero A] [DecidableEq A] (a : A) : ℕ := if a = 0 then 0 else 1
private lemma zQ {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b:=h ∘ congrArg Fin.val
private lemma ZG {B : Type*} (f : B → ℕ∞) : Summable f :=
 ⟨_,tendsto_atTop_iSup fun _ _=>sum_le_sum_of_subset⟩
private lemma Je {A : Type*} [Zero A] {w : A → ℕ} (hw : w 0 = 0) {x : ℤ → A} (s : Finset ℤ)
   (hs : ∀ n, x n ≠ 0 → n ∈ s) : totalWeight w x = ((∑ n ∈ s, w (x n) : ℕ) : ℕ∞):=by
 rw[totalWeight,tsum_eq_sum fun n h=>by
   rw[Classical.not_not.mp (mt (hs n) h),hw,Nat.cast_zero],Nat.cast_sum]
private lemma ZQ {A : Type*} [Zero A] {x : ℤ → A} {s : Finset ℤ} (hs : ∀ n, n ∈ s ↔ x n ≠ 0)
   {l0 l1 u0 u1 : ℤ} (ha : l1 ∈ s) (hb : u0 ∈ s) (hl : ∀ n ∈ s, l0 ≤ n) (hu : ∀ n ∈ s, n ≤ u1) :
   (u0 - l1).toNat ≤ width x ∧ width x ≤ (u1 - l0).toNat:=by
 have ne : s.Nonempty:=⟨l1,ha⟩;set d:=(s.max' ne - s.min' ne).toNat
 let P k:=∃ m n,x m ≠ 0 ∧ x n ≠ 0 ∧ k = (m - n).toNat
 have hm : P d:=⟨_,_,(hs _).mp (s.max'_mem ne),(hs _).mp (s.min'_mem ne),rfl⟩
 have hM k : P k → k ≤ d:=fun ⟨m,n,a,b,_⟩=>by
   have:=s.le_max' m ((hs m).mpr a);have:=s.min'_le n ((hs n).mpr b);omega
 have : width x = d:=le_antisymm (csSup_le ⟨d,hm⟩ hM) (le_csSup ⟨d,hM⟩ hm)
 have:=s.min'_le l1 ha;have:=s.le_min' ne l0 hl
 have:=s.le_max' u0 hb;have:=s.max'_le ne u1 hu;omega
private def z6 (d : ℕ) (hd : 0 < d) : ℤ × Fin d ≃ ℤ :=
 have p : (0 : ℤ) < d:=by positivity
 ⟨fun q=>q.1 * d + q.2.1,fun n=>(n / d,⟨(n % d).toNat,by
   have:=Int.emod_nonneg n p.ne';have:=Int.emod_lt_of_pos n p;omega⟩),fun ⟨_,j⟩=>by
   have b:(j.1:ℤ) < d:=by exact_mod_cast j.2
   ext<;>simp[add_comm _ (j.1 : ℤ),Int.add_mul_ediv_right _ _ p.ne',
     Int.ediv_eq_zero_of_lt j.1.cast_nonneg b,Int.emod_eq_of_lt j.1.cast_nonneg b],fun n=>by
   dsimp;rw[Int.toNat_of_nonneg (Int.emod_nonneg n p.ne'),mul_comm]
   exact Int.mul_ediv_add_emod n d⟩
private noncomputable def Jg {B : Type} [Fintype B] [DecidableEq B] (f g : B → B) :
   Equiv.Perm B :=
 let S:=univ.filter fun x=>g (f x) = x;let T:=S.image f
 let e : {x // x ∉ S} ≃ {y // y ∉ T}:=Fintype.equivOfCardEq (by
   simp only[Fintype.card_subtype_compl,Fintype.card_coe,T];rw[card_image_of_injOn
     fun a ha b hb h=>by rw[← (mem_filter.mp ha).2,h,(mem_filter.mp hb).2]])
 ⟨fun x=>if h : x ∈ S then f x else (e ⟨x,h⟩).1,
  fun y=>if h : y ∈ T then g y else (e.symm ⟨y,h⟩).1,
  fun x=>by by_cases h : x ∈ S <;>
    [simp only[h,↓reduceDIte,mem_image_of_mem f h,(mem_filter.mp h).2,T];simp only[h,↓reduceDIte,
      (e ⟨x,h⟩).2,Subtype.coe_eta,Equiv.symm_apply_apply]],
  fun y => if h : y ∈ T then by rcases mem_image.mp h with ⟨x, hx, rfl⟩
                                simp only[h,↓reduceDIte,(mem_filter.mp hx).2,hx]
    else by simp only[h,↓reduceDIte,(e.symm ⟨y,h⟩).2,Subtype.coe_eta,Equiv.apply_symm_apply]⟩
private noncomputable def zS {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
   (m : A → B) (f g : A → A) (b : B) : Equiv.Perm {a : A // m a = b} :=
 Jg (fun x=>if h : m (f x.1) = b then ⟨f x.1,h⟩ else x)
   fun y=>if h : m (g y.1) = b then ⟨g y.1,h⟩ else y
private noncomputable def J7 {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
   (m : A → B) (f g : A → A) : Equiv.Perm A :=
 ((Equiv.sigmaFiberEquiv m).symm.trans (Equiv.sigmaCongrRight (zS m f g))).trans
   (Equiv.sigmaFiberEquiv m)
private lemma q1h {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (m : A → B)
   (f g : A → A) {a : A} (hm : m (f a) = m a) (hi : g (f a) = a) : J7 m f g a = f a:=by
 change (zS m f g (m a) ⟨a,rfl⟩).1 = f a;unfold zS Jg;dsimp
 rw[dif_pos (mem_filter.mpr ⟨mem_univ _,by simp only[dif_pos hm,hi];rfl⟩),dif_pos hm]
private abbrev QC {A : Type*} [TopologicalSpace A] (w : A → ℕ) (F : (ℤ → A) → ℤ → A) :=
 IsCellularAutomaton F ∧ IsConservative w F ∧ IsReversible F
private lemma ZP {A : Type*} [TopologicalSpace A] {w : A → ℕ} {F G : (ℤ → A) → ℤ → A}
   (hF : QC w F) (hG : QC w G) : QC w (G ∘ F) :=
 ⟨⟨hG.1.1.comp hF.1.1,fun _=>by simp only[comp_apply,hF.1.2,hG.1.2]⟩,
  fun x=>(hG.2.1 (F x)).trans (hF.2.1 x),hG.2.2.comp hF.2.2⟩
private def qc {A : Type*} [Zero A] [DecidableEq A] (P : A → Bool) (g : A → A) (a b c e : A) :=
 ((P b && decide (c = 0)) || (decide (b = 0) && P (g c))) && !P a && !P (g e)
private def WB {A : Type*} [Zero A] [DecidableEq A] (d : ℤ) (P : A → Bool) (g : A → A)
   (x : ℤ → A) (n : ℤ) : A :=
 g (if qc P g (x (n - d)) (x n) (x (n + d)) (x (n + 2 * d)) then g (x (n + d))
    else if qc P g (x (n - 2 * d)) (x (n - d)) (x n) (x (n + d)) then g (x (n - d)) else x n)
private abbrev J9 {A : Type*} [Zero A] (P : A → Bool) (g : A → A) :=
 Involutive g ∧ g 0 = 0 ∧ P 0 = false ∧ (∀ a,P a = true → P (g a) = false) ∧
   ∀ a,P a = false → P (g a) = false → g a = a
private lemma ZL {A : Type*} [Zero A] [DecidableEq A] [TopologicalSpace A]
   [DiscreteTopology A] (d : ℤ) {P : A → Bool} {g : A → A} (hv : J9 P g) :
   QC (Wp (A := A)) (WB d P g) ∧ ∀ x r p, (∀ m, P (g (x (r + m * d))) = false) →
     (∀ m, P (x (r + m * d)) = true → m = p) → x (r + (p + 1) * d) = 0 → ∀ q,
     WB d P g x (r + q * d) = if P (x (r + p * d)) then
       if q = p + 1 then x (r + p * d) else if q = p then 0 else x (r + q * d)
     else x (r + q * d):=by
 rcases hv with ⟨gi,z0,p0,dj,fx⟩
 let ac (x : ℤ → A) i:=qc P g (x (i - d)) (x i) (x (i + d)) (x (i + 2 * d))
 let sw (x : ℤ → A) n :=
   if ac x n then g (x (n + d)) else if ac x (n - d) then g (x (n - d)) else x n
 have mvE x n : WB d P g x n = g (sw x n):=by simp only[WB,sw,ac,sub_add_cancel,
   show n - d - d = n - 2 * d by omega,show n - d + 2 * d = n + d by omega]
 have d1 {a} (h : P (g a) = true) : P a = false:=by simpa [gi a] using dj _ h
 have af {x i} (h : ac x i = true) : ((P (x i) ∧ x (i + d) = 0) ∨ (x i = 0 ∧ P (g (x (i + d))))) ∧
   P (x (i - d)) = false ∧ P (g (x (i + 2 * d))) = false:=by
   simpa [ac,qc,and_assoc] using h
 have dis x i (h : ac x i = true) : ac x (i + d) = false:=by
   rcases af h with ⟨⟨_,b⟩ | ⟨_,b⟩,_,r⟩ <;>
     [simp[ac,qc,show i + d + d = i + 2 * d by omega,b,p0,r];
      simp[ac,qc,d1 b,show x (i + d) ≠ 0 from fun e=>by simp[e,z0,p0] at b]]
 have hP x i : (ac x i = false → P (sw x i) = P (x i)) ∧
   (ac x (i - d) = false → P (g (sw x i)) = P (g (x i))) :=
   ⟨fun h => by cases c : ac x (i - d); · simp [sw,h,c]
                rcases (af c).1 with ⟨_,_⟩ | ⟨_,_⟩<;>simp_all [sw],
    fun h=>by cases c : ac x i<;>[simp[sw,c,h];
      rcases (af c).1 with ⟨_,_⟩ | ⟨_,_⟩<;>simp_all [sw,gi _]]⟩
 have s2 i : i + 2 * d - d = i + d:=by omega
 have imp x i (h : ac x i = true) : ac (sw x) i = true:=by
   rcases af h with ⟨⟨a,b⟩ | ⟨a,b⟩,l,r⟩<;>simp[ac,qc,show sw x i = g (x (i + d)) from
     if_pos h,show sw x (i + d) = g (x i) by simp only[dis x i h,Bool.false_eq_true,↓reduceIte,
       add_sub_cancel_right,h,sw],gi _,a,b,z0,((hP x _).1
       (Bool.eq_false_iff.mpr fun c=>by simpa [h] using dis x _ c)).trans l,
     ((hP x _).2 (s2 i ▸ dis x i h)).trans r]
 have hid x i : ac (sw x) i = ac x i:=by
   cases h : ac x i;swap;· exact imp x i h
   cases p : ac x (i - d);swap;· exact sub_add_cancel i d ▸ dis _ _ (imp x _ p)
   cases q : ac x (i + d);swap
   · exact Bool.eq_false_iff.mpr fun y=>by simpa [imp x _ q] using dis _ i y
   dsimp only[ac,qc];rw[show sw x i = x i by simp only[h,Bool.false_eq_true,↓reduceIte,p,sw],
     show sw x (i + d) = x (i + d) by simp only[q,Bool.false_eq_true,↓reduceIte,
       add_sub_cancel_right,h,sw],(hP x _).1 p,(hP x _).2 (s2 i ▸ q)]
   exact h
 let ev x n:=if ac x n then n + d else if ac x (n - d) then n - d else n
 have se x n : ev x (ev x n) = n ∧ sw x (ev x n) = if ac x n || ac x (n - d) then g (x n) else x n
  :=by
   cases a : ac x n<;>[cases b : ac x (n - d);skip]<;>simp[ev,sw,dis x n, *]
 let R:=2 * d.natAbs
 have ix (c : Fin 5) : 0 ≤ (R : ℤ) + (c.1 - 2) * d ∧ ((R : ℤ) + (c.1 - 2) * d).toNat < 2 * R + 1
  :=by
   have:|((c.1 : ℤ) - 2) * d| ≤ R:=by
     rw[abs_mul];dsimp[R];push_cast
     exact mul_le_mul_of_nonneg_right
       (abs_le.mpr (by have:=c.2;omega : (-2 : ℤ) ≤ c.1 - 2 ∧ (c.1 : ℤ) - 2 ≤ 2)) (abs_nonneg d)
   rw[abs_le] at this;omega
 have hr : HasRadius R (WB d P g):=⟨fun w=>let r c:=w ⟨_,(ix c).2⟩
     g (if qc P g (r 1) (r 2) (r 3) (r 4) then g (r 3)
        else if qc P g (r 0) (r 1) (r 2) (r 3) then g (r 1) else r 2),fun x n=>by
   let er (c : Fin 5) k (h : n + (c.1 - 2) * d = k) : x (n - R + ((R + (c.1 - 2) * d).toNat : ℤ))
     = x k:=congrArg x (by have:=(ix c).1;omega)
   simp only[WB,er 0 (n - 2 * d) (by dsimp;omega),er 1 (n - d) (by dsimp;omega),
     er 2 n (by dsimp;omega),er 3 (n + d) (by dsimp;omega),er 4 (n + 2 * d) (by dsimp)]⟩
 refine ⟨⟨ko hr,fun x=>?_,by
   rw[show WB d P g = (fun y n=>g (y n)) ∘ sw from funext fun y=>funext (mvE y)]
   refine (Involutive.bijective fun y=>funext fun n=>gi (y n)).comp (Involutive.bijective
     fun x=>funext fun n=>?_)
   have h:=(se x n).2;change (if ac (sw x) n then _ else _) = _;rw[hid,hid]
   cases a : ac x n<;>[cases b : ac x (n - d);skip]<;>simp_all [ev,gi _]⟩,
   fun x r p h1 hu hz q=>?_⟩
 · rw[totalWeight,← (Involutive.toPerm (ev x) fun n=>(se x n).1).tsum_eq]
   refine tsum_congr fun n=>congrArg _ ?_;change Wp (WB d P g x (ev x n)) = _
   rw[mvE,(se x n).2];cases ac x n || ac x (n - d)<;>simp[gi _,Wp,
     show g (x n) = 0 ↔ x n = 0 from ⟨fun h=>by rw[← gi (x n),h,z0],fun h=>h ▸ z0⟩]
 · have ne m (hm : m ≠ p) : P (x (r + m * d)) = false:=Bool.eq_false_iff.mpr (hm ∘ hu m)
   have ha m:ac x (r + m * d) = (P (x (r + p * d)) && decide (m = p)):=by
     simp only[ac,qc,show r + m * d - d = r + (m - 1) * d by rw[sub_mul,one_mul];omega,show
       r + m * d + d =
       r + (m + 1) * d by rw[add_mul,one_mul];omega,show r + m * d + 2 * d = r + (m + 2) * d by
         rw[add_mul];omega,h1]
     by_cases em : m = p<;>simp[em,hz,ne,show p - 1 ≠ p by omega]
   simp only[mvE,sw,show r + q * d - d = r + (q - 1) * d by rw[sub_mul,one_mul];omega,
     show r + q * d + d = r + (q + 1) * d by rw[add_mul,one_mul];omega,ha];cases hp : P (x (r
       + p * d))
   · simp[fx _ (Bool.eq_false_iff.mpr fun h=>by simp[hu q h,hp] at h) (h1 q)]
   · by_cases c1 : q = p + 1;· simp[c1,gi _]
     by_cases c2 : q = p<;>simp[c1,c2,hz,z0,show q - 1 ≠ p by omega,fx _ (ne q _) (h1 q)]
private lemma q0n {A : Type} [Finite A] [Zero A] [DecidableEq A] [TopologicalSpace A]
   [DiscreteTopology A] {F : (ℤ → A) → ℤ → A} {x : ℤ → A} {f : ℕ → ℕ} (hfm : Monotone f)
   (hf1 : 1 ≤ f 0) (hok : QC (Wp (A := A)) F)
   (hS : ∀ t, ∃ s : Finset ℤ, s.Nonempty ∧ (∀ n, n ∈ s ↔ (F^[t]) x n ≠ 0) ∧
     ∀ n ∈ s, 0 ≤ n ∧ n ≤ 2 * growth F x t + 1)
   (heq : AsympEquiv f (growth F x)) : IsRadiusOneReversibleRealizableGrowth f:=by
 cases nonempty_fintype A;rcases (isCellularAutomaton_iff_hasRadius F).mp hok.1 with ⟨R,lc,hlc⟩
 rcases bijective_iff_has_inverse.mp hok.2.2 with ⟨Fi,fL,fR⟩
 let e:=z6 (R + 1) R.succ_pos;let d : ℤ:=(R + 1 : ℕ);have hd : 0 < d:=by positivity
 let B:=Bool × (Fin (R + 1) → A);let _ : Zero B:=⟨(false,fun _=>0)⟩
 let _ : TopologicalSpace B:=⊥;have _ : DiscreteTopology B:=⟨rfl⟩
 let bk (u : ℤ → A) m j:=u (e (m,j));let ub (y : ℤ → B) n:=(y (e.symm n).1).2 (e.symm n).2
 have bu (c : ℤ → Bool) u : ub (fun m=>(c m,bk u m)) = u :=
   funext fun n=>congrArg u (e.apply_symm_apply n)
 have uy y m : bk (ub y) m = (y m).2:=funext fun _=>by simp only[Equiv.symm_apply_apply,bk,ub]
 let G (y : ℤ → B) m : B:=((y m).1,bk (F (ub y)) m)
 let w (b : B):=b.1.toNat + ∑ j,Wp (b.2 j);let y0 m : B:=(decide (m = 0 ∨ m = 1),bk x m)
 have zb (j : Fin (R + 1)) (i : Fin (2 * R + 1)) :=
   (⟨Int.le_ediv_of_mul_le hd (by dsimp[d];omega),
   Int.ediv_lt_of_lt_mul hd (by dsimp[d];omega)⟩ :
   -1 ≤ ((j.1 : ℤ) - R + i.1) / d ∧ ((j.1 : ℤ) - R + i.1) / d < 2)
 have hr : HasRadius 1 G:=⟨fun v=>((v 1).1,fun j=>lc fun i=>let z : ℤ:=j.1 - R + i.1;
     (v ⟨(z / d + 1).toNat,by have:=zb j i;dsimp[z];omega⟩).2 (e.symm z).2),fun y m =>
   Prod.ext (by change (y m).1 = (y (m - 1 + 1)).1;rw[sub_add_cancel]) (funext fun j=>by
     change F (ub y) (m * d + j.1) = _;rw[hlc];refine congrArg lc (funext fun i=>?_)
     set z : ℤ:=j.1 - R + i.1;have:=(zb j i).1;dsimp only[ub]
     rw[show m * d + j.1 - R + i.1 = z + m * d by omega,show (e.symm (z + m * d)).2 =
       (e.symm z).2 from Fin.ext (by simp only[z6,Nat.cast_add,Nat.cast_one,Equiv.symm_mk,
         Equiv.coe_fn_mk,Int.add_mul_emod_self_right,e,d])]
     exact congrArg (fun k=>(y k).2 (e.symm z).2) (by
       change (z + m * d) / d = m - 1 + (_ : ℤ)
       rw[Int.add_mul_ediv_right _ _ hd.ne'];dsimp only[z] at this ⊢;omega))⟩
 have tw u : (∑' m,((∑ j,Wp (bk u m j) : ℕ) : ℕ∞)) = totalWeight Wp u:=by
   conv_rhs=>rw[totalWeight,← e.tsum_eq,
     (ZG _).tsum_prod' fun _=>(hasSum_fintype _).summable]
   simp only[Nat.cast_sum,tsum_fintype,bk]
 have it t : (G^[t]) y0 = fun m=>(decide (m = 0 ∨ m = 1),bk ((F^[t]) x) m) :=
   Nat.rec rfl (fun _ ih=>by simp only[iterate_succ_apply',G,ih,bu]) t
 have sbP t : ∃ sb : Finset ℤ,(∀ m,m ∈ sb ↔ (G^[t]) y0 m ≠ 0) ∧ growth F x t ≤ 2 * (R + 1) *
   growth G y0 t ∧ growth G y0 t ≤ 2 * growth F x t + 1:=by
   rcases hS t with ⟨s,ne,hs,hb⟩;let sb:=insert 0 (insert 1 (s.image (· / d)))
   have hm m:m ∈ sb ↔ (G^[t]) y0 m ≠ 0:=by
     simp only[sb,mem_insert,mem_image,it,ne_eq,show ∀ c f,((c,f) : B) = 0 ↔
       c = false ∧ ∀ j,f j = 0 from fun _ _=>Prod.ext_iff.trans (and_congr_right' funext_iff),
       not_and_or,Bool.not_eq_false,decide_eq_true_eq,not_forall,bk,← hs,← or_assoc]
     exact or_congr_right ⟨by rintro ⟨n,hn,rfl⟩;exact ⟨(e.symm n).2,
         (show e (n / d,(e.symm n).2) = n from e.apply_symm_apply n).symm ▸ hn⟩,
       fun ⟨j,hj⟩=>⟨_,hj,(Prod.mk.inj (e.symm_apply_apply (m,j))).1⟩⟩
   have hl m (g:m ∈ sb):0 ≤ m ∧ m ≤ 2 * growth F x t + 1:=by
     rcases by simpa [sb] using g with rfl | rfl | ⟨n,hn,rfl⟩<;>[omega;omega;
       exact ⟨Int.ediv_nonneg (hb n hn).1 hd.le,
         (Int.ediv_le_self _ (hb n hn).1).trans (hb n hn).2⟩]
   have wb {a b} h1 h2 :=
     ZQ hm (l1:=a) (u0:=b) h1 h2 (fun m g=>(hl m g).1) fun m g=>(hl m g).2
   have:=wb (a:=0) (b:=1) (by simp only[mem_insert,zero_ne_one,mem_image,false_or,true_or,
     sb]) (by simp only[mem_insert,one_ne_zero,mem_image,true_or,or_true,sb])
   set a:=s.min' ne;set b:=s.max' ne
   have am:=s.min'_mem ne;have bm:=s.max'_mem ne;have h0:=s.min'_le b bm
   have h1:=(ZQ hs (l0:=a) (u1:=b) am am (fun n=>s.min'_le n) fun n=>s.le_max' n).2
   let ms {n} h : n / d ∈ sb:=mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ h))
   have h2:=(wb (ms am) (ms bm)).1
   exact ⟨sb,hm,Int.ofNat_le.mp (by
     have:(width ((F^[t]) x) : ℤ) < (width ((G^[t]) y0) + 1) * d:=by
       nlinarith only [hd,Int.mul_ediv_add_emod a d,Int.mul_ediv_add_emod b d,
         Int.emod_nonneg a hd.ne',
         Int.emod_lt_of_pos b hd,(by omega : (width ((F^[t]) x) : ℤ) ≤ b - a),
         (show b / d - a / d ≤ width ((G^[t]) y0) by dsimp only[a,b];omega)]
     dsimp[growth,d] at *;push_cast at *;rw[add_mul,one_mul] at this
     have:(R : ℤ) + 1 ≤ (width ((G^[t]) y0) : ℤ) * (R + 1):=
       le_mul_of_one_le_left (by positivity) (by omega)
     rw[two_mul,add_mul,mul_comm ((R : ℤ) + 1)];omega),
    by rw[growth];omega⟩
 rcases heq with ⟨r,q,hr0,hq0,hfr,hgq⟩;rcases sbP 0 with ⟨sb0,hm0,_⟩
 have w0 : w 0 = 0:=by
   change false.toNat + ∑ _ : Fin (R + 1),Wp (0 : A) = 0;simp only[Bool.toNat_false,Wp,
     ↓reduceIte,sum_const_zero,add_zero]
 refine ⟨B,inferInstance,‹_›,⊥,‹_›,w,G,y0,⟨w0,fun ⟨c,b⟩ h=>Nat.pos_of_ne_zero fun z =>
     h (by
       cases c;swap;· simp[w] at z
       refine Prod.ext rfl (funext fun j=>Classical.not_not.mp fun hj=>?_)
       have h1:1 ≤ ∑ k,Wp (b k):=(if_neg (show b j ≠ 0 from hj)).symm.trans_le
         (single_le_sum (f:=fun k=>Wp (b k)) (fun _ _=>Nat.zero_le _) (mem_univ j))
       change 0 + ∑ k,Wp (b k) = 0 at z;omega)⟩,
   ko hr,hr,fun y=>by
     simp only[totalWeight,w,G,Nat.cast_add,(ZG _).tsum_add (ZG _)]
     rw[tw,hok.2.1,← tw];simp only[uy],
   bijective_iff_has_inverse.mpr ⟨fun y m=>((y m).1,bk (Fi (ub y)) m),
     fun y=>funext fun m=>Prod.ext rfl (by dsimp[G];rw[bu fun k=>(y k).1,fL,uy]),
     fun y=>funext fun m=>Prod.ext rfl (by dsimp[G];rw[bu fun k=>(y k).1,fR,uy])⟩,
   Je w0 sb0 (fun m=>(hm0 m).mpr) ▸ ENat.natCast_ne_top _,
   let R2:=2 * (R + 1);⟨R2 * r,3 * q,by positivity,by omega,fun t=>?_,fun t=>?_⟩⟩
 · have h1:=hfr (2 * (R + 1) * t);rw[← mul_assoc r,mul_comm r (2 * (R + 1))] at h1
   exact (hfm (Nat.le_mul_of_pos_left _ (by positivity))).trans ((h1.trans (Nat.mul_le_mul_left r
     (sbP (2 * (R + 1) * r * t)).choose_spec.2.1)).trans_eq (by dsimp only[R2];ring))
 · exact (by
     have:=(sbP t).choose_spec.2.2;have:=hgq t;have:=Nat.mul_le_mul_left q (hf1.trans (hfm (q *
       t).zero_le))
     rw[Nat.mul_one] at this;rw[Nat.mul_assoc 3];omega : _ ≤ 3 * q * _).trans
       (Nat.mul_le_mul_left _ (hfm
       (Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left q (by omega)))))
end
private inductive TrackTag : Type | rest | d0 | d1 | d2 | b0 | b1 | b2
private def J3 : TrackTag ≃ Fin 7 :=
 ⟨fun | .rest=>0 | .d0=>1 | .d1=>2 | .d2=>3 | .b0=>4 | .b1=>5 | .b2=>6,
  (![.rest,.d0,.d1,.d2,.b0,.b1,.b2] ·),
  fun t=>by cases t<;>rfl,fun i=>by fin_cases i<;>rfl⟩
private instance : Fintype TrackTag:=Fintype.ofEquiv _ J3.symm
private instance : DecidableEq TrackTag:=Equiv.decidableEq J3
private def TrackTag.vel : TrackTag → ℤ | .d2 => 1 | .b0 => -1 | _ => 0
private def TrackTag.cycle : Equiv.Perm TrackTag :=
 ⟨fun | .rest => .rest | .d0 => .d1 | .d1 => .d2 | .d2 => .d0 | .b0 => .b1 | .b1 => .b2
      | .b2=>.b0,
  fun | .rest=>.rest | .d0=>.d2 | .d1=>.d0 | .d2=>.d1 | .b0=>.b2 | .b1=>.b0
      | .b2=>.b1,fun t=>by cases t<;>rfl,fun t=>by cases t<;>rfl⟩
private def TapeMove.toInt : TapeMove → ℤ | .left => -1 | .stay => 0 | .right => 1
private structure kO (K : ℕ) (Q : Type) where
 vel : Q → TapeMove
 scatter : Equiv.Perm (Q × (Fin K → Option TrackTag))
 pres : ∀ p i,((scatter p).2 i).isSome = (p.2 i).isSome
private structure RTState (K : ℕ) (Q : Type) where
 q : Q
 sh : ℤ
 pos : Fin K → ℤ
 tag : Fin K → TrackTag
private def kL {K : ℕ} {Q : Type} (S : kO K Q) (st : RTState K Q) : RTState K Q :=
 let sh':=st.sh + (S.vel st.q).toInt;let pos' i:=st.pos i + (st.tag i).vel
 let tag' i:=TrackTag.cycle (st.tag i)
 let out:=S.scatter (st.q,fun i=>if pos' i = sh' then some (tag' i) else none)
 ⟨out.1,sh',pos',fun i=>(out.2 i).getD (tag' i)⟩
private def kG {K : ℕ} {Q : Type} (st : RTState K Q) : ℕ :=
 Finset.univ.sup fun i : Fin K=>(st.pos i).toNat
section
open Function Finset
variable {K : ℕ} {Q : Type}
private lemma Jj (st : RTState K Q) (hK : 0 < K) (hp : ∀ i, 0 ≤ st.pos i) :
   (∀ i, st.pos i ≤ kG st) ∧ ∃ i, st.pos i = kG st :=
 ⟨fun i => by have:=hp i; have:=le_sup (f:=fun j => (st.pos j).toNat) (mem_univ i)
              change _ ≤ kG st at this;omega,
  let ⟨i,_,h⟩:=exists_mem_eq_sup univ ⟨⟨0,hK⟩,mem_univ _⟩ fun j : Fin K=>(st.pos j).toNat
  ⟨i,by have:=hp i;change kG st = _ at h;omega⟩⟩
private abbrev W2 (K : ℕ) (Q : Type):=Option (Bool × (Q ⊕ Fin K × TrackTag))
private instance : Zero (W2 K Q):=⟨none⟩
private def Qe (v : Q → TapeMove) : Q ⊕ Fin K × TrackTag → ℤ
 | .inl q => (v q).toInt | .inr (_, g) => g.vel
private def qd (v : Q → TapeMove) (s : ℤ) : W2 K Q → Bool
 | some (false, k) => decide (Qe v k = s) | _ => false
private def qe (v : Q → TapeMove) (s : ℤ) : W2 K Q → W2 K Q
 | some (b, k) => some (if Qe v k = s then !b else b, k) | none => none
private lemma ZH (v : Q → TapeMove) (s : ℤ) : J9 (qd (K := K) v s) (qe v s) :=
 ⟨fun u=>by rcases u with _ | ⟨_,_⟩<;>[rfl;(dsimp[qe];split_ifs<;>simp)],rfl,rfl,
  fun u h=>by rcases u with _ | ⟨_ | _,_⟩<;>simp_all [qd,qe],fun u a b=>by
    rcases u with _ | ⟨_ | _,_⟩ <;>
      [rfl;simp_all [qd,qe];(dsimp[qd,qe] at *;split_ifs at b ⊢<;>simp_all)]⟩
private def qi (e : Equiv.Perm TrackTag) (x : ℤ → W2 K Q) (n : ℤ) : W2 K Q :=
 (x n).map (Prod.map id (Sum.map id (Prod.map id e)))
private def Wa : W2 K Q → ℕ
 | none => 0 | some (false, .inl _) => 1 | some (false, .inr (i, _)) => i.1 + 2 | _ => K + 2
private def Q2 : W2 K Q → Option TrackTag | some (false, .inr (_, g)) => some g | _ => none
private def q6 (v : Fin (K + 1) → W2 K Q) : Bool :=
 decide (Wa (v 0) = 1 ∧ ∀ i : Fin K,Wa (v i.succ) = 0 ∨ Wa (v i.succ) = i.1 + 2)
private def WJ (sc : Equiv.Perm (Q × (Fin K → Option TrackTag)))
   (v : Fin (K + 1) → W2 K Q) (k : Fin (K + 1)) : W2 K Q:=match v 0 with
 | some (false,.inl q)=>let o:=sc (q,fun i=>Q2 (v i.succ))
   Fin.cases (some (false,.inl o.1)) (fun i=>(o.2 i).map fun g=>(false,.inr (i,g))) k
 | _=>v k
private def WW (sc : Equiv.Perm (Q × (Fin K → Option TrackTag))) (x : ℤ → W2 K Q) (n : ℤ) :=
 match (List.finRange (K + 1)).find? fun k=>q6 fun m=>x (n - k.1 + m.1) with
 | some k=>WJ sc (fun m=>x (n - k.1 + m.1)) k | none=>x n
private lemma Jc {x : ℤ → W2 K Q} {b : ℤ} (ha : q6 (fun m => x (b + m.1)) = true)
   (k : Fin (K + 1)) :
   ((List.finRange (K + 1)).find? fun j => q6 fun m => x (b + k.1 - j.1 + m.1)) = some k:=by
 refine List.find?_eq_some_iff_getElem.mpr ⟨by simpa using ha,k.1,by simpa using k.2,by simp,
   fun j hj=>Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun h=>?_⟩
 have:=(of_decide_eq_true ha).2 ⟨k.1 - j - 1,by omega⟩;have h0:=(of_decide_eq_true h).1
 simp only[List.getElem_finRange] at h0
 change Wa (x (b + k.1 - (j : ℤ) + 0)) = 1 at h0;rw[add_zero] at h0
 rw[show b + k.1 - (j : ℤ) = b + ((k.1 - j - 1 : ℕ) + 1 : ℕ) by omega] at h0
 rcases this with h1 | h1
 · change Wa (x (b + ((k.1 - j - 1 : ℕ) + 1 : ℕ))) = 0 at h1;omega
 · change Wa (x (b + ((k.1 - j - 1 : ℕ) + 1 : ℕ))) = k.1 - j - 1 + 2 at h1;omega
private lemma ZM (sc : Equiv.Perm (Q × (Fin K → Option TrackTag)))
   (hpr : ∀ p i, ((sc p).2 i).isSome = (p.2 i).isSome) (x : ℤ → W2 K Q) :
   (∀ n, Wa (WW sc x n) = Wa (x n)) ∧ WW sc.symm (WW sc x) = x:=by
 classical
 have bp {v} (hv : q6 v = true) : (∀ k,Wa (WJ sc v k) = Wa (v k)) ∧
     WJ sc.symm (WJ sc v) = v:=by
   rcases of_decide_eq_true hv with ⟨h0,hs⟩
   rcases hq : v 0 with _ | ⟨_ | _,q | _⟩<;>simp[hq,Wa] at h0
   have vi i:v i.succ = none ∨ ∃ t,v i.succ = some (false,Sum.inr (i,t)):=by
     have hi:=hs i;have:=i.2;rcases g:v i.succ with _ | ⟨_ | _,_ | ⟨_,_⟩⟩ <;>
       simp[g,Wa,Fin.ext_iff] at hi ⊢<;>omega
   set o:=sc (q,fun j=>Q2 (v j.succ))
   refine ⟨fun k=>?_,funext fun k=>?_⟩
   · refine Fin.cases (by simp only[Wa,WJ,hq,Fin.cases_zero]) (fun i=>?_) k
     have hp:(o.2 i).isSome = (Q2 (v i.succ)).isSome:=hpr _ i
     rcases vi i with g | ⟨_,g⟩<;>cases ho : o.2 i<;>simp[g,ho,Q2] at hp <;>
       simp[WJ,hq,show sc _ = o from rfl,ho,g,Wa]
   · generalize hu : WJ sc v = u
     have u0:u 0 = some (false,.inl o.1):=by simp[← hu,WJ,hq];rfl
     have us:(fun i=>Q2 (u i.succ)) = o.2:=funext fun i=>by
       simp only[← hu,WJ,hq,Fin.cases_succ];cases (sc _).2 i<;>rfl
     change WJ sc.symm u k = v k
     simp only[WJ,u0,us,Prod.mk.eta];rw[sc.symm_apply_apply]
     exact Fin.cases hq.symm (fun i=>by rcases vi i with g | ⟨_,g⟩<;>simp[g,Q2]) k
 let p (y : ℤ → W2 K Q) n (k : Fin (K + 1)):=q6 fun m=>y (n - k.1 + m.1)
 have sl n : Wa (WW sc x n) = Wa (x n):=by
   unfold WW;cases hf : (List.finRange (K + 1)).find? _ with
   | none=>rfl | some k=>simpa using (bp (List.find?_some (p:=p x n) hf)).1 k
 refine ⟨sl,funext fun n=>?_⟩;rw[WW];simp only[q6,sl]
 cases hf : (List.finRange (K + 1)).find? _ with
 | none=>unfold WW;simp only[q6];rw[hf]
 | some k =>
   have ha:=List.find?_some (p:=p x n) hf
   simpa [show (fun m : Fin (K + 1)=>WW sc x (n - k.1 + m.1)) = WJ sc fun m =>
     x (n - k.1 + m.1) from funext fun m=>by unfold WW;simp only[Jc ha m,
       add_sub_cancel_right]] using
     congrFun (bp ha).2 k
private lemma Jd [Finite Q] (S : kO K Q) (hK : 0 < K) (st₀ : RTState K Q)
   (f : ℕ → ℕ) (hfm : Monotone f) (hinv : ∀ t, let st := (kL S)^[t] st₀
     st.pos ⟨0, hK⟩ = 0 ∧ 0 ≤ st.sh ∧ (∀ i, 0 ≤ st.pos i) ∧ 1 ≤ max st.sh.toNat (kG st))
   (heq : AsympEquiv f fun t => max ((kL S)^[t] st₀).sh.toNat (kG ((kL S)^[t] st₀))) :
   IsUnitWeightReversibleRealizableGrowthWithWeight (K + 1) f ∧
     IsRadiusOneReversibleRealizableGrowth f:=by
 cases nonempty_fintype Q;classical
 let _ : TopologicalSpace (W2 K Q):=⊥;have _ : DiscreteTopology (W2 K Q):=⟨rfl⟩
 let e:=z6 (K + 1) K.succ_pos;let d : ℤ:=(K + 1 : ℕ)
 let F:=WW S.scatter ∘ qi TrackTag.cycle ∘
   WB (-d) (qd S.vel (-1)) (qe S.vel (-1)) ∘ WB d (qd S.vel 1) (qe S.vel 1)
 have ci (c : Equiv.Perm TrackTag) (x : ℤ → W2 K Q) : qi c.symm (qi c x) = x :=
   funext fun n=>by rcases h : x n with _ | ⟨_,_ | ⟨_,_⟩⟩<;>simp[qi,h]
 have hok : QC Wp F:=ZP (ZP (ZP (ZL d (ZH S.vel 1)).1
   (ZL (-d) (ZH S.vel (-1))).1)
   ⟨ko (R:=0) ⟨fun w=>qi (K:=K) (Q:=Q) TrackTag.cycle
      (fun _=>w 0) 0,fun _ _=>by simp[qi]⟩,
    fun x=>tsum_congr fun n=>by dsimp[qi];cases x n<;>rfl,
    bijective_iff_has_inverse.mpr ⟨_,ci _,ci TrackTag.cycle.symm⟩⟩)
   ⟨ko (R:=K) ⟨fun w =>
       let g (k m : Fin (K + 1)):=w ⟨K - k.1 + m.1,by omega⟩
       ((List.finRange (K + 1)).find? fun k=>q6 (g k)).elim (w ⟨K,by omega⟩) fun k =>
         WJ S.scatter (g k) k,fun x n=>by
       simp only[WW,fun k m : Fin (K + 1)=>congrArg x (by omega : n - K +
         ((K - k.1 + m.1 : ℕ) : ℤ) = n - k.1 + m.1),sub_add_cancel];cases (List.finRange
           _).find? _<;>rfl⟩,
    fun x=>tsum_congr fun n=>by simp only[Wp,(ZM _ S.pres x).1,show ∀ u : W2 K Q,
      u = 0 ↔ Wa u = 0 from fun
        | none=>⟨fun _=>rfl,fun _=>rfl⟩
        | some p=>by rcases p with ⟨_ | _,_ | _⟩<;>simp[Wa]],
      bijective_iff_has_inverse.mpr ⟨_,fun x=>(ZM _ S.pres x).2,fun x =>
      (ZM _ (fun p i=>by simpa using (S.pres (S.scatter.symm p) i).symm) x).2⟩⟩
 let eF (v : Fin (K + 1) → ℤ × (Q ⊕ Fin K × TrackTag)) (n : ℤ) : W2 K Q :=
   let p:=e.symm n;if p.1 = (v p.2).1 then some (false,(v p.2).2) else none
 let sl (u : RTState K Q) : Fin (K + 1) → ℤ × (Q ⊕ Fin K × TrackTag) :=
   Fin.cases (u.sh,.inl u.q) fun i=>(u.pos i,.inr (i,u.tag i))
 have fib v q r : eF v (e (q,r)) = if q = (v r).1 then some (false,(v r).2) else none:=by
   dsimp only[eF];rw[e.symm_apply_apply]
 have hmv s (hs : s = 1 ∨ s = -1) v : WB (s * d) (qd S.vel s) (qe S.vel s) (eF v) = eF fun
   r=>(if Qe S.vel (v r).2 = s then (v r).1 + s else (v r).1,(v r).2) :=
   funext fun n=>by
     rcases e.surjective n with ⟨⟨q,r⟩,rfl⟩
     have he m:(r.1:ℤ) + m * (s * d) = e (s * m,r):=by change _ = s * m * d + r.1;ring
     have ss z:s * (s * z) = z:=by rcases hs with rfl | rfl<;>omega
     rw[show e (q,r) = r.1 + s * q * (s * d) by rw[he,ss],(ZL _ (ZH S.vel s)).2
       (eF v) r.1 (s * (v r).1) (fun m=>by
         rw[he,fib];split_ifs;· dsimp[qe,qd];split_ifs<;>simp_all
         · rfl)
       (fun m h=>by rw[he,fib] at h;split_ifs at h <;>
         [rcases hs with rfl | rfl<;>omega;cases h])
       (by rw[he,fib,if_neg (by rcases hs with rfl | rfl<;>omega)];rfl) (s * q)]
     simp only[he,fib,ss,ite_true,qd];by_cases c : Qe S.vel (v r).2 = s <;>
       simp only[c,decide_true,decide_false]<;>rcases hs with rfl | rfl <;>
       split_ifs<;>first | rfl | omega
 have sim st : F (eF (sl st)) = eF (sl (kL S st)):=by
   let u : RTState K Q:=⟨st.q,st.sh + (S.vel st.q).toInt,fun i=>st.pos i + (st.tag i).vel,
     fun i=>TrackTag.cycle (st.tag i)⟩
   let v1 r:=(if Qe S.vel (sl st r).2 = 1 then (sl st r).1 + 1 else (sl st r).1,(sl st r).2)
   let v2 r:=(if Qe S.vel (v1 r).2 = -1 then (v1 r).1 + -1 else (v1 r).1,(v1 r).2)
   have m1:WB d (qd S.vel 1) (qe S.vel 1) (eF (sl st)) = eF v1:=by
     simpa only [one_mul] using hmv 1 (.inl rfl) (sl st)
   have m2:WB (-d) (qd S.vel (-1)) (qe S.vel (-1)) (eF v1) = eF v2:=by
     simpa only [neg_one_mul] using hmv (-1) (.inr rfl) v1
   change WW S.scatter (qi _ (WB (-d) _ _ (WB d _ _ _))) = _
   rw[m1,m2,show qi TrackTag.cycle (eF v2) = eF (sl u) from funext fun n=>by
     rcases e.surjective n with ⟨⟨q,r⟩,rfl⟩;unfold qi;rw[fib,fib]
     refine Fin.cases ?_ (fun i=>?_) r<;>simp only[v2,v1,sl,Fin.cases_zero,
       Fin.cases_succ,Qe,u]
     · rcases (by cases S.vel st.q<;>simp[TapeMove.toInt] :
         (S.vel st.q).toInt = -1 ∨ (S.vel st.q).toInt = 0 ∨ (S.vel st.q).toInt = 1) with
         hv | hv | hv<;>(simp only[hv];norm_num)
     · rcases (by cases st.tag i<;>simp[TrackTag.vel] :
         (st.tag i).vel = -1 ∨ (st.tag i).vel = 0 ∨ (st.tag i).vel = 1) with
         hv | hv | hv<;>(simp only[hv];norm_num)]
   have es q (k:Fin (K + 1)):e (q,0) + k.1 = e (q,k):=by simp[e,z6]
   have ok b:q6 (fun m=>eF (sl u) (b + m.1)) = decide (b = e (u.sh,0)):=by
     rcases e.surjective b with ⟨⟨q,r⟩,rfl⟩;refine Fin.cases (by
       have e0:e (q,0) + ((0:Fin (K + 1)).1 : ℤ) = e (q,0):=add_zero _
       have es' (m:Fin K):e (q,0) + (m.succ.1 : ℤ) = e (q,m.succ):=es q m.succ
       by_cases h : q = u.sh
       · dsimp only[q6];rw[Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
         refine ⟨fun _=>by rw[h],fun _=>⟨by rw[e0,fib];simp[sl,h];rfl,fun m=>?_⟩⟩
         rw[es',fib];dsimp only[sl,Fin.cases_succ]
         by_cases hc : q = u.pos m<;>simp only[hc,↓reduceIte]
         · exact .inr rfl
         · exact .inl rfl
       · dsimp only[q6];rw[Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
         refine ⟨fun ⟨c,_⟩=>?_,fun c=>(h (congrArg Prod.fst (e.injective c))).elim⟩
         rw[e0,fib] at c;simp only[sl,Fin.cases_zero,h,↓reduceIte] at c;cases c)
       (fun i=>by
         dsimp only[q6];rw[Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
         refine ⟨fun ⟨c,_⟩=>?_,fun c=>by cases (Prod.mk.inj (e.injective c)).2⟩
         rw[show e (q,i.succ) + ((0 : Fin (K + 1)).1 : ℤ) = e (q,i.succ) from add_zero _,fib]
           at c;simp only[sl,Fin.cases_succ] at c
         by_cases hc : q = u.pos i<;>simp only[hc,↓reduceIte,Wa] at c<;>omega) r
   let lc i:=if u.pos i = u.sh then some (u.tag i) else none
   have ho i:(S.scatter (u.q,lc)).2 i = if u.pos i = u.sh then some ((kL S st).tag i) else
     none:=by
     have h:=S.pres (u.q,lc) i;cases g:(S.scatter _).2 i<;>rw[g] at h <;>
       split_ifs at h ⊢<;>simp_all [lc,kL,u]
   refine funext fun n=>?_;rcases e.surjective n with ⟨⟨q,r⟩,rfl⟩;unfold WW
   by_cases hq : q = u.sh
   · subst hq;rw[← es _ r,Jc (by simp[ok]) r];dsimp only;rw[add_sub_cancel_right]
     have hlc:(fun i:Fin K=>Q2 (eF (sl u) (e (u.sh,0) + i.succ.1))) = lc:=
       funext fun i=>by
       simp only[es,fib,sl,Fin.cases_succ]
       rcases eq_or_ne (u.pos i) u.sh with h | h<;>simp[lc,h,eq_comm,Q2]
     unfold WJ;simp only[hlc];simp only[es,fib,sl,Fin.cases_zero,ite_true]
     refine Fin.cases (by simp only[Fin.cases_zero,kL,↓reduceIte,lc,u]) (fun i=>?_) r
     dsimp only[Fin.cases_succ];rw[ho i]
     rcases eq_or_ne (u.pos i) u.sh with h | h
     · simp only[h,Option.map_some,↓reduceIte];exact (if_pos h.symm).symm
     · simp only[h,Option.map_none,↓reduceIte];exact (if_neg (Ne.symm h)).symm
   · rw[List.find?_eq_none.mpr fun k _ hk=>hq (by
       rw[ok,decide_eq_true_eq,sub_eq_iff_eq_add,es,e.apply_eq_iff_eq] at hk
       exact (Prod.mk.inj hk).1),fib,fib]
     refine Fin.cases (by simp only[Fin.cases_zero,hq,↓reduceIte,kL,sl,u]) (fun i=>?_) r
     change (if q = u.pos i then _ else _) = if q = u.pos i then
       (some (false,Sum.inr (i,((S.scatter (u.q,lc)).2 i).getD (u.tag i))) : W2 K Q) else none
     split_ifs with c;· rw[ho i,if_neg (c ▸ hq)];rfl
     · rfl
 let x0:=eF (sl st₀);have it t : (F^[t]) x0 = eF (sl ((kL S)^[t] st₀)) :=
   Nat.rec rfl (fun _ ih=>by rw[iterate_succ_apply',ih,sim,iterate_succ_apply']) t
 let wt t:=max ((kL S)^[t] st₀).sh.toNat (kG ((kL S)^[t] st₀))
 have hw t : totalWeight Wp ((F^[t]) x0) = (K + 1 : ℕ) ∧ (∃ s : Finset ℤ,s.Nonempty ∧
   (∀ n,n ∈ s ↔ (F^[t]) x0 n ≠ 0) ∧ ∀ n ∈ s,0 ≤ n ∧ n ≤ 2 * growth F x0 t + 1) ∧
   (K + 1) * wt t ≤ growth F x0 t + 1 ∧ growth F x0 t ≤ (K + 1) * wt t + K:=by
   rcases hinv t with ⟨hp0,hs0,hpos,_⟩;set st:=(kL S)^[t] st₀;set W:=wt t
   rw[growth,it];let g r:=e ((sl st r).1,r);let s:=univ.image g
   have mg r:g r ∈ s:=mem_image_of_mem g (mem_univ r)
   have hm n:n ∈ s ↔ eF (sl st) n ≠ 0:=by
     rcases e.surjective n with ⟨⟨q,r⟩,rfl⟩
     simp only[s,g,mem_image,mem_univ,true_and,e.apply_eq_iff_eq,Prod.mk.injEq,fib,ne_eq]
     exact ⟨fun ⟨_,h1,h2⟩=>by subst h2;rw[if_pos h1.symm];exact Option.some_ne_none _,
       fun h=>⟨r,Classical.not_not.mp fun c=>h (if_neg (Ne.symm c)),rfl⟩⟩
   rcases Jj st hK hpos with ⟨hpW,iW,hiW⟩
   have lu n (h:n ∈ s):0 ≤ n ∧ n ≤ W * d + K:=by
     rcases mem_image.mp h with ⟨r,_,rfl⟩;have:=r.2;have:(0 : ℤ) ≤ d:=by positivity
     have hsw:st.sh ≤ W:=by
       have:st.sh.toNat ≤ W:=le_max_left _ _;omega
     have:0 ≤ (sl st r).1 ∧ (sl st r).1 ≤ W:=Fin.cases ⟨hs0,hsw⟩
       (fun i=>⟨hpos i,(hpW i).trans (by exact_mod_cast le_max_right _ _)⟩) r
     exact ⟨add_nonneg (mul_nonneg this.1 (by positivity)) r.1.cast_nonneg,
       add_le_add (mul_le_mul_of_nonneg_right this.2 (by positivity))
         (by exact_mod_cast Nat.le_of_lt_succ r.2)⟩
   let rM : Fin (K + 1):=if st.sh.toNat ≤ kG st then iW.succ else 0
   have bd:=ZQ hm (mg (Fin.succ ⟨0,hK⟩)) (mg rM) (fun n h=>(lu n h).1)
     fun n h=>(lu n h).2
   have hM:(W:ℤ) * d ≤ g rM:=by
     change _ ≤ (sl st rM).1 * d + rM.1;dsimp[rM];split_ifs with c
     · have hw':W = kG st:=max_eq_right c
       simp only[sl,Fin.cases_succ,hiW,hw'];omega
     · change (W : ℤ) * d ≤ st.sh * d + 0
       rw[show st.sh = (W : ℤ) by
         rw[show W = st.sh.toNat from max_eq_left (not_le.mp c).le,Int.toNat_of_nonneg hs0],
          add_zero]
   have g1:g (Fin.succ ⟨0,hK⟩) = 1:=by simp only[z6,Nat.cast_add,Nat.cast_one,Equiv.coe_fn_mk,
     Fin.succ_mk,zero_add,Fin.cases_succ',hp0,zero_mul,g,e,sl]
   have hW:(K + 1) * W ≤ width (eF (sl st)) + 1:=Int.ofNat_le.mp (by
     have h:(W:ℤ) * d - 1 ≤ width (eF (sl st)):=by omega
     dsimp[d] at h;push_cast;linarith)
   have h1:1 ≤ W:=‹_›
   exact ⟨by rw[Je rfl s fun n=>(hm n).mpr,
     sum_congr rfl fun n h=>show Wp (eF (sl st) n) = 1 from if_neg ((hm n).mp h),
     sum_const,card_image_of_injective _ fun _ _ h=>(Prod.mk.inj (e.injective h)).2];simp,
     ⟨s,⟨_,mg 0⟩,hm,fun n h=>⟨(lu n h).1,(lu n h).2.trans (by dsimp[d];exact_mod_cast
       (by linarith [mul_comm (K + 1) W,Nat.le_mul_of_pos_right (K + 1) h1] :
         W * (K + 1) + K ≤ 2 * width (eF (sl st)) + 1))⟩⟩,hW,
     by have h:=bd.2;rw[sub_zero] at h;dsimp[d] at h
        exact h.trans_eq (by rw [mul_comm (W : ℤ) (K + 1)]
                             exact_mod_cast Int.toNat_natCast ((K + 1) * W + K))⟩
 rcases heq with ⟨r,s,hr,hs0,hfr,hgs⟩
 have ae : AsympEquiv f (growth F x0):=⟨r,(2 * K + 1) * s,hr,by positivity,
   fun t=>(hfr t).trans (Nat.mul_le_mul_left r (by
      have:=(hw (r * t)).2.2.1;have:=(hinv (r * t)).2.2.2
      have:=Nat.mul_le_mul_right (wt (r * t)) hK;have:=Nat.add_mul K 1 (wt (r * t))
      dsimp only[wt] at *;omega)),
    fun t=>by
      have h2:wt t ≤ s * f (s * t):=hgs t
      have h3:1 ≤ s * f (s * t):=((hinv t).2.2.2:1 ≤ wt t).trans h2
      refine le_trans ?_ (Nat.mul_le_mul_left _ (hfm
        (Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left s (by positivity)))))
      calc growth F x0 t ≤ (K + 1) * (s * f (s * t)) + K * 1:=by
            have:=(hw t).2.2.2;have:=Nat.mul_le_mul_left (K + 1) h2;omega
        _ ≤ (K + 1) * (s * f (s * t)) + K * (s * f (s * t)):=
            Nat.add_le_add_left (Nat.mul_le_mul_left K h3) _
        _ = (2 * K + 1) * s * f (s * t):=(by
          simp only[Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega)⟩
 exact ⟨⟨_,inferInstance,inferInstance,⊥,‹_›,Wp,F,x0,⟨rfl,fun _ h=>if_neg h⟩,hok.1,
   hok.2.1,hok.2.2,(hw 0).1,ae⟩,q0n hfm (by
     have h0:wt 0 ≤ s * f (s * 0):=hgs 0;rw[Nat.mul_zero] at h0
     have h3:1 ≤ s * f 0:=((hinv 0).2.2.2:1 ≤ wt 0).trans h0
     exact Nat.pos_of_ne_zero fun z=>by rw[z,Nat.mul_zero] at h3;omega) hok
   (fun t=>(hw t).2.1) ae⟩
end
private lemma kO.realizes {K : ℕ} {Q : Type} [Finite Q]
   (S : kO K Q) (hK : 0 < K) (st₀ : RTState K Q) (f : ℕ → ℕ) (hfm : Monotone f)
   (hinv : ∀ t : ℕ, let st := (kL S)^[t] st₀
     st.pos ⟨0,hK⟩ = 0 ∧ 0 ≤ st.sh ∧ st.sh ≤ (kG st : ℤ) ∧
       (∀ i : Fin K,0 ≤ st.pos i) ∧ 1 ≤ kG st)
   (heq : AsympEquiv f (fun t=>kG ((kL S)^[t] st₀))) :
   IsUnitWeightReversibleRealizableGrowthWithWeight (K + 1) f ∧
     IsRadiusOneReversibleRealizableGrowth f:=by
 have eq t : max ((kL S)^[t] st₀).sh.toNat (kG ((kL S)^[t] st₀)) = kG ((kL
   S)^[t] st₀):=max_eq_right (by have:=(hinv t).2.2.1;omega)
 exact Jd S hK st₀ f hfm (fun t=>let ⟨a,b,_,c,d⟩:=hinv t;⟨a,b,c,(eq t).symm ▸ d⟩)
   (by simpa only [eq] using heq)
section
open Function
variable {K : ℕ} {Q : Type}
private abbrev Qg (hK : 0 < K) (l u : ℕ) (st : RTState K Q) : Prop :=
 st.pos ⟨0,hK⟩ = 0 ∧ 0 ≤ st.sh ∧ st.sh ≤ (kG st : ℤ) ∧
   (∀ i : Fin K,0 ≤ st.pos i) ∧ l ≤ kG st ∧ kG st ≤ u
private def kU (S : kO K Q) (hK : 0 < K) (st₁ st₂ : RTState K Q) (T Wlo Whi : ℕ) :
   Prop:=(kL S)^[T] st₁ = st₂ ∧ ∀ t ≤ T, Qg hK Wlo Whi ((kL S)^[t] st₁)
private lemma Kd (S : kO K Q) (hK : 0 < K) {st : RTState K Q} {Wlo Whi : ℕ}
   (h : Qg hK Wlo Whi st) : kU S hK st st 0 Wlo Whi :=
 ⟨rfl,fun _ ht=>by cases Nat.le_zero.mp ht;exact h⟩
private lemma k7 {S : kO K Q} {hK : 0 < K} {a b c : RTState K Q}
   {T₁ T₂ Wlo Whi : ℕ} (h₁ : kU S hK a b T₁ Wlo Whi) (h₂ : kU S hK b c T₂ Wlo Whi) :
   kU S hK a c (T₁ + T₂) Wlo Whi :=
 ⟨by rw[add_comm,iterate_add_apply,h₁.1,h₂.1],fun t _=>if h : t ≤ T₁ then h₁.2 t h else by
   rw[← Nat.sub_add_cancel (by omega : T₁ ≤ t),iterate_add_apply,h₁.1];exact h₂.2 _ (by omega)⟩
private lemma J4 {S : kO K Q} {hK : 0 < K} {a b : RTState K Q} {T l u l' u' : ℕ}
   (h : kU S hK a b T l u) (h1 : l' ≤ l) (h2 : u ≤ u') : kU S hK a b T l' u' :=
 ⟨h.1,fun t ht=>let ⟨p,q,r,s,x,y⟩:=h.2 t ht;⟨p,q,r,s,h1.trans x,y.trans h2⟩⟩
end
private inductive kS (K : ℕ) : Type
 | nop | isZero (i : Fin K) | bounce (i : Fin K) | inc (i : Fin K) | dec (i : Fin K)
 | double (i : Fin K) | div2 (i : Fin K) | cmp (i j : Fin K) | assertLt (i j : Fin K)
 | assertEq (i j : Fin K)
private def kS.tr {K : ℕ} (hK : 0 < K) : kS K → Fin K
 | .nop => ⟨0, hK⟩ | .isZero i | .bounce i | .inc i | .dec i | .double i | .div2 i
 | .cmp i _ | .assertLt i _ | .assertEq i _ => i
private inductive CtrlMicro : Type | entry | go | step | back | catch | ret (b : Bool)
private def Ji : CtrlMicro ≃ Fin 7 :=
 ⟨fun | .entry => 0 | .go => 1 | .step => 2 | .back => 3 | .catch => 4 | .ret false => 5
      | .ret true=>6,(![.entry,.go,.step,.back,.catch,.ret false,.ret true] ·),
  fun m=>by rcases m with _ | _ | _ | _ | _ | _ | _<;>rfl,fun i=>by fin_cases i<;>rfl⟩
private instance : Fintype CtrlMicro:=Fintype.ofEquiv _ Ji.symm
private instance : DecidableEq CtrlMicro:=Equiv.decidableEq Ji
private structure kj (K : ℕ) (PC : Type) where
 op : PC → kS K
 next : PC → Bool → PC
 prev : PC → Bool → PC × Bool
 joinZero : PC → Option (Fin K):=fun _=>none
section
open Function
variable {K : ℕ} {PC : Type}
private abbrev Qd (K : ℕ) (PC : Type):=(PC × CtrlMicro) × (Fin K → Option TrackTag)
private def qn : kS K → Bool → Bool
 | .bounce _, false | .inc _, false | .dec _, false | .double _, false | .div2 _, _
 | .cmp _ _, _ | .assertLt _ _, false => true | _, _ => false
private def qj (M : kj K PC) : PC × CtrlMicro → TapeMove
 | (_, .entry) => .stay | (_, .go) | (_, .catch) => .right | (_, .back) | (_, .ret _) => .left
 | (pc, .step) => match M.op pc with | .inc _ => .right | _ => .left
private def wE (hK : 0 < K) (M : kj K PC) : Qd K PC → Qd K PC
 | ((pc, mc), lc) =>
 let p:=((pc, mc), lc); let z : Fin K:=⟨0, hK⟩; let i:=(M.op pc).tr hK
 let R:=some TrackTag.rest;let mv m:=((pc,m),lc);let nx b:=((M.next pc b,.entry),lc)
 let up r t m:=((pc,m),update lc r (some t));let rf r:=up r .rest (.ret false)
 let r0:=mv (.ret false);let g2 c a b:=if c = R then a else if c = none then b else p
 let dn r b:=if lc r = some .b1 then
   g2 (lc z) ((M.next pc true,.entry),update lc r R) (up r .rest (.ret b)) else p
 match mc with
 | .entry=>if lc z = R then match M.op pc with
     | .nop=>nx false | .isZero r=>g2 (lc r) (nx true) (nx false)
     | .inc r=>g2 (lc r) (up r .d2 .step) (mv .go)
     | _=>if lc i = none then mv .go else p else p
 | .go=>if lc z = none ∧ lc i = R then match M.op pc with
     | .bounce _=>r0 | .inc r=>up r .d2 .step | .dec r=>up r .b0 .step
     | .double r=>up r .d2 .back | .div2 r=>up r .b1 .back
     | .cmp _ j=>g2 (lc j) (mv (.ret true)) r0 | .assertLt _ j=>if lc j = none then r0 else p
     | .assertEq _ j=>if lc j = R then (((M.prev (M.next pc false) false).1,.ret false),lc)
         else p | _=>p else p
 | .step=>match M.op pc with
   | .inc r=>if lc z = none ∧ lc r = some .d0 then rf r else p
   | .dec r=>dn r false | .div2 r=>dn r true | _=>p
 | .back=>if lc z = R ∧ lc i = none then mv .catch else p
 | .catch=>if lc z = none then match M.op pc with
     | .double r=>if lc r = some .d2 then rf r else p
     | .div2 r=>if lc r = some .b1 then rf r else if lc r = some .b0 then mv .step else p
     | _=>p else p
 | .ret b=>if lc z = R then nx b else p
private def wF (hK : 0 < K) (M : kj K PC) : Qd K PC → Qd K PC
 | ((pc, mc), lc) =>
 let p:=((pc, mc), lc); let z : Fin K:=⟨0, hK⟩; let i:=(M.op pc).tr hK
 let R:=some TrackTag.rest;let mv m:=((pc,m),lc)
 let up r t m:=((pc,m),update lc r (some t))
 let u0 r t m:=if lc z = none ∧ lc r = some t then up r .rest m else p
 let g1 r b x:=if lc r = (if b then R else none) then x else p
 match mc with
 | .entry=>if lc z = R then
     let pr:=M.prev pc ((M.joinZero pc).elim false fun j=>(lc j).isSome)
     let q m:=((pr.1,m),lc);let ds r:=((pr.1,.step),update lc r (some .b1))
     match M.op pr.1,pr.2 with
     | .nop,false=>q .entry | .isZero r,b=>g1 r b (q .entry)
     | .dec r,true=>g1 r true (ds r)
     | .div2 r,true=>if lc r = R then ds r else q (.ret true)
     | o,b=>if qn o b then q (.ret b) else p else p
 | .go=>if lc z = R ∧ lc i = none then mv .entry else p
 | .step=>match M.op pc with
   | .inc r=>if lc r = some .d2 then
       if lc z = R then up r .rest .entry else if lc z = none then up r .rest .go else p else p
   | .dec r=>u0 r .b0 .go | .div2 r=>if lc z = none ∧ lc r = some .b0 then mv .catch else p
   | _=>p
 | .back=>match M.op pc with | .double r=>u0 r .d2 .go | .div2 r=>u0 r .b1 .go | _=>p
 | .catch=>if lc z = R ∧ lc i = none then mv .back else p
 | .ret b=>if lc z = none ∧ lc i = R then let g0:=mv .go;match M.op pc,b with
     | .bounce _,false=>g0 | .inc r,false=>up r .d0 .step
     | .dec r,false | .div2 r,true=>up r .b1 .step
     | .double r,false=>up r .d2 .catch | .div2 r,false=>up r .b1 .catch
     | .cmp _ j,c=>g1 j c g0 | .assertLt _ j,false=>if lc j = none then g0
         else if lc j = R then (((M.prev (M.next pc false) true).1,.go),lc) else p
     | _,_=>p else p
private noncomputable def kj.compile [Fintype PC] [DecidableEq PC] (M : kj K PC)
   (hK : 0 < K) : kO K (PC × CtrlMicro) :=
 let m (q : Qd K PC) j:=(q.2 j).isSome
 ⟨qj M,J7 m (wE hK M) (wF hK M),
  fun p i=>congrFun (zS m (wE hK M) (wF hK M) (m p) ⟨p,rfl⟩).2 i⟩
private def ka (pc : PC) (pos : Fin K → ℤ) : RTState K (PC × CtrlMicro) :=
 ⟨(pc,.entry),0,pos,fun _=>.rest⟩
private def kk (hK : 0 < K) (pos : Fin K → ℤ) (Wlo Whi : ℕ) : Prop :=
 pos ⟨0,hK⟩ = 0 ∧ (∀ j,0 ≤ pos j) ∧ (∃ j,(Wlo : ℤ) ≤ pos j) ∧ (∀ j,pos j ≤ (Whi : ℤ))
private def kt (M : kj K PC) (pos : Fin K → ℤ) (pc : PC) : PC × Bool :=
 M.prev pc (match M.joinZero pc with | none=>false | some j=>decide (pos j = 0))
private def KZ (p : Fin K → ℤ) (g : Fin K → TrackTag) (s : ℤ) (j : Fin K) :=
 if p j = s then some (g j) else none
private abbrev Wj (p : Fin K → ℤ) (s : ℤ):=KZ p (fun _ => TrackTag.rest) s
private abbrev W1 (i : Fin K) (g : TrackTag) := update (fun _ : Fin K => TrackTag.rest) i g
private lemma QB (i : Fin K) : W1 i .rest = fun _ => .rest:=update_eq_self i _
private lemma zT (p : Fin K → ℤ) (i : Fin K) (g : TrackTag) : (fun j => p j + (W1 i g j).vel)
   = update p i (p i + g.vel) ∧ (fun j => TrackTag.cycle (W1 i g j)) = W1 i
   (TrackTag.cycle g) :=
 ⟨funext fun j=>by by_cases e : j = i<;>simp[W1,e,TrackTag.vel],
  funext fun j=>by by_cases e : j = i<;>[simp[W1,e];(simp[W1,e];rfl)]⟩
private lemma zU (M : kj K PC) (p : Fin K → ℤ) (pc : PC) : M.prev pc
   ((M.joinZero pc).elim false fun j => (if p j = 0 then some TrackTag.rest else none).isSome) =
   kt M p pc:=by
 unfold kt;cases M.joinZero pc<;>[rfl;(dsimp;congr 1;split_ifs<;>simp_all)]
private lemma ql {hK : 0 < K} {q : PC × CtrlMicro} {sh : ℤ} {pos : Fin K → ℤ}
   {tag : Fin K → TrackTag} {l u : ℕ} (hb : kk hK pos l u) (s0 : 0 ≤ sh)
   (sW : ∃ j, sh ≤ pos j) : Qg hK l u ⟨q, sh, pos, tag⟩ :=
 let le:=(Jj ⟨q,sh,pos,tag⟩ hK hb.2.1).1;let ⟨a,ha⟩:=sW;let ⟨b,bl⟩:=hb.2.2.1
 ⟨hb.1,s0,ha.trans (le a),hb.2.1,Int.ofNat_le.mp (bl.trans (le b)),
   Finset.sup_le fun i _=>by dsimp;have:=hb.2.2.2 i;omega⟩
private lemma zO {hK : 0 < K} {p : Fin K → ℤ} {i : Fin K} (hi : i ≠ ⟨0, hK⟩) {v l u : ℕ}
   (hv : v ≤ u) (hb : kk hK p l u) (hlo : p i ≤ v ∨ ∃ j ≠ i, (l : ℤ) ≤ p j) :
   kk hK (update p i v) l u :=
 ⟨by simp[hi.symm,hb.1],fun j=>by by_cases h : j = i<;>simp[h,hb.2.1],
  hlo.elim (fun _=>let ⟨j,_⟩:=hb.2.2.1;⟨j,by
    by_cases e : j = i<;>[subst e;(simp[e];omega)];simp;omega⟩)
    fun ⟨j,e,h⟩=>⟨j,by simp only[ne_eq,e,not_false_eq_true,update_of_ne,h]⟩,
  fun j=>by by_cases h : j = i<;>[simp[h];simp[h,hb.2.2.2]];omega⟩
end
section
open Function
variable {K : ℕ} {PC : Type} [Fintype PC] [DecidableEq PC] {hK : 0 < K}
private noncomputable abbrev z3 (hK : 0 < K) (M : kj K PC):=kU (M.compile hK) hK
private lemma ZO {M : kj K PC} {a b : RTState K (PC × CtrlMicro)} {l u : ℕ} (hs : kL
   (M.compile hK) a = b)
   (ha : Qg hK l u a) (hb : Qg hK l u b) : z3 hK M a b 1 l u :=
 ⟨hs,fun t _=>by
   rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl;· exact ha
   · simpa [hs] using hb⟩
private lemma ZJ {M : kj K PC} {l u : ℕ} (f : ℕ → RTState K (PC × CtrlMicro)) (n : ℕ)
   (ho : ∀ k ≤ n, Qg hK l u (f k)) (hs : ∀ k < n, kL (M.compile hK) (f k) = f (k + 1)) :
   kU (M.compile hK) hK (f 0) (f n) n l u :=
 Nat.rec (fun ho _=>Kd _ hK (ho 0 le_rfl)) (fun n ih ho hs=>k7
   (ih (fun k h=>ho k (by omega)) fun k h=>hs k (by omega))
   (ZO (hs n n.lt_succ_self) (ho n (by omega)) (ho (n + 1) le_rfl))) n ho hs
private lemma ZF {M : kj K PC} {q q' : PC × CtrlMicro} {s s' : ℤ} {p p' : Fin K → ℤ}
   {g gc g' : Fin K → TrackTag} (hs : s + (qj M q).toInt = s')
   (hp : (fun j => p j + (g j).vel) = p') (hg : (fun j => TrackTag.cycle (g j)) = gc)
   (hf : wE hK M (q, KZ p' gc s') = (q', KZ p' g' s'))
   (hb : wF hK M (q', KZ p' g' s') = (q, KZ p' gc s'))
   (hn : ∀ j, p' j ≠ s' → g' j = gc j) :
   kL (M.compile hK) ⟨q, s, p, g⟩ = ⟨q', s', p', g'⟩:=by
 subst hs hp hg;have sc : (M.compile hK).scatter (q,KZ _ _ _) = (q',KZ _ g' _) :=
   (q1h (fun (x : Qd K PC) j=>(x.2 j).isSome) (wE hK M) (wF hK M)
     (funext fun j=>by rw[hf];dsimp[KZ];split_ifs<;>rfl) (by rw[hf,hb])).trans hf
 refine (congrArg (fun o : Qd K PC=>RTState.mk o.1 (s + (qj M q).toInt)
   (fun j=>p j + (g j).vel) fun j=>(o.2 j).getD (TrackTag.cycle (g j))) sc).trans ?_
 refine congrArg _ (funext fun j=>?_)
 by_cases h : p j + (g j).vel = s + (qj M q).toInt
 · simp only[KZ,h,↓reduceIte,Option.getD_some]
 · simp only[KZ,h,↓reduceIte,(hn j h).symm,Option.getD_none]
private lemma ZK {M : kj K PC} {q q' : PC × CtrlMicro} {s s' : ℤ} {p : Fin K → ℤ}
   (hs : s + (qj M q).toInt = s') (hf : wE hK M (q, Wj p s') = (q', Wj p s'))
   (hbw : wF hK M (q', Wj p s') = (q, Wj p s')) :
   kL (M.compile hK) ⟨q, s, p, fun _ => .rest⟩ = ⟨q', s', p, fun _ => .rest⟩ :=
 ZF hs (funext fun _=>add_zero _) rfl hf hbw fun _ _=>rfl
private lemma z4 {M : kj K PC} {q q' : PC × CtrlMicro} {s s' : ℤ} {p : Fin K → ℤ} {l u : ℕ}
   (hb : kk hK p l u) (j : Fin K) (s0 : 0 ≤ s ∧ 0 ≤ s' ∧ s ≤ p j ∧ s' ≤ p j)
   (hs : s + (qj M q).toInt = s') (hf : wE hK M (q, Wj p s') = (q', Wj p s'))
   (hbw : wF hK M (q', Wj p s') = (q, Wj p s')) :
   kU (M.compile hK) hK ⟨q, s, p, fun _ => .rest⟩ ⟨q', s', p, fun _ => .rest⟩ 1 l u :=
 ZO (ZK hs hf hbw) (ql hb s0.1 ⟨j,s0.2.2.1⟩) (ql hb s0.2.1 ⟨j,s0.2.2.2⟩)
private lemma z8 {M : kj K PC} {q q' : PC × CtrlMicro} {s s' : ℤ} {p p' : Fin K → ℤ}
   {i : Fin K}
   (hi : i ≠ ⟨0, hK⟩) (g g' : TrackTag) {l u : ℕ} (hb : kk hK p l u)
   (hb' : kk hK p' l u) (s0 : 0 ≤ s ∧ s ≤ p i) (hs : s + (qj M q).toInt = s')
   (hp : update p i (p i + g.vel) = p') (hm : p' i = s')
   (hfb : ∀ lc : Fin K → Option TrackTag,
     lc ⟨0, hK⟩ = (if s' = 0 then some .rest else none) → lc i = some (TrackTag.cycle g) →
     (g' = .rest → update lc i (some g') = Wj p' s') →
     wE hK M (q, lc) = (q', update lc i (some g')) ∧
       wF hK M (q', update lc i (some g')) = (q, lc)) :
   kU (M.compile hK) hK ⟨q, s, p, W1 i g⟩ ⟨q', s', p', W1 i g'⟩ 1 l u:=by
 let lc:=KZ p' (W1 i (TrackTag.cycle g)) s'
 have ul : update lc i (some g') = KZ p' (W1 i g') s':=funext fun j=>by
   by_cases e : j = i<;>simp[lc,W1,e,KZ,hm]
 rcases hfb lc (by by_cases e : s' = 0<;>[simp[lc,W1,KZ,hi.symm,hb'.1,e];
     simp only[KZ,hb'.1,Ne.symm e,↓reduceIte,e,
       lc]]) (by simp only[W1,KZ,hm,↓reduceIte,update_self,lc])
   (by rintro rfl;rwa [QB] at ul) with ⟨hf,hbw⟩
 exact ZO (ZF hs (hp ▸ (zT p i g).1) (zT p i g).2 (ul ▸ hf) (ul ▸ hbw) fun j hj =>
   by simp only[W1,ne_eq,show j ≠ i from fun e=>hj (e ▸ hm),not_false_eq_true,update_of_ne])
   (ql hb s0.1 ⟨i,s0.2⟩) (ql hb' (hm ▸ hb'.2.1 i) ⟨i,hm.ge⟩)
private lemma Jh {M : kj K PC} {pc : PC} {i : Fin K} {p : Fin K → ℤ} {a l u : ℕ} (ht :
   (M.op pc).tr hK = i)
   (hk : M.op pc ≠ .nop ∧ ∀ j, M.op pc ≠ .isZero j) (ha : 1 ≤ a) (hpa : p i = a)
   (hb : kk hK p l u) : kU (M.compile hK) hK (ka pc p)
   ⟨(pc, .go), ((a - 1 : ℕ) : ℤ), p, fun _ => .rest⟩ (1 + (a - 1)) l u :=
 have nz : p i ≠ 0:=by omega
 k7 (z4 (s':=0) hb ⟨0,hK⟩ (by simp only[Std.le_refl,hb.1,and_self]) rfl
     (by cases ho : M.op pc<;>simp_all [wE,kS.tr,KZ,hb.1])
     (by simp only[wF,KZ,hb.1,↓reduceIte,ht,nz,and_self]))
   (ZJ (fun k=>⟨(pc,.go),k,p,fun _=>.rest⟩) (a - 1)
     (fun _ _=>ql hb (by positivity) ⟨i,by omega⟩) fun k _=>ZK rfl
       (by simp[wE,KZ,ht,hb.1,hpa,show (a : ℤ) ≠ k + 1 by omega])
       (by simp[wF,KZ,hb.1,show (0 : ℤ) ≠ k + 1 by omega]))
private lemma zR {M : kj K PC} {pc : PC} {b : Bool} (i : Fin K) {p : Fin K → ℤ} {a l u : ℕ}
   (ht : (M.op pc).tr hK = i ∧ qn (M.op pc) b = true) (ha : 1 ≤ a) (hpa : p i = a)
   (hb : kk hK p l u) (hinv : kt M p (M.next pc b) = (pc, b)) : kU
   (M.compile hK) hK ⟨(pc, .ret b), a, p, fun _ => .rest⟩ (ka (M.next pc b) p) a l u:=by
 simpa [ka,show a - 1 + 1 = a by omega] using k7
   (ZJ (M:=M) (fun k=>⟨(pc,.ret b),((a - k : ℕ) : ℤ),p,fun _=>.rest⟩) (a - 1)
     (fun _ _=>ql hb (by positivity) ⟨i,by omega⟩) fun k _ =>
       ZK (by change _ + -1 = _;omega)
         (by simp only[wE,KZ,hb.1,show (0 : ℤ) ≠ ((a - (k + 1) : ℕ) : ℤ) by omega,↓reduceIte,
           reduceCtorEq])
         (by simp only[wF,KZ,ite_eq_right_iff,reduceCtorEq,imp_false,ht.1,hpa,
           show (a : ℤ) ≠ ((a - (k + 1) : ℕ) : ℤ) by omega,↓reduceIte,and_false]))
   (z4 (M:=M) (s':=0) (q':=(M.next pc b,.entry)) hb i (by omega)
     (by change _ + -1 = 0;omega) (by simp only[wE,KZ,hb.1,↓reduceIte])
     (by rcases ht with ⟨rfl,_⟩;have:p ((M.op pc).tr hK) ≠ 0:=by omega
         dsimp only[wF,Wj,KZ]
         cases ho : M.op pc<;>cases b<;>simp_all [qn,kS.tr,hb.1,zU]))
private lemma ZN {M : kj K PC} {pc pc1 : PC} {b : Bool} {i : Fin K} {p : Fin K → ℤ}
   {a l u : ℕ}
   (ht : (M.op pc).tr hK = i ∧ (M.op pc ≠ .nop ∧ ∀ j, M.op pc ≠ .isZero j))
   (h1 : (M.op pc1).tr hK = i ∧ qn (M.op pc1) b = true) (ha : 1 ≤ a) (hpa : p i = a)
   (hb : kk hK p l u) (hinv : kt M p (M.next pc1 b) = (pc1, b))
   (fb : wE hK M ((pc, .go), Wj p a) = ((pc1, .ret b), Wj p a) ∧
     wF hK M ((pc1, .ret b), Wj p a) = ((pc, .go), Wj p a)) :
   kU (M.compile hK) hK (ka pc p) (ka (M.next pc1 b) p) (1 + 2 * a) l u :=
 (show 1 + (a - 1) + 1 + a = 1 + 2 * a by omega) ▸ k7 (k7
   (Jh ht.1 ht.2 ha hpa hb) (z4 hb i (by omega) (by change _ + 1 = _;omega) fb.1 fb.2))
   (zR i h1 ha hpa hb hinv)
private lemma ZI {M : kj K PC} {pc : PC} {m : CtrlMicro} {i : Fin K} (hi : i ≠ ⟨0, hK⟩)
   {g : TrackTag}
   {p : Fin K → ℤ} {a l u : ℕ} (ha : 1 ≤ a) (hpa : p i = a) (hb : kk hK p l u)
   (hop : M.op pc = .inc i ∧ m = .step ∧ g = .d2 ∨ M.op pc = .dec i ∧ m = .step ∧ g = .b0 ∨
     M.op pc = .double i ∧ m = .back ∧ g = .d2 ∨ M.op pc = .div2 i ∧ m = .back ∧ g = .b1) :
   kU (M.compile hK) hK (ka pc p) ⟨(pc, m), a, p, W1 i g⟩ (1 + a) l u:=by
 have h2:=z8 (M:=M) (q:=(pc,.go)) (q':=(pc,m)) (s:=((a - 1 : ℕ) : ℤ)) (s':=a)
   hi .rest g hb hb (by omega)
   (by change _ + 1 = _;omega) (by simp only[hpa,TrackTag.vel,add_zero,
     update_eq_self_iff]) hpa fun _ l0 li _=>by
     rw[if_neg (by omega)] at l0;change _ = some TrackTag.rest at li
     rcases hop with ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ <;>
       simp[wE,wF,h,kS.tr,hi.symm,l0,li,update_eq_self_iff]
 rw[QB] at h2;refine (show 1 + (a - 1) + 1 = 1 + a by omega) ▸ k7 ?_ h2
 rcases hop with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;>
   exact Jh (by simp only[kS.tr,h]) (by simp only[h,ne_eq,reduceCtorEq,not_false_eq_true,
     implies_true,and_self]) ha hpa hb
private lemma Jb {M : kj K PC} {pc : PC} {i : Fin K} (hi : i ≠ ⟨0, hK⟩) {b : Bool}
   {p : Fin K → ℤ}
   {m l u : ℕ} (hop : M.op pc = .dec i ∧ b = false ∨ M.op pc = .div2 i ∧ b = true)
   (hpm : p i = ((m + 1 : ℕ) : ℤ)) (hlo : ∃ j ≠ i, (l : ℤ) ≤ p j)
   (hinv : kt M (update p i m) (M.next pc (if m = 0 then true else b)) =
     (pc, if m = 0 then true else b)) (hb : kk hK p l u) :
   kU (M.compile hK) hK ⟨(pc, .step), ((m + 1 : ℕ) : ℤ), p, W1 i .b0⟩
     (ka (M.next pc (if m = 0 then true else b)) (update p i m)) (1 + m) l u:=by
 let p':=update p i (m : ℤ)
 have hb':=zO hi (by have:=hb.2.2.2 i;omega : m ≤ u) hb (.inr hlo)
 have h1:=z8 (q:=(pc,.step)) (q':=if m = 0 then (M.next pc true,.entry) else
   (pc,.ret b)) (s:=((m + 1 : ℕ) : ℤ)) (s':=m) (p':=p') hi .b0 .rest hb hb' (by omega)
   (by rcases hop with ⟨h,_⟩ | ⟨h,_⟩<;>(dsimp[qj];rw[h];change _ + -1 = _;omega))
   (by simp only[hpm,Nat.cast_add,Nat.cast_one,TrackTag.vel,Int.reduceNeg,add_neg_cancel_right,
     p']) (by simp only[update_self,p']) fun lc l0 li hr=>by
     change lc i = some .b1 at li;by_cases m0 : m = 0
     · subst m0;have h0:=hr rfl;simp only[ite_true,Nat.cast_zero] at l0 hinv h0 ⊢
       rcases hop with ⟨h,_⟩ | ⟨h,_⟩<;>refine ⟨by simp only[wE,h,li,↓reduceIte,l0],?_⟩<;>(
         have elc:update (KZ (update p i 0) (fun _=>.rest) 0) i (some .b1) = lc:=by
           simpa only [p',Wj,Nat.cast_zero,li.symm,update_idem,update_eq_self] using
             congrArg (fun f=>update f i (some TrackTag.b1)) h0.symm
         rw[h0];dsimp only[wF,Wj,KZ]
         simp only[CharP.cast_eq_zero,ne_eq,hi.symm,not_false_eq_true,update_of_ne,hb.1,↓reduceIte,
           zU,hinv,h,update_self,elc,p'])
     · rw[if_neg (by omega)] at l0;rcases hop with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;>
         simp[m0,wE,wF,h,kS.tr,hi.symm,l0,li,update_eq_self_iff]
 rw[QB] at h1;rcases m with _ | m;· exact h1
 simp only[Nat.succ_ne_zero,ite_false] at h1 hinv ⊢
 exact k7 h1 (zR i (by rcases hop with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;>
   simp only[kS.tr,h,qn,and_self]) (by omega) (by simp only[Nat.cast_add,Nat.cast_one,
     update_self,p']) hb' hinv)
private lemma J6 {M : kj K PC} (dbl : Bool) {pc : PC} {i : Fin K} (hi : i ≠ ⟨0, hK⟩)
   {pos : Fin K → ℤ}
   {a l u : ℕ} (hop : M.op pc = if dbl then .double i else .div2 i) (ha : 1 ≤ a) (hpa : pos i = a)
   (hbd : if dbl then 2 * a ≤ u else ∃ j ≠ i, (l : ℤ) ≤ pos j)
   (hinv : kt M (update pos i ((if dbl then 2 * a else a / 2 : ℕ) : ℤ))
     (M.next pc (!dbl && decide (a % 2 = 1))) = (pc, !dbl && decide (a % 2 = 1)))
   (hb : kk hK pos l u) : z3 hK M (ka pc pos)
     (ka (M.next pc (!dbl && decide (a % 2 = 1)))
       (update pos i ((if dbl then 2 * a else a / 2 : ℕ) : ℤ)))
     (if dbl then 1 + 6 * a else 3 * a + 1 + a % 2) l u:=by
 let p t:=if dbl then a + (t + 2) / 3 else a - t / 3
 let v : Fin 3 → TrackTag:=if dbl then ![.d2,.d0,.d1] else ![.b1,.b2,.b0]
 let g t:=v ⟨t % 3,by omega⟩;let uh:=if dbl then 2 * a else (a + 1) / 2
 set k:=a + (uh - 1);let ob:=!dbl && decide (a % 2 = 1)
 have hcb t (ht : t ≤ a + uh) : kk hK (update pos i (p t)) l u:=by
   cases dbl<;>[exact zO hi (by have:=hb.2.2.2 i;dsimp[p];omega) hb (.inr hbd);
     exact zO hi (by dsimp[p,uh] at *;omega) hb (.inl (by rw[hpa];dsimp[p];omega))]
 have m3 t : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2:=by omega
 have hg t : TrackTag.cycle (g t) = g (t + 1):=by
   have e : (t + 1) % 3 = (t % 3 + 1) % 3:=Nat.add_mod t 1 3
   dsimp only[g,v];simp only[e];rcases m3 t with h | h | h<;>simp only[h]<;>cases dbl <;>
     rfl
 have hp t (ht : t < a + uh) : (p t : ℤ) + (g t).vel = p (t + 1):=by
   dsimp only[p,g,v,uh] at ht ⊢;cases dbl<;>rcases m3 t with h | h | h <;>
     (simp only[h,ite_true,ite_false,Bool.false_eq_true] at ht ⊢;dsimp[TrackTag.vel];omega)
 have pb t (h0 : 0 < t) (ht : t < a + uh) : |(t : ℤ) - a| < p t :=
   abs_lt.mpr (by dsimp only[p,uh] at ht ⊢;cases dbl<;>dsimp at ht ⊢<;>omega)
 let f t : RTState K (PC × CtrlMicro) :=
   ⟨(pc,if t < a then .back else .catch),|(t : ℤ) - a|,update pos i (p t),W1 i (g t)⟩
 have r1 : z3 hK M (ka pc pos) (f 0) (1 + a) l u:=by
   simpa [f,show 0 < a from ha,show update pos i (p 0) = pos from
     update_eq_self_iff.mpr (by cases dbl<;>simpa [p] using hpa.symm)] using
     ZI hi ha hpa hb (by cases dbl<;>simp[hop,g,v])
 have hu : 1 ≤ uh:=by cases dbl<;>dsimp[uh]<;>omega
 have r2:=ZJ (M:=M) f k (fun t _=>ql (hcb t (by omega)) (abs_nonneg _) ⟨i,by
     simp only[update_self];rcases t with _ | t;· cases dbl<;>simp[p]
     exact (pb (t + 1) t.succ_pos (by omega)).le⟩) fun t _=>by
   have p1:=pb (t + 1) t.succ_pos (by omega);set s':=|((t + 1:ℕ):ℤ) - a|
   refine ZF (by split_ifs<;>simp[qj,TapeMove.toInt,abs_eq_max_neg]<;>omega)
     (by rw[(zT _ i (g t)).1,update_idem,update_self,hp t (by omega)])
     (hg t ▸ (zT pos i (g t)).2) ?_ ?_ fun _ _=>rfl
   all_goals
     have hz:update pos i (p (t + 1):ℤ) ⟨0,hK⟩ = 0:=by rw[update_of_ne hi.symm,hb.1]
     have hpi:update pos i (p (t + 1):ℤ) i = p (t + 1):=update_self _ _ _
     have htr:(M.op pc).tr hK = i:=by rw[hop];cases dbl<;>rfl
     by_cases c : t + 1 = a
     · have h0:s' = 0:=by dsimp only[s'];rw[c,sub_self,abs_zero]
       have hp0:(p (t + 1):ℤ) ≠ 0:=by rw[← h0];exact p1.ne'
       rw[if_pos (by omega : t < a),if_neg (by omega : ¬t + 1 < a)]
       have h0':|((t + 1:ℕ) : ℤ) - a| = 0:=h0
       simp only[h0',wE,wF,KZ,W1,update_of_ne hi.symm,hb.1,htr,hpi,hp0,
         ↓reduceIte,and_self]
     · have hs0:(0:ℤ) ≠ |((t + 1 : ℕ) : ℤ) - a|:=by
         rw[abs_eq_max_neg];omega
       have hp1:(p (t + 1):ℤ) ≠ |((t + 1 : ℕ) : ℤ) - a|:=p1.ne'
       by_cases lt : t + 1 < a
       · rw[if_pos (by omega : t < a),if_pos lt];cases dbl <;>
           simp only[hop,Bool.false_eq_true,wE,wF,KZ,W1,update_of_ne hi.symm,
             hb.1,hpi,hs0,hp1,↓reduceIte,reduceCtorEq,false_and,and_false]
       · rw[if_neg (by omega : ¬t < a),if_neg lt];cases dbl <;>
           simp only[hop,Bool.false_eq_true,wE,wF,KZ,W1,update_of_ne hi.symm,
             hb.1,hpi,hs0,hp1,↓reduceIte,reduceCtorEq,false_and]
 have ep : p (k + 1) = uh:=by dsimp only[p,uh,k];cases dbl<;>dsimp<;>omega
 have bk1:=ep ▸ hcb (k + 1) (by omega)
 have r5:=z8 (M:=M) (q:=(pc,.catch)) (q':=(pc,if ob then .step else .ret false))
   (s:=((uh - 1 : ℕ) : ℤ)) (s':=uh) hi (g k) (if ob then .b0 else .rest) (hcb k (by omega)) bk1
   ⟨by positivity,by simp;have:=(abs_lt.mp (pb k (by omega) (by omega))).2;omega⟩
   (by change _ + 1 = _;omega) (by simp only[update_self,hp k (by omega),ep,
     update_idem]) (by simp only[update_self]) fun lc l0 li _=>by
     rw[if_neg (by omega)] at l0;rw[hg,show k + 1 = a + uh by omega] at li
     have ul t:lc i = some t → update lc i (some t) = lc:=fun ht =>
       funext fun j=>by by_cases e : j = i<;>simp[e,ht]
     cases dbl<;>rcases a.mod_two_eq_zero_or_one with h | h <;>
       (have hm:(a + uh) % 3 = if ob then 2 else 0:=by
          dsimp only[ob,uh];norm_num [h];omega
        have _:=ul;dsimp only[g,v,ob] at li;norm_num [hm,h] at li
        refine ⟨by simp[ob,h,hop,l0,li,wE],
          by simp[ob,h,hop,l0,li,update_of_ne hi.symm,wF,kS.tr]⟩)
 have rw1:=k7 (by simpa [f,show ¬k < a by omega,(show |(k : ℤ) - a| = (uh - 1 : ℕ) by
   rw[abs_of_nonneg (by omega)];omega)] using k7 r1 r2) r5
 by_cases ho : ob = true
 · have hd : dbl = false:=by cases dbl<;>simp_all [ob]
   have ha1:a % 2 = 1:=by simpa [ob,hd] using ho
   simp only[ho,↓reduceIte] at rw1;simp only[hd,Bool.false_eq_true,↓reduceIte] at hop hbd
   rcases hbd with ⟨j,hj,hjW⟩
   have eu:((a / 2 + 1:ℕ) : ℤ) = uh:=by
     dsimp only[uh];simp only[hd,Bool.false_eq_true,↓reduceIte];omega
   have et:1 + a + k + 1 + (1 + a / 2) = 3 * a + 1 + 1:=by
     dsimp only[k,uh];simp only[hd,Bool.false_eq_true,↓reduceIte];omega
   have hi':kt M (update pos i ((a / 2:ℕ) : ℤ)) (M.next pc true) = (pc,true):=by
     simpa [hd,ha1] using hinv
   have r6:=Jb (M:=M) hi (m:=a / 2) (.inr ⟨hop,rfl⟩) (by simp only[update_self,eu])
     ⟨j,hj,by simp only[ne_eq,hj,not_false_eq_true,update_of_ne,hjW]⟩ (by simpa only [update_idem,
       ite_self] using hi') bk1
   simp only[ite_self,update_idem,eu] at r6
   simpa only [hd,Bool.false_eq_true,Bool.not_false,Bool.true_and,decide_true,↓reduceIte,
     ha1,et] using k7 rw1 r6
 · have hf : ob = false:=Bool.eq_false_iff.mpr ho
   have h0:(if dbl then 2 * a else a / 2) = uh ∧
       1 + a + k + 1 + uh = if dbl then 1 + 6 * a else 3 * a + 1 + a % 2:=by
     dsimp only[k,uh]
     cases dbl
     · have:a % 2 ≠ 1:=by simpa [ob] using hf
       simp only[Bool.false_eq_true,↓reduceIte];omega
     · change 2 * a = 2 * a ∧ 1 + a + (a + (2 * a - 1)) + 1 + 2 * a = 1 + 6 * a;omega
   simp only[hf,Bool.false_eq_true,↓reduceIte,QB] at rw1
   have hi':kt M (update pos i (uh:ℤ)) (M.next pc false) = (pc,false):=by
     rw[← h0.1];exact hf ▸ hinv
   have r6:=k7 rw1
     (zR i (by cases dbl<;>simp[hop,kS.tr,qn]) hu (by simp only[update_self]) bk1 hi')
   change z3 hK M _ (ka (M.next pc ob) _) _ _ _
   simpa only [hf,h0.1,h0.2] using r6
end
section
open Function
variable {K : ℕ} {PC : Type} [Fintype PC] [DecidableEq PC] {hK : 0 < K}
private lemma KD (M : kj K PC) {pc : PC} {pos : Fin K → ℤ} {Wlo Whi : ℕ}
   (hop : M.op pc = .nop)
   (hinv : kt M pos (M.next pc false) = (pc, false)) (hb : kk hK pos Wlo Whi) :
   kU (M.compile hK) hK (ka pc pos) (ka (M.next pc false) pos) 1 Wlo Whi :=
 z4 (s':=0) hb ⟨0,hK⟩ (by simp only[Std.le_refl,hb.1,and_self]) rfl (by simp only[wE,KZ,hb.1,
   ↓reduceIte,hop])
   (by dsimp only[wF,Wj,KZ];simp only[hb.1,↓reduceIte,zU,hinv,hop])
private lemma Wv (M : kj K PC) {pc : PC} {idx : Fin K} {pos : Fin K → ℤ}
   {Wlo Whi : ℕ}
   (hop : M.op pc = .isZero idx)
   (hinv : kt M pos (M.next pc (decide (pos idx = 0))) = (pc, decide (pos idx = 0)))
   (hb : kk hK pos Wlo Whi) : kU (M.compile hK) hK (ka pc pos)
   (ka (M.next pc (decide (pos idx = 0))) pos) 1 Wlo Whi :=
 z4 (s':=0) hb ⟨0,hK⟩ (by simp only[Std.le_refl,hb.1,and_self]) rfl
   (by by_cases h : pos idx = 0<;>simp[wE,KZ,hb.1,hop,h])
   (by dsimp only [wF,Wj,KZ]; by_cases h : pos idx = 0 <;>
         simp only[h,decide_true,decide_false] at hinv ⊢<;>simp[hb.1,zU,hinv,hop,h])
private lemma w9 (M : kj K PC) {pc : PC} {idx : Fin K} {pos : Fin K → ℤ}
   {a Wlo Whi : ℕ}
   (hop : M.op pc = .bounce idx) (ha1 : 1 ≤ a) (hpa : pos idx = (a : ℤ))
   (hinv : kt M pos (M.next pc false) = (pc, false)) (hb : kk hK pos Wlo Whi) :
   kU (M.compile hK) hK (ka pc pos) (ka (M.next pc false) pos) (1 + 2 * a) Wlo Whi :=
 ZN (by simp only[kS.tr,hop,ne_eq,reduceCtorEq,not_false_eq_true,implies_true,
   and_self]) (by simp only[kS.tr,hop,qn,and_self]) ha1 hpa hb hinv
   (by simp only[wE,KZ,hb.1,show (0 : ℤ) ≠ a by omega,↓reduceIte,kS.tr,hop,hpa,and_self,wF])
private lemma w6 (M : kj K PC) {pc : PC} {idx : Fin K} (hidx : idx ≠ ⟨0, hK⟩)
   {pos : Fin K → ℤ}
   {a Wlo Whi : ℕ} (hop : M.op pc = .inc idx) (hpa : pos idx = (a : ℤ)) (haW : a + 1 ≤ Whi)
   (hinv : kt M (update pos idx ((a + 1 : ℕ) : ℤ)) (M.next pc false) = (pc, false))
   (hb : kk hK pos Wlo Whi) : kU (M.compile hK) hK (ka pc pos)
   (ka (M.next pc false) (update pos idx ((a + 1 : ℕ) : ℤ))) (2 * a + 3) Wlo Whi:=by
 have hb':=zO hidx haW hb (.inl (by omega))
 have h1 : z3 hK M (ka pc pos) ⟨(pc,.step),a,pos,W1 idx .d2⟩ (1 + a) Wlo Whi:=by
   rcases a with _ | a;swap;· exact ZI hidx (by omega) hpa hb (.inl ⟨hop,rfl,rfl⟩)
   simpa [ka,QB] using z8 (s:=0) (s':=0) hidx .rest .d2 hb hb (by omega) rfl
     (by simp only[hpa,CharP.cast_eq_zero,TrackTag.vel,add_zero,
       update_eq_self_iff]) (by simpa using hpa) fun _ l0 li _=>by
       simp_all [TrackTag.cycle,wE,wF,hidx.symm,update_eq_self_iff]
 have h2:=z8 (q:=(pc,.step)) (q':=(pc,.ret false)) (s:=a) (s':=((a + 1 : ℕ) : ℤ))
   hidx .d2 .rest hb hb' (by omega) (by dsimp[qj];rw[hop];rfl) (by simp[hpa,
     TrackTag.vel]) (by simp only[Nat.cast_add,Nat.cast_one,update_self])
   fun lc l0 li _=>by
     rw[if_neg (by omega)] at l0;change lc idx = some .d0 at li
     have ul:update lc idx (some .d0) = lc:=funext fun j=>by
       by_cases e : j = idx<;>simp[e,li]
     simp only[wE,hop,l0,li,and_self,↓reduceIte,wF,ne_eq,hidx.symm,not_false_eq_true,update_of_ne,
       kS.tr,update_self,update_idem,ul]
 rw[QB] at h2;exact (show 1 + a + 1 + (a + 1) = 2 * a + 3 by omega) ▸ k7 (k7
   h1 h2) (zR idx (by simp only[kS.tr,hop,qn,and_self]) (by omega) (by simp only[Nat.cast_add,
     Nat.cast_one,update_self]) hb' hinv)
private lemma wY (M : kj K PC) {pc : PC} {idx : Fin K} (hidx : idx ≠ ⟨0, hK⟩)
   {pos : Fin K → ℤ}
   {a Wlo Whi : ℕ} (hop : M.op pc = .dec idx) (ha1 : 1 ≤ a) (hpa : pos idx = (a : ℤ))
   (hlo' : ∃ j, j ≠ idx ∧ (Wlo : ℤ) ≤ pos j)
   (hinv : kt M (update pos idx ((a - 1 : ℕ) : ℤ)) (M.next pc (decide (a = 1))) =
     (pc, decide (a = 1))) (hb : kk hK pos Wlo Whi) :
   kU (M.compile hK) hK (ka pc pos)
     (ka (M.next pc (decide (a = 1))) (update pos idx ((a - 1 : ℕ) : ℤ)))
     (1 + 2 * a) Wlo Whi:=by
 have he : (if a - 1 = 0 then true else false) = decide (a = 1):=by simp;omega
 have h2:=Jb hidx (m:=a - 1) (.inl ⟨hop,rfl⟩) (by rw[hpa];omega) hlo' (by rwa [he]) hb
 rw[he,show ((a - 1 + 1 : ℕ) : ℤ) = a by omega] at h2
 exact (show 1 + a + (1 + (a - 1)) = 1 + 2 * a by omega) ▸
   k7 (ZI hidx ha1 hpa hb (.inr (.inl ⟨hop,rfl,rfl⟩))) h2
private lemma w8 (M : kj K PC) {pc : PC} {idx : Fin K} (hidx : idx ≠ ⟨0, hK⟩)
   {pos : Fin K → ℤ}
   {a Wlo Whi : ℕ} (hop : M.op pc = .double idx) (ha1 : 1 ≤ a) (hpa : pos idx = (a : ℤ))
   (h2a : 2 * a ≤ Whi)
   (hinv : kt M (update pos idx ((2 * a : ℕ) : ℤ)) (M.next pc false) = (pc, false))
   (hb : kk hK pos Wlo Whi) : kU (M.compile hK) hK (ka pc pos)
   (ka (M.next pc false) (update pos idx ((2 * a : ℕ) : ℤ))) (1 + 6 * a) Wlo Whi :=
 J6 true hidx hop ha1 hpa h2a hinv hb
private lemma Wu (M : kj K PC) {pc : PC} {idx jdx : Fin K} (hij : idx ≠ jdx)
   {pos : Fin K → ℤ}
   {a Wlo Whi : ℕ} (hop : M.op pc = .cmp idx jdx) (ha1 : 1 ≤ a) (hpa : pos idx = (a : ℤ))
   (hle : pos idx ≤ pos jdx)
   (hinv : kt M pos (M.next pc (decide (pos idx = pos jdx))) =
     (pc, decide (pos idx = pos jdx))) (hb : kk hK pos Wlo Whi) :
   kU (M.compile hK) hK (ka pc pos)
     (ka (M.next pc (decide (pos idx = pos jdx))) pos) (1 + 2 * a) Wlo Whi :=
 have _:=hij;have _:=hle;ZN (by simp only[kS.tr,hop,ne_eq,reduceCtorEq,not_false_eq_true,
   implies_true,and_self])
   (by simp only[kS.tr,hop,qn,and_self]) ha1 hpa hb hinv (by
     by_cases e : pos jdx = a<;>simp[wE,wF,hop,kS.tr,KZ,hb.1,hpa,e,
       show (0 : ℤ) ≠ a by omega,eq_comm])
private lemma q3 (M : kj K PC) {pc : PC} {idx : Fin K} (hidx : idx ≠ ⟨0, hK⟩)
   {pos : Fin K → ℤ}
   {n Wlo Whi : ℕ} (hop : M.op pc = .div2 idx) (hn1 : 1 ≤ n) (hpn : pos idx = (n : ℤ))
   (hlo' : ∃ j, j ≠ idx ∧ (Wlo : ℤ) ≤ pos j)
   (hinv : kt M (update pos idx ((n / 2 : ℕ) : ℤ)) (M.next pc (decide (n % 2 = 1))) =
     (pc, decide (n % 2 = 1))) (hb : kk hK pos Wlo Whi) :
   kU (M.compile hK) hK (ka pc pos)
     (ka (M.next pc (decide (n % 2 = 1))) (update pos idx ((n / 2 : ℕ) : ℤ)))
     (3 * n + 1 + n % 2) Wlo Whi :=
 J6 false hidx hop hn1 hpn hlo' hinv hb
private lemma wa (M : kj K PC) {pcLt pcEq pcOut : PC} {idx jdx : Fin K}
   {pos : Fin K → ℤ}
   {a Wlo Whi : ℕ} (hopL : M.op pcLt = .assertLt idx jdx) (hopE : M.op pcEq = .assertEq idx jdx)
   (hnL : M.next pcLt false = pcOut) (hnE : M.next pcEq false = pcOut)
   (hjz : M.joinZero pcOut = none) (hpL : M.prev pcOut false = (pcLt, false))
   (hpE : M.prev pcOut true = (pcEq, false)) (ha1 : 1 ≤ a) (hpa : pos idx = (a : ℤ))
   (hle : pos idx ≤ pos jdx) (hb : kk hK pos Wlo Whi) : kU (M.compile hK) hK
   (ka (if pos idx = pos jdx then pcEq else pcLt) pos) (ka pcOut pos) (1 + 2 * a) Wlo Whi
   :=
 have _:=hle;hnL ▸ ZN (by split_ifs<;>simp[hopL,hopE,kS.tr])
   (by simp only[kS.tr,hopL,qn,and_self]) ha1 hpa hb (by simp only[kt,hnL,hjz,hpL]) (by
     have:(0 : ℤ) ≠ a:=by omega
     by_cases e : pos jdx = a<;>[simp_all [wE,wF,kS.tr,KZ,hb.1];
       simp_all [wE,wF,kS.tr,KZ,hb.1,Ne.symm e]])
end
section
open Function Finset Real
private lemma Ja {K : ℕ} {Q : Type} (S : kO K Q) (hK : 0 < K)
   (st : ℕ → RTState K Q) (T lo hi : ℕ → ℕ) (hp : ∀ k, 1 ≤ T k)
   (hr : ∀ k, kU S hK (st k) (st (k + 1)) (T k) (lo k) (hi k)) :
   let cum n:=∑ k ∈ range n, T k
   StrictMono cum ∧ ∀ t,∃ k,cum k ≤ t ∧ t < cum (k + 1) ∧
     Qg hK (lo k) (hi k) ((kL S)^[t] (st 0)):=by
 intro cum;have sc k : cum (k + 1) = cum k + T k:=sum_range_succ T k
 have sm : StrictMono cum:=strictMono_nat_of_lt_succ fun k=>by rw[sc];linarith [hp k]
 have it k : (kL S)^[cum k] (st 0) = st k :=
   Nat.rec rfl (fun k ih=>by rw[sc,add_comm,iterate_add_apply,ih,(hr k).1]) k
 refine ⟨sm,fun t=>?_⟩;have hx : ∃ n,t < cum n:=⟨_,t.lt_succ_self.trans_le (sm.id_le _)⟩
 have h0:=Nat.find_spec hx;have : 1 ≤ Nat.find hx :=
   Nat.pos_of_ne_zero fun e=>by simp only[e,range_zero,sum_empty,not_lt_zero,cum] at h0
 set k:=Nat.find hx - 1;have h1 : cum k ≤ t:=not_lt.mp (Nat.find_min hx (by omega))
 rw[show Nat.find hx = k + 1 by omega] at h0;exact ⟨k,h1,h0,by
   rw[← Nat.sub_add_cancel h1,iterate_add_apply,it];exact (hr k).2 _ (by have:=sc k;omega)⟩
private def Qf : kj 4 (Fin 5 × Bool) where
 op:=fun (s,b)=>match s.1 with
   | 0 | 3=>.inc (if b then 2 else 3) | 1=>.bounce 1 | 2=>.dec (if b then 3 else 2)
   | _=>.double 1
 next:=fun (s,b) z=>match s.1 with
   | 0=>(1,b) | 1=>(2,b) | 2=>(if z then 3 else 0,b) | 3=>(4,b) | _=>(0,!b)
 joinZero:=fun (s,b)=>if s.1 = 0 then some (if b then 2 else 3) else none
 prev:=fun (s,b) jb=>match s.1 with
   | 0=>(if jb then (4,!b) else (2,b),false) | 1=>((0,b),false) | 2=>((1,b),false)
   | 3=>((2,b),true) | _=>((3,b),false)
private lemma ZR : 2 / 3 < log 2 ∧ log 2 < 1 ∧ exp 1 < 3:=by
 have ub (m k : ℕ) (c : ℝ) (hm : 1 < (m : ℝ)) (hc : ((m : ℝ) / (m - 1)) ^ k < c) : exp
   (k * (m : ℝ)⁻¹) < c:=by
   have h:=add_one_le_exp (-(m:ℝ)⁻¹);rw[show -(m:ℝ)⁻¹ + 1 = (m - 1) / m by
     field_simp;ring,exp_neg,le_inv_comm₀ (div_pos (by linarith) (by linarith))
     (by positivity),inv_div] at h
   exact exp_nat_mul (m : ℝ)⁻¹ k ▸ (pow_le_pow_left₀ (by positivity) h k).trans_lt hc
 exact ⟨(lt_log_iff_exp_lt (by norm_num)).mpr (by convert ub 30 20 2 (by norm_num) (by norm_num)
                                                  norm_num),
   (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [add_one_lt_exp one_ne_zero]),
   by convert ub 6 6 3 (by norm_num) (by norm_num);norm_num⟩
private lemma J5 : Monotone linLogGrowth:=monotone_nat_of_le_succ fun n => by
 rcases ZR with ⟨l2,l2u,e3⟩;rcases n with _ | n
 · have l3 : log 3 < 3 / 2:=by
     rw[show (3 : ℝ) = 2 * (3 / 2) by norm_num,log_mul (by norm_num) (by norm_num)]
     linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
   have:=(div_lt_iff₀ (by linarith)).mpr (by linarith : (2 : ℝ) < 3 * log 2)
   have:=(le_div_iff₀ (log_pos (by linarith : (1 : ℝ) < 3))).mpr (by linarith : 2 * log 3 ≤ 3)
   exact (Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by push_cast;linarith))).trans
     (b:=3) (Nat.le_floor (by push_cast;linarith))
 · set x:=((n + 3 : ℕ) : ℝ);have hx : 3 ≤ x:=by dsimp[x];norm_cast;omega
   have lx:1 < log x:=(lt_log_iff_exp_lt (by linarith)).mpr (e3.trans_le hx)
   have hl:log (x + 1) - log x ≤ x⁻¹:=by
     rw[← log_div (by linarith) (by linarith),show (x + 1) / x = 1 + x⁻¹ by field_simp]
     linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + x⁻¹)]
   have:=mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ x);rw[mul_inv_cancel₀ (by linarith)]
     at this
   refine Nat.floor_mono (add_le_add_right ((div_le_div_iff₀ (log_pos (by exact_mod_cast
     (by omega : 1 < n + 1 + 2))) (log_pos (by exact_mod_cast (by omega : 1 < n + 1 + 1 + 2)))).mpr
     ?_) 1)
   rw[show ((n + 1 + 2 : ℕ) : ℝ) = x from rfl,show ((n + 1 + 1 + 2 : ℕ) : ℝ) = x + 1 by
     dsimp[x];push_cast;ring];rw[mul_sub] at this;linarith

/-- `linLogGrowth` is realized by weight-`5` unit-weight and radius-1 reversible CAs. -/
theorem linear_div_log_reversibleRealizable :
    IsUnitWeightReversibleRealizableGrowthWithWeight 5 linLogGrowth ∧
      IsRadiusOneReversibleRealizableGrowth linLogGrowth := by
 have h4 : 0 < 4:=Nat.zero_lt_succ 3;let S:=Qf.compile h4
 let llP (b : Bool) (W a c : ℕ) : Fin 4 → ℤ := ![0,W,if b then c else a,if b then a else c]
 let llT j:=j * (2 * 2 ^ j + 2 * j + 5) + (2 * j + 3) + (1 + 6 * 2 ^ j)
 have stg j (hj : 2 ≤ j) b : kU S h4 (ka (0,b) (llP b (2 ^ j) j 0))
   (ka (0,!b) (llP (!b) (2 ^ (j + 1)) (j + 1) 0)) (llT j) (2 ^ j) (2 ^ (j + 1)):=by
   set W:=2 ^ j;have:=j.lt_two_pow_self;have w1 : 1 ≤ W:=Nat.one_le_pow j 2 (by omega)
   have cb a c V (h : a ≤ V ∧ c ≤ V ∧ W ≤ V) : kk h4 (llP b W a c) W V :=
     ⟨rfl,fun i=>by cases b<;>fin_cases i<;>exact Nat.cast_nonneg _,⟨1,le_rfl⟩,
      fun i=>by rcases h with ⟨h1,h2,h3⟩;cases b<;>fin_cases i <;>
        exact Nat.cast_le.mpr (by first | exact h1 | exact h2 | exact h3 | exact V.zero_le)⟩
   have ua (v : ℕ) a c : update (llP b W a c) (if b then 3 else 2) v = llP b W v c:=by
     ext i;cases b<;>fin_cases i<;>rfl
   have uc (v : ℕ) a c : update (llP b W a c) (if b then 2 else 3) v = llP b W a v:=by
     ext i;cases b<;>fin_cases i<;>rfl
   let D:=2 * W + 2 * j + 5;have lp k (hk : k ≤ j) : kU S h4 (ka (0,b) (llP b W j 0))
     (ka (if k = j then 3 else 0,b) (llP b W (j - k) k)) (k * D) W W:=by
     induction k with
     | zero => rw [if_neg (by omega), Nat.sub_zero, zero_mul]
               exact Kd S h4 (ql (cb j 0 W (by omega)) le_rfl ⟨0,le_rfl⟩)
     | succ k ih =>
       have b1:=cb (j - k) (k + 1) W (by omega);have r0:=ih (by omega)
       rw[if_neg (by omega)] at r0
       have zb : decide (j - k = 1) = decide (k + 1 = j):=decide_eq_decide.mpr (by omega)
       have e1:=uc (k + 1) (j - k) k ▸ w6 Qf (pc:=(0,b)) (by cases b<;>nofun) rfl
         (by cases b<;>rfl) (by omega) rfl (cb (j - k) k W (by omega))
       have kn : decide ((k : ℤ) + 1 = 0) = false:=decide_eq_false (by omega)
       have e3:=wY Qf (pc:=(2,b)) (by cases b<;>nofun) (a:=j - k) rfl (by omega)
         (by cases b<;>rfl) ⟨1,by cases b<;>nofun,le_rfl⟩ (by
           rw[ua,zb];by_cases h : k + 1 = j<;>simp only[h,decide_true,decide_false] <;>
             [rfl;(cases b<;>(
               change (if decide (((k + 1 : ℕ) : ℤ) = 0) then _ else _,false) = _
               push_cast;rw[kn];rfl))]) b1
       rw[ua,zb,show j - k - 1 = j - (k + 1) by omega,show Qf.next (2,b) _ =
         (if k + 1 = j then 3 else 0,b) by
           by_cases h : k + 1 = j<;>simp only[h,decide_true,decide_false,ite_true,ite_false]
           exacts [rfl,rfl]] at e3
       exact (show k * D + (2 * k + 3 + (1 + 2 * W) + (1 + 2 * (j - k))) = (k + 1) * D by
         rw[Nat.add_mul,Nat.one_mul];dsimp[D];omega) ▸
         k7 r0 (k7 (k7 e1
           (w9 Qf (pc:=(1,b)) rfl w1 rfl rfl b1)) e3)
   have u1 : update (llP b W 0 (j + 1)) 1 ((2 * W : ℕ) : ℤ) = llP (!b) (2 * W) (j + 1) 0:=by
     ext i;cases b<;>fin_cases i<;>rfl
   have e5:=u1 ▸ w8 Qf (pc:=(4,b)) (idx:=1)
     (Fin.ne_of_val_ne one_ne_zero) rfl w1 rfl le_rfl
     (by rw[u1];cases b<;>rfl) (cb 0 (j + 1) (2 * W) (by omega))
   have r0:=lp j le_rfl;simp only[ite_true,Nat.sub_self] at r0
   change kU _ _ _ (ka (0,!b) _) _ _ _ at e5
   simpa [llT,D,W,pow_succ'] using k7 (k7 (J4 r0 le_rfl (by omega))
     (uc (j + 1) 0 j ▸ w6 Qf (pc:=(3,b)) (by cases b<;>nofun) rfl
       (by cases b<;>rfl) (by omega) rfl (cb 0 j (2 * W) (by omega)))) e5
 let pr k:=decide (k % 2 = 1)
 let st k:=ka ((0,pr k) : Fin 5 × Bool) (llP (pr k) (2 ^ (k + 2)) (k + 2) 0)
 have hst j (hj : 2 ≤ j) : 2 * j * 2 ^ j ≤ llT j ∧ llT j ≤ 16 * j * 2 ^ j:=by
   have:=j.lt_two_pow_self.le;have:=Nat.pow_le_pow_right zero_lt_two hj
   have:=Nat.mul_le_mul_left j ‹j ≤ 2 ^ j›;have:=Nat.le_mul_of_pos_left (2 ^ j) (by omega : 0 < j)
   have : j * (2 * 2 ^ j + 2 * j + 5) = 2 * (j * 2 ^ j) + 2 * (j * j) + 5 * j:=by
     simp only[Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm j 5]
   have:=Nat.mul_le_mul_right (2 ^ j) hj
   rw[Nat.mul_assoc 2,Nat.mul_assoc 16];dsimp[llT];exact ⟨by omega,by omega⟩
 let cum n:=∑ k ∈ range n,llT (k + 2)
 rcases Ja S h4 st (fun k=>llT (k + 2)) (fun k=>2 ^ (k + 2)) (fun k=>2 ^ (k + 3))
   (fun _=>by dsimp[llT];omega) (fun k=>by
     simpa [st,pr,show (!decide (k % 2 = 1)) = decide ((k + 1) % 2 = 1) by
       rcases k.mod_two_eq_zero_or_one with h | h<;>simp[h,show (k + 1) % 2 = 1 - k % 2 by
         omega]] using stg (k + 2) (by omega) (pr k)) with ⟨sm,orb⟩
 have sc k : cum (k + 1) = cum k + llT (k + 2):=sum_range_succ _ k
 have hhi k : cum k ≤ 32 * (k + 2) * 2 ^ (k + 2):=Nat.rec (by simp only[Nat.zero_eq,range_zero,
   sum_empty,zero_add,Nat.reduceMul,Nat.reducePow,zero_le,cum]) (fun k ih=>by
   rw[sc,show k + 1 + 2 = (k + 2) + 1 by omega,pow_succ]
   have:=(hst (k + 2) (by omega)).2;have : 32 * ((k + 2) + 1) * (2 ^ (k + 2) * 2) =
     64 * ((k + 2) * 2 ^ (k + 2)) + 64 * 2 ^ (k + 2):=(by ring)
   have := Nat.mul_assoc 32 (k + 2) (2 ^ (k + 2))
   have := Nat.mul_assoc 16 (k + 2) (2 ^ (k + 2));omega) k
 have hlo k : (k + 2) * 2 ^ (k + 3) ≤ cum (k + 1):=by
   rw[sc,pow_succ];have:=(hst (k + 2) (by omega)).1
   rw[← Nat.mul_assoc,Nat.mul_right_comm _ _ 2,Nat.mul_comm (k + 2) 2];omega
 rcases ZR with ⟨l2,l2u,_⟩;refine S.realizes h4 (st 0) linLogGrowth J5 (fun t =>
     let ⟨_,_,_,a,b,c,d,e,_⟩ := orb t
     ⟨a,b,c,d,(Nat.one_le_pow _ 2 (by omega)).trans e⟩)
   ⟨326,16,by omega,by omega,fun t=>?_,fun t=>?_⟩
 · rcases orb (326 * t) with ⟨kr,_,hkr,_,_,_,_,hw,_⟩;rcases orb t with ⟨k,hk1,hk2,_⟩
   have : k ≤ kr:=not_lt.mp fun h =>
     hkr.not_ge ((sm.monotone (Nat.succ_le_of_lt h)).trans (hk1.trans (by omega)))
   set x:=((t + 2 : ℕ) : ℝ);have ll : ((k + 3 : ℕ) : ℝ) / 5 ≤ log x:=by
     have h2t : 2 ^ (k + 1) ≤ t + 2:=by
       rcases k with _ | k;· omega
       have:=(Nat.le_mul_of_pos_left (2 ^ (k + 3)) (Nat.succ_pos _)).trans ((hlo k).trans hk1)
       rw[show k + 3 = (k + 1 + 1) + 1 by omega,pow_succ' 2 (k + 1 + 1)] at this;omega
     have h:=log_le_log (by positivity)
       (show (2 : ℝ) ^ (k + 1) ≤ x by dsimp only[x];exact_mod_cast h2t)
     rw[log_pow] at h;push_cast at h ⊢
     linarith [mul_le_mul_of_nonneg_left l2.le (add_nonneg k.cast_nonneg zero_le_one)]
   have : x ≤ 65 * (k + 3 : ℕ) * (2 ^ (k + 2) : ℕ):=by dsimp only[x];exact_mod_cast (by
     have h:=hk2.trans_le (hhi (k + 1));rw[show k + 1 + 2 = k + 2 + 1 by omega,pow_succ] at h
     linarith : t + 2 ≤ 65 * (k + 3) * 2 ^ (k + 2))
   refine (Nat.floor_le_of_le ?_).trans (Nat.mul_le_mul_left _
     ((Nat.pow_le_pow_right (by omega) (by omega : k + 2 ≤ _)).trans hw))
   have hq:=(div_le_iff₀ (lt_of_lt_of_le (by positivity) ll)).mpr
     (by
       have h9:=mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (2 ^ (k + 2)))
       rw[← mul_div_assoc,mul_comm _ ((k + 3 : ℕ) : ℝ)] at h9
       linarith [mul_assoc 65 ((k + 3 : ℕ) : ℝ) (2 ^ (k + 2) : ℕ),
         mul_assoc 325 ((2 ^ (k + 2) : ℕ) : ℝ) (log x)] : x ≤ 325 * (2 ^ (k + 2) : ℕ) * log x)
   have p2 : (1 : ℝ) ≤ (2 ^ (k + 2) : ℕ):=by exact_mod_cast Nat.one_le_pow (k + 2) 2 (by omega)
   change 1 + _ ≤ _;dsimp only[x] at hq;push_cast at hq p2 ⊢;linarith
 · rcases orb t with ⟨_ | k,hk1,hk2,_,_,_,_,_,hw⟩
   · linarith [show _ ≤ 8 from hw,show 1 ≤ linLogGrowth (16 * t) from Nat.floor_pos.mpr
       (le_add_of_nonneg_right (div_nonneg (by positivity) (log_nonneg (by norm_cast;omega))))]
   · let x : ℝ := (t + 2 : ℕ);let m:=2 * k + 14
     have lu : log x ≤ (m : ℕ):=by
       have h1 : t + 2 ≤ 2 ^ m:=(show t + 2 ≤ (32 * (k + 4) + 1) * 2 ^ (k + 4) by
         linarith [hk2.trans_le (hhi (k + 2)),Nat.one_le_pow (k + 4) 2 (by omega)]).trans
         (by rw[show m = 6 + (k + 4) + (k + 4) by omega,pow_add 2 (_ + _),pow_add 2 6]
             exact Nat.mul_le_mul_right _ (by have := (k + 4).lt_two_pow_self;omega))
       exact (log_le_log (by positivity)
         (show x ≤ (2 : ℝ) ^ m by dsimp only[x];exact_mod_cast h1)).trans
         (by rw[log_pow];exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2u.le)
     have hn : ((2 ^ (k + 4) : ℕ) : ℝ) * (m : ℕ) ≤ 16 * x:=by dsimp only[x];exact_mod_cast (by
       rw[show k + 4 = k + 3 + 1 by omega,pow_succ]
       dsimp only[m]
       have:=(hlo k).trans hk1;have : 2 ^ (k + 3) * 2 * (2 * k + 14) =
         4 * ((k + 2) * 2 ^ (k + 3)) + 20 * 2 ^ (k + 3):=(by ring)
       have:=Nat.mul_le_mul_right (2 ^ (k + 3)) (show 2 ≤ k + 2 by omega)
       dsimp only[cum] at *;rw[Nat.two_mul] at this;omega : 2 ^ (k + 4) * m ≤ _)
     have gr : ((2 ^ (k + 4) : ℕ) : ℝ) ≤ 16 * linLogGrowth t :=
       ((le_div_iff₀ (log_pos (by dsimp[x];norm_cast;omega))).mpr
         ((mul_le_mul_of_nonneg_left lu (by positivity)).trans hn)).trans (by
           rw[← mul_div_assoc'];dsimp only[linLogGrowth,x]
           linarith [(Nat.lt_floor_add_one (1 + ((t + 2 : ℕ) : ℝ) / log (t + 2 : ℕ))).le])
     exact hw.trans ((show 2 ^ (k + 4) ≤ 16 * linLogGrowth t by exact_mod_cast gr).trans
       (Nat.mul_le_mul_left 16 (J5 (by omega))))

/-- `linLogGrowth` is not asymptotically equivalent to any `powerGrowth r`. -/
theorem not_powerGrowth_asympEquiv_linear_div_log (r : ℝ) :
    ¬ AsympEquiv (powerGrowth r) linLogGrowth := by
 rintro ⟨a,b,ha,hb,h1,h2⟩;by_cases hr : 1 ≤ r
 · let k:=8 * a ^ 2;let n:=2 ^ k;set L:=log (a * n + 2 : ℕ)
   have hL : 4 * (a : ℝ) ^ 2 < L:=by
     have:=log_le_log (by positivity) (show (2 : ℝ) ^ k ≤ (a * n + 2 : ℕ) by
       exact_mod_cast (by have := Nat.le_mul_of_pos_left n ha;omega : n ≤ a * n + 2))
     rw[log_pow] at this;dsimp[k,L] at this ⊢;push_cast at this ⊢
     linarith [mul_lt_mul_of_pos_left ZR.1 (show (0 : ℝ) < 8 * a ^ 2 by positivity),
       sq_nonneg (a : ℝ)]
   have lp : 0 < L:=lt_trans (by positivity) hL
   have n1 : (1 : ℝ) ≤ (n : ℕ):=by norm_cast;exact Nat.one_le_pow k 2 (by omega)
   have hp : (n : ℝ) ≤ a * (1 + (a * n + 2 : ℕ) / L):=(show (n : ℝ) ≤ n ^ r by
     simpa using rpow_le_rpow_of_exponent_le n1 hr).trans (by
       have h1' : (⌊1 + (n : ℝ) ^ r⌋₊ : ℝ) ≤ a * linLogGrowth (a * n):=by exact_mod_cast h1 n
       have h2' : (linLogGrowth (a * n) : ℝ) ≤ 1 + (a * n + 2 : ℕ) / L :=
         Nat.floor_le (by positivity)
       linarith [(Nat.lt_floor_add_one (1 + (n : ℝ) ^ r)).le,h1',
         mul_le_mul_of_nonneg_left h2' a.cast_nonneg])
   have hm:=(mul_le_mul_of_nonneg_right hp lp.le).trans_eq
     (by field_simp : _ = (a : ℝ) * L + a * (a * n + 2 : ℕ))
   have : 2 * (a : ℝ) + 2 ≤ n:=by
     exact_mod_cast (by
       have := Nat.le_mul_of_pos_left a ha;have := k.lt_two_pow_self
       dsimp[n,k] at *;rw[Nat.pow_two] at *;omega : 2 * a + 2 ≤ n)
   push_cast at hm;have ha1 : (1 : ℝ) ≤ a:=Nat.one_le_cast.mpr ha
   nlinarith only [hL,hm,this,ha1]
 · set e:=min (1 / 3) ((1 - r) / 3);have he : 0 < e:=lt_min (by norm_num) (by linarith)
   have e3 : e ≤ 1 / 3:=min_le_left _ _;have : (1 : ℝ) ≤ b:=by exact_mod_cast hb
   set c:=⌈(3 * (b : ℝ) / e) ^ (1 / e)⌉₊;let n:=c + 1;let x : ℝ := (n + 2 : ℕ)
   have : 3 ≤ x:=by dsimp[x];norm_cast;omega
   have xp : 0 < x:=by linarith
   have be : 3 * (b : ℝ) ≤ e * x ^ e:=(div_le_iff₀' he).mp (by
     simpa [← rpow_mul (by positivity : 0 ≤ 3 * (b : ℝ) / e),he.ne'] using
       rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans
         (show (c : ℝ) ≤ x by dsimp only[x,n];exact_mod_cast (by omega : c ≤ c + 1 + 2))) he.le)
   have pg : (powerGrowth r (b * n) : ℝ) ≤ 2 * x ^ (1 - 2 * e) :=
     (Nat.floor_le (by positivity)).trans (by
       have bx : ((b * n : ℕ) : ℝ) ≤ x ^ (1 + e):=by
         rw[rpow_add xp,rpow_one];push_cast
         have : (b : ℝ) ≤ x ^ e:=le_of_mul_le_mul_left (by
           have hb0 : (0 : ℝ) ≤ b:=b.cast_nonneg
           linarith only [be,hb0,mul_le_mul_of_nonneg_right e3 hb0]) he
         rw[mul_comm];exact mul_le_mul (by dsimp[x];push_cast;linarith) this
           (by positivity) xp.le
       have br : ((b * n : ℕ) : ℝ) ^ r ≤ x ^ (1 - 2 * e) :=
         ((rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.mul_pos hb (by omega))
           (by linarith [min_le_right (1 / 3) ((1 - r) / 3)] : r ≤ 1 - 3 * e)).trans
           (rpow_le_rpow (by positivity) bx (by linarith))).trans
           (by rw[← rpow_mul xp.le]
               exact rpow_le_rpow_of_exponent_le (by linarith)
                 (by linarith [mul_nonneg he.le he.le]))
       linarith [one_le_rpow (by linarith : 1 ≤ x) (by linarith : 0 ≤ 1 - 2 * e)])
   have hel : e * log x ≤ x ^ e:=by
     linarith [log_rpow xp e,log_le_sub_one_of_pos (rpow_pos_of_pos xp e)]
   have pr:=(mul_le_mul (mul_le_mul_of_nonneg_left pg b.cast_nonneg) hel (by positivity)
     (by positivity)).trans_eq (show _ = 2 * (b : ℝ) * x ^ (1 - e) by
       rw[mul_assoc,mul_assoc,← rpow_add xp];rw[show 1 - 2 * e + e = 1 - e by ring];ring)
   have:=(div_le_iff₀ (log_pos (by linarith))).mp (show x / log x ≤ b * powerGrowth r (b * n) by
     have h2' : (⌊1 + x / log x⌋₊ : ℝ) ≤ b * powerGrowth r (b * n):=by
       dsimp only[x];exact_mod_cast h2 n
     linarith [(Nat.lt_floor_add_one (1 + x / log x)).le,h2'])
   have hx1 : x = x ^ e * x ^ (1 - e):=by rw[← rpow_add xp,add_sub_cancel,rpow_one]
   have m1:=mul_le_mul_of_nonneg_right be (rpow_nonneg xp.le (1 - e))
   have m2:=mul_le_mul_of_nonneg_left this he.le
   have m3:=mul_pos (Nat.cast_pos.mpr hb) (rpow_pos_of_pos xp (1 - e))
   rw[mul_assoc e,← hx1] at m1;rw[← mul_assoc,mul_comm e,mul_assoc] at m2
   linarith only [m1,m2,m3,pr]
end
section
open Function Finset Real
private abbrev q5 (m : ℕ) : Fin (m + 2):=⟨1, by omega⟩
private abbrev qk (m : ℕ) (i : Fin m) : Fin (m + 2):=⟨i.1 + 2, by omega⟩
private def wR (m : ℕ) : kj (m + 2) (Fin 6 × Fin (m + 1)) where
 op:=fun (t,k)=>let o:=q5 m;if hk : k.1 < m then let r:=qk m ⟨k.1,hk⟩
     match t.1 with
     | 0=>.inc r | 1=>.cmp r o | 2=>.assertEq r o | 3=>.dec r
     | 4=>if k.1 = 0 then .bounce o else .nop | _=>.assertLt r o
   else if t.1 = 0 then .inc o else if k.1 = 0 then .bounce o else .nop
 next:=fun (t,k) b=>match t.1 with
   | 0=>(if k.1 < m then 1 else 4,k) | 1=>(if b then 2 else 4,k) | 2 | 5=>(3,k)
   | 3=>if b then (0,⟨min m (k.1 + 1),by omega⟩) else (5,k)
   | _=>if k.1 = 0 then (0,0) else (4,⟨k.1 - 1,by omega⟩)
 joinZero:=fun (t,k)=>if h : t.1 = 4 ∧ k.1 < m then some (qk m ⟨k.1,h.2⟩) else none
 prev:=fun (t,k) jb=>match t.1 with
   | 0=>if k.1 = 0 then ((4,0),false) else ((3,⟨k.1 - 1,by omega⟩),true)
   | 1=>((0,k),false) | 2=>((1,k),true) | 3=>((if jb then 2 else 5,k),false)
   | 4 => if hk : k.1 < m then (if jb then (4, ⟨k.1 + 1, by omega⟩) else (1, k), false)
          else ((0,k),false) | _=>((3,k),false)
private noncomputable abbrev z7 (m : ℕ) :=
 kU ((wR m).compile (Nat.zero_lt_succ _)) (Nat.zero_lt_succ _)
private def wO {m : ℕ} (W : ℕ) (c : Fin m → ℕ) (j : Fin (m + 2)) : ℤ :=
 if j.1 = 0 then 0 else if j.1 = 1 then W else if h : j.1 - 2 < m then c ⟨j.1 - 2,h⟩ else 0
private lemma J8 {m W v : ℕ} {c : Fin m → ℕ} (i : Fin m) :
   update (wO W c) (qk m i) (v : ℤ) = wO W (update c i v):=funext fun j => by
 by_cases h : j = qk m i;· subst h;simp[wO]
 have hn : j.1 ≠ i.1 + 2:=fun e=>h (Fin.ext e);simp only[update_of_ne h,wO]
 split_ifs with _ _ hm<;>first | rfl |
   exact congrArg Nat.cast (update_of_ne (zQ (a:=⟨_,hm⟩) (by dsimp;omega)) v c).symm
private lemma z5 {m W l u : ℕ} {c : Fin m → ℕ} (h1 : l ≤ W) (h2 : W ≤ u) (hc : ∀ i, c i ≤ u) :
   kk (Nat.zero_lt_succ _) (wO W c) l u :=
 ⟨rfl,fun j=>by dsimp[wO];split_ifs<;>positivity,⟨q5 m,by simp only[wO,one_ne_zero,
   ↓reduceIte,Nat.cast_le,h1]⟩,
  fun j=>by dsimp[wO];split_ifs with _ _ h <;>
    [omega;omega;exact_mod_cast hc ⟨_,h⟩;omega]⟩
private lemma Jf {m W l u : ℕ} (h1 : l ≤ W) (h2 : W ≤ u) {c : Fin m → ℕ} (hc : ∀ j, c j ≤ u)
   (k : ℕ) (hk : k ≤ m) (hz : ∀ j : Fin m, j.1 < k → c j = 0) :
   z7 m (ka (4, ⟨k, by omega⟩) (wO W c)) (ka (4, 0) (wO W c)) k l u:=by
 induction k with
 | zero=>exact Kd _ _ (ql (z5 h1 h2 hc) le_rfl ⟨0,le_rfl⟩)
 | succ k ih =>
   simpa [Nat.add_comm 1 k] using k7 (KD (wR m) (pc:=(4,⟨k + 1,by omega⟩))
     (by dsimp[wR];split_ifs<;>rfl)
     (by simp[kt,wR,show k < m from hk,wO,hz ⟨k,hk⟩ k.lt_succ_self])
     (z5 h1 h2 hc)) (ih (by omega) fun j hj=>hz j (by omega))
private lemma q0e {m W : ℕ} (hW : 3 ≤ W) (k : ℕ) (hk : k ≤ m) : ∀ c : Fin m → ℕ, (∀ j, c j < W) →
   (∀ j : Fin m, j.1 < k → c j = 0) → ∃ T, W ^ (k + 1) ≤ T ∧ T ≤ (9 * (m + 1) * W) ^ (k + 1) ∧
   z7 m (ka (4, 0) (wO W c)) (ka (0, ⟨k, by omega⟩) (wO W c)) T W W:=by
 induction k with
 | zero=>exact fun c hc _=>⟨1 + 2 * W,by simp only[zero_add,pow_one];omega,
     by simp only[zero_add,pow_one];rw[Nat.mul_add,Nat.add_mul];omega,
     w9 (wR m) (pc:=(4,0)) (idx:=q5 m) (by simp[wR]) (by omega) rfl
       rfl (z5 le_rfl le_rfl fun j=>(hc j).le)⟩
 | succ k ih =>
   intro c hc hz;have km:k < m:=hk;let i:Fin m:=⟨k,km⟩
   let kf : Fin (m + 1):=⟨k,by omega⟩;let cu:=update c i
   let B:=(9 * (m + 1) * W) ^ (k + 1)
   have hB:9 * (m + 1) * W ≤ B:=Nat.le_self_pow k.succ_ne_zero _
   have nz:qk m i ≠ 0 ∧ qk m i ≠ q5 m:=⟨zQ (Nat.succ_ne_zero _),
     zQ (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero _))⟩
   have cuL {u} (hu:u ≤ W) j:cu u j ≤ W:=by
     by_cases h : j = i<;>simp[cu,h,hu,(hc j).le]
   have cuB {u} (hu:u ≤ W):=z5 le_rfl le_rfl (cuL hu)
   have hzu u (j:Fin m) (hj:j.1 < k) : cu u j = 0:=by
     simpa [cu,zQ (a:=j) (b:=i) (by dsimp[i];omega)] using hz j (by omega)
   have cp u:wO W (cu u) (qk m i) = u ∧ wO W (cu u) (q5 m) = W:=by simp[wO,cu]
   have rst v:1 ≤ v → v ≤ W → ∃ T ≤ 5 * v * W,z7 m
       (ka (if v = W then 2 else 5,kf) (wO W (cu v)))
       (ka (0,⟨k + 1,by omega⟩) (wO W (cu 0))) T W W:=by
     induction v with
     | zero=>intro;omega
     | succ v ihv =>
       intro _ hv;rcases cp (v + 1) with ⟨p1,p2⟩
       have e1:=wa (wR m) (pcLt:=(5,kf)) (pcEq:=(2,kf)) (pcOut:=(3,kf))
         (idx:=qk m i) (jdx:=q5 m) (dif_pos km) (dif_pos km) rfl rfl rfl rfl rfl
         (by omega) p1 (by rw[p1,p2];omega) (cuB hv)
       rw[p1,p2,show (if ((v + 1 : ℕ) : ℤ) = W then ((2,kf) : Fin 6 × _) else (5,kf)) =
         (if v + 1 = W then 2 else 5,kf) by split_ifs<;>first | rfl | omega] at e1
       have e2:=wY (wR m) (pc:=(3,kf)) nz.1 (dif_pos km) (by omega) p1 ⟨q5 m,
         nz.2.symm,
         le_rfl⟩ (by
         rcases v with _ | v
         · change (if min m (k + 1) = 0 then _ else
             (((3,⟨min m (k + 1) - 1,by omega⟩) : Fin 6 × Fin (m + 1)),true)) = _
           simp only[Nat.min_eq_right km,Nat.succ_ne_zero,ite_false];rfl
         · rw[decide_eq_false (show v + 1 + 1 ≠ 1 by omega)];rfl) (cuB hv)
       rw[J8] at e2;simp only[cu,update_idem,Nat.add_sub_cancel] at e2;rcases v with _ | v
       · rw[show (wR m).next (3,kf) _ = (0,⟨k + 1,by omega⟩) by
           simp[wR,kf,Nat.min_eq_right km]] at e2
         exact ⟨_,by omega,k7 e1 e2⟩
       · rcases ihv (by omega) (by omega) with ⟨_,_,r2⟩;rw[if_neg (by omega)] at r2
         exact ⟨_,by linarith,k7 (k7 e1 e2) r2⟩
   have lp u:u ≤ W → ∃ T,u * W ^ (k + 1) ≤ T ∧ T ≤ 2 * u * B ∧ z7 m
     (ka (4,0) (wO W (cu 0)))
     (ka (if u = W then (2,kf) else (4,0)) (wO W (cu u))) T W W:=by
     induction u with
     | zero=>intro _;rw[if_neg (by omega)];exact ⟨0,by rw[zero_mul],Nat.zero_le _,
         Kd _ _ (ql (cuB (by omega)) le_rfl ⟨0,le_rfl⟩)⟩
     | succ u ihu =>
       intro hu;rcases ihu (by omega) with ⟨_,_,_,r0⟩;rw[if_neg (by omega)] at r0
       rcases ih km.le (cu u) (fun j=>by
         by_cases h : j = i<;>[simp[cu,h];simp[cu,h,hc j]];omega) (hzu u)
         with ⟨_,_,_,r1⟩
       have e1:=w6 (wR m) (pc:=(0,kf)) nz.1 (dif_pos km) (cp u).1 hu
         (by simp[kt,wR,kf,km]) (cuB (by omega))
       rw[J8,show (wR m).next (0,kf) false = (1,kf) by simp[wR,kf,km]] at e1
       simp only[cu,update_idem] at e1;rcases cp (u + 1) with ⟨p1,p2⟩
       have eq:decide (wO W (cu (u + 1)) (qk m i) = wO W (cu (u + 1)) (q5 m)) =
         decide (u + 1 = W):=by rw[p1,p2];exact_mod_cast rfl
       have e2:=Wu (wR m) (pc:=(1,kf)) (idx:=qk m i) (jdx:=q5 m) nz.2
         (dif_pos km) (by omega) p1 (by rw[p1,p2];omega) (by
           rw[eq];by_cases h : u + 1 = W <;>
             simp[h,kt,wR,kf,km,wO,cu,show i = ⟨k,km⟩ from rfl,
               show (u : ℤ) + 1 ≠ 0 by omega]) (cuB hu)
       rw[eq,show (wR m).next (1,kf) _ = (if u + 1 = W then 2 else 4,kf) by
         by_cases h : u + 1 = W<;>simp[wR,h]] at e2
       have r2:=k7 (k7 r0 r1) (k7 e1 e2)
       have:2 * u + 3 + (1 + 2 * (u + 1)) + k ≤ B :=
         (by have:=Nat.le_mul_of_pos_right m (show 0 < W by omega)
             rw[Nat.mul_add 9,Nat.add_mul,Nat.mul_assoc];omega : _ ≤ 9 * (m + 1) * W).trans hB
       have lb:(u + 1) * W ^ (k + 1) = u * W ^ (k + 1) + W ^ (k + 1):=u.succ_mul _
       have ub:2 * (u + 1) * B = 2 * u * B + 2 * B:=by
         simp only[Nat.mul_add,Nat.add_mul,Nat.mul_one]
       by_cases h : u + 1 = W
       · rw[if_pos h] at r2 ⊢;exact ⟨_,by omega,by omega,r2⟩
       · rw[if_neg h] at r2 ⊢;exact ⟨_,by omega,by omega,
           k7 r2 (Jf le_rfl le_rfl (cuL hu) k km.le (hzu _))⟩
   rcases lp W le_rfl with ⟨T0,_,u0,r0⟩;rcases rst W (by omega) le_rfl with ⟨T3,u3,r3⟩
   rw[if_pos rfl,show cu 0 = c from update_eq_self_iff.mpr (hz i k.lt_succ_self).symm] at r0 r3
   exact ⟨T0 + T3,by rw[pow_succ'];omega,by
     rw[pow_succ'];change _ ≤ _ * B;nlinarith only [u0,u3,hB],
     k7 r0 r3⟩
private lemma Km (M : ℕ) (hM : 2 ≤ M) :
   IsUnitWeightReversibleRealizableGrowthWithWeight M (powerGrowth (1 / ((M - 1 : ℕ) : ℝ))) ∧
   IsRadiusOneReversibleRealizableGrowth (powerGrowth (1 / ((M - 1 : ℕ) : ℝ))):=by
 rcases eq_or_lt_of_le hM with rfl | hM3
 · let S : kO 1 Unit:=⟨fun _=>.right,.refl _,fun _ _=>rfl⟩
   let u (n : ℕ) : RTState 1 Unit:=⟨(),n + 1,0,fun _=>.rest⟩
   have it t:(kL S)^[t] (u 0) = u t:=by induction t with | zero=>rfl | succ n ih =>
     rw[iterate_succ_apply',ih];dsimp[u,kL,S,TapeMove.toInt,TrackTag.vel];congr 1
   have pg n:powerGrowth 1 n = n + 1:=by
     simpa [powerGrowth,add_comm (1 : ℝ)] using Nat.floor_natCast (n + 1)
   have mx t:max (u t).sh.toNat (kG (u t)) = t + 1:=by
     rw[show (u t).sh.toNat = t + 1 from rfl,
       show kG (u t) = 0 by simp only[kG,univ_unique,Fin.default_eq_zero,Fin.isValue,
         Pi.zero_apply,Int.toNat_zero,sup_singleton,u],Nat.max_zero]
   simpa using Jd S one_pos (u 0) _ (fun _ _ h=>by simp only[pg,add_le_add_iff_right,h])
     (fun t=>by simp only[it,mx];exact ⟨rfl,by dsimp[u];omega,fun _=>le_rfl,by omega⟩)
     ⟨1,1,one_pos,one_pos,
       fun t=>by simp only[pg,one_mul,it,mx,Std.le_refl],fun t=>by simp only[it,mx,one_mul,pg,
         Std.le_refl]⟩
 · let m:=M - 3;let d:=m + 2;let C:=9 * (m + 1)
   let zP W:=wO (m:=m) W fun _=>0
   let st s:=ka ((4,0) : Fin 6 × Fin (m + 1)) (zP (s + 3))
   have stg s:∃ T,(s + 3) ^ (m + 1) ≤ T ∧ T ≤ 2 * C ^ (m + 1) * (s + 3) ^ (m + 1) ∧ z7 m
     (st s) (st (s + 1)) T (s + 3) (s + 4):=by
     set W:=s + 3;rcases q0e (m:=m) (W:=W) (by omega) m le_rfl (fun _=>0)
       (fun _=>by omega) (fun _ _=>rfl) with ⟨T1,_,u1,r1⟩
     have r2:=w6 (wR m) (pc:=(0,⟨m,by omega⟩)) (idx:=q5 m) (pos:=zP W)
       (a:=W) (fun h=>nomatch h) (dif_neg m.lt_irrefl) rfl le_rfl (by simp[kt,wR])
       (z5 le_rfl (show W ≤ W + 1 by omega) fun _=>by omega)
     rw[show update (zP W) (q5 m) ((W + 1 : ℕ) : ℤ) = zP (W + 1) from funext fun j=>by
         by_cases h : j = q5 m;· subst h;rfl
         dsimp only[zP];rw[update_of_ne h]
         simp only[wO,Fin.val_eq_zero_iff,show j.1 ≠ 1 from fun e=>h (Fin.ext e),↓reduceIte,
           CharP.cast_eq_zero,dite_eq_ite,ite_self],
       show (wR m).next (0,⟨m,by omega⟩) false = (4,⟨m,by omega⟩) by simp[wR]] at r2
     have:2 * W + 3 + m ≤ C ^ (m + 1) * W ^ (m + 1):=(by
       dsimp[C,W];rw[Nat.mul_add 9,Nat.add_mul,Nat.mul_add (9 * m)];omega : _ ≤ C * W
       ).trans (Nat.mul_pow C W (m + 1) ▸ Nat.le_self_pow m.succ_ne_zero _)
     rw[Nat.mul_pow] at u1
     exact ⟨T1 + (2 * W + 3) + m,by omega,by
       have:T1 + (2 * W + 3) + m ≤ C ^ (m + 1) * W ^ (m + 1) + C ^ (m + 1) * W ^ (m + 1):=by
         dsimp only[C] at *;omega
       linarith,
       k7 (k7 (J4 r1 le_rfl (by omega)) r2)
         (Jf (by omega) le_rfl (fun _=>by omega) m le_rfl fun _ _=>rfl)⟩
   let T s:=(stg s).choose;have hT s:=(stg s).choose_spec;let cum N:=∑ s ∈ range N,T s
   rcases Ja ((wR m).compile _) (Nat.zero_lt_succ _) st T (· + 3) (· + 4)
     (fun s=>(Nat.one_le_pow _ _ (by omega)).trans (hT s).1) (fun s=>(hT s).2.2) with ⟨_,orb⟩
   let A:=2 * (4 * C) ^ (m + 1)
   have hhi N:cum (N + 1) ≤ A * (N + 1) ^ d:=(sum_le_sum fun s hs=>(hT s).2.1.trans
     (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw[mem_range] at hs;omega : _ ≤ 4 * (N +
       1)) _))).trans
     (by simp only[sum_const,card_range,smul_eq_mul,Nat.mul_pow,A,d,pow_succ'];exact
       le_of_eq (by ring))
   have hlo N:(N + 1) ^ d ≤ 2 ^ d * cum (N + 1):=by
     have h1:(N + 1 - N / 2) * (N / 2 + 3) ^ (m + 1) ≤ cum (N + 1):=by
       simpa using (sum_le_sum (s:=Ico (N / 2) (N + 1)) fun s hs=>(Nat.pow_le_pow_left
         (show N / 2 + 3 ≤ s + 3 by have:=mem_Ico.mp hs;omega) _).trans (hT s).1).trans
         (sum_le_sum_of_subset (f:=T) fun _ h=>mem_range.mpr (mem_Ico.mp h).2)
     rw[pow_succ' (N + 1),pow_succ' 2];exact ((Nat.mul_le_mul (show N + 1 ≤ 2 * (N + 1 - N / 2)
       by omega) (Nat.mul_pow 2 (N / 2 + 3) (m + 1) ▸ Nat.pow_le_pow_left (by omega : N + 1 ≤ _)
       _)).trans_eq (by ring)).trans (Nat.mul_le_mul_left _ h1)
   let r : ℝ:=1 / d;let q:=5 * 2 ^ d
   have rp {x y:ℝ} (hx:0 ≤ x) (h : x ≤ y):=rpow_le_rpow hx h (by positivity : 0 ≤ r)
   have ri (n:ℕ):((n : ℝ) ^ d) ^ r = n:=by
     rw[← rpow_natCast,← rpow_mul n.cast_nonneg,mul_one_div_cancel (by positivity),rpow_one]
   rw[show M - 1 = d by omega,show M = (m + 2) + 1 by omega]
   refine ((wR m).compile _).realizes (Nat.zero_lt_succ _) (st 0) _
     (fun _ _ h=>Nat.floor_mono (add_le_add_right (rp (by positivity) (by exact_mod_cast h)) 1))
     (fun t=>let ⟨_,_,_,a,b,c,e,f,_⟩:=orb t;⟨a,b,c,e,by omega⟩)
     ⟨A + 1,q,by omega,by positivity,fun t=>?_,fun t=>?_⟩
   · rcases orb ((A + 1) * t) with ⟨N,_,ht2,_,_,_,_,hw,_⟩
     have:(t : ℝ) ^ r ≤ (N + 1 : ℕ):=ri (N + 1) ▸ rp t.cast_nonneg (by
       exact_mod_cast (Nat.lt_of_mul_lt_mul_left (ht2.trans_le ((hhi N).trans
         (Nat.mul_le_mul_right _ A.le_succ)))).le)
     exact (Nat.floor_le_of_le (by push_cast at *;linarith : _ ≤ ((N + 3 : ℕ) : ℝ))).trans
       (hw.trans (Nat.le_mul_of_pos_left _ A.succ_pos))
   · have:1 ≤ 2 ^ d:=Nat.one_le_pow d 2 (by omega)
     rcases orb t with ⟨_ | N,ht1,_,_,_,_,_,_,hw⟩
     · have h1:1 ≤ powerGrowth r (q * t) :=
         Nat.floor_pos.mpr (le_add_of_nonneg_right (by positivity))
       exact le_trans (by dsimp[q];omega) (Nat.mul_le_mul_left q h1)
     · have:((N + 1 : ℕ) : ℝ) ≤ ((q * t : ℕ) : ℝ) ^ r:=ri (N + 1) ▸ rp (by positivity)
         (by exact_mod_cast ((hlo N).trans ((Nat.mul_le_mul_left _ ht1).trans
           (by dsimp[q];rw[mul_assoc];omega)) : (N + 1) ^ d ≤ q * t))
       have h1:N + 2 ≤ powerGrowth r (q * t) :=
         Nat.le_floor (show ((N + 2 : ℕ) : ℝ) ≤ 1 + _ by push_cast at *;linarith)
       exact le_trans (by dsimp only;rw[Nat.mul_add];omega) ((Nat.mul_le_mul_right (N + 2)
         (show 5 ≤ q by dsimp[q];omega)).trans (Nat.mul_le_mul_left q h1))
end
private structure k5 (K : ℕ) (α β : Type) where
 PC:Type
 fin:Fintype PC
 deq:DecidableEq PC
 op:PC→kS K
 next:PC→Bool→PC⊕β
 joinZero:PC→Option (Fin K)
 entry:α→PC
 prev:PC→Bool→(PC×Bool)⊕α
 exitPrev:β→PC×Bool
private instance {K : ℕ} {α β : Type} (R : k5 K α β):Fintype R.PC:=R.fin
private instance {K : ℕ} {α β : Type} (R : k5 K α β):DecidableEq R.PC:=R.deq
private instance:DecidableEq TapeMove:=instDecidableEqTapeMove
private instance {n m : ℕ}:DecidableEq (Fin n→Fin m):=Fintype.decidablePiFintype
private structure REmbed {K : ℕ} {α β Q : Type} (R : k5 K α β) (M : kj K Q) where
 emb:R.PC→Q
 out:β→Q
 h_op:∀ p,M.op (emb p)=R.op p
 h_next:∀ p r,M.next (emb p) r=Sum.elim emb out (R.next p r)
 h_jz:∀ p,M.joinZero (emb p)=R.joinZero p
 h_prev:∀ p jb pr,R.prev p jb = .inl pr→M.prev (emb p) jb=(emb pr.1,pr.2)
 h_out_jz:∀ b,M.joinZero (out b)=none
 h_out_prev:∀ b,M.prev (out b) false=(emb (R.exitPrev b).1,(R.exitPrev b).2)
private structure RRuns {K : ℕ} {α β : Type} (R : k5 K α β) (hK : 0 < K) (a : α)
  (p₁ : Fin K → ℤ) (b : β) (p₂ : Fin K → ℤ) (T Wlo Whi : ℕ):Prop where
 run:∀ {Q:Type} [Fintype Q] [DecidableEq Q] (M:kj K Q) (E:REmbed R M),
  kU (M.compile hK) hK (ka (E.emb (R.entry a)) p₁) (ka (E.out b) p₂) T Wlo Whi
section
open Function Finset
open Prod (fst snd swap)
open Sum (elim inl inr)
open Nat (mul_le_mul_left mul_le_mul_right succ_mul mul_succ mod_one mod_lt
 div_lt_of_lt_mul div_div_eq_div_mul div_add_mod mod_two_eq_zero_or_one sub_add_cancel
 add_mul_mod_self_right mod_eq_of_lt one_le_two_pow one_lt_two_pow lt_two_pow_self pow_right_inj
 pow_le_pow_right zero_lt_succ succ_lt_succ lt_succ_of_le mul_add_mod mul_add_div div_eq_zero_iff
 div_pos testBit_eq_decide_div_mod_eq)
private lemma WV {α β : Type*} [DecidableEq α] {f : α → β} {i : α} {v : β} (h : f i = v) :
  update f i v=f:=update_eq_self_iff.mpr h.symm
private lemma qu {n : ℕ} {i j : Fin n} (h : i.1 ≠ j.1):i≠j:=Fin.ne_of_val_ne h
private lemma Zo {n : ℕ} {i j : Fin n}:i=j↔i.1=j.1:=Fin.ext_iff
private abbrev u1q := @Option.isSome_iff_exists
private abbrev Qb (t : ℕ):Unit⊕Unit:=if t=0 then inl () else inr ()
section
variable {K : ℕ}
private def k5.Clean {α β : Type} (R : k5 K α β):Prop :=
 ∀ a,R.joinZero (R.entry a)=none∧R.prev (R.entry a) false=inr a
private def k5.close (R : k5 K Unit Unit):kj K R.PC :=
 { op:=R.op,next:=fun p r=>elim id (fun _=>R.entry ()) (R.next p r)
   joinZero:=R.joinZero,prev:=fun p j=>elim id (fun _=>R.exitPrev ()) (R.prev p j)}
private lemma k5.close_run (R : k5 K Unit Unit) {hK : 0 < K} (hc : R.Clean)
  {p₁ p₂ : Fin K → ℤ} {T l h : ℕ} (hr : RRuns R hK () p₁ () p₂ T l h) :
  kU (R.close.compile hK) hK (ka (R.entry ()) p₁) (ka (R.entry ()) p₂) T l h :=
 hr.run R.close
  { emb:=id,out:=fun _=>R.entry (),h_op:=fun _=>rfl,h_next:=fun _ _=>rfl,
    h_jz:=fun _=>rfl,h_prev:=fun _ _ _ e=>by simp[close,e],
    h_out_jz:=fun _=>(hc ()).1,h_out_prev:=fun _=>by simp[close,(hc ()).2]}
private lemma K3 {α β Q : Type} {R : k5 K α β} {M : kj K Q} (E : REmbed R M)
  (p : R.PC) (r : Bool) (b : β) (pos : Fin K → ℤ) (hn : R.next p r = inr b)
  (he : R.exitPrev b = (p, r)):kt M pos (M.next (E.emb p) r)=(E.emb p,r):=by
 simp[kt,E.h_next,hn,E.h_out_jz,E.h_out_prev,he]
private def k6 {α β γ : Type} (A : k5 K α β) (B : k5 K β γ):k5 K α γ :=
 { PC:=A.PC⊕B.PC,fin:=inferInstance,deq:=inferInstance
   op:=elim A.op B.op,joinZero:=elim A.joinZero B.joinZero,entry:=inl∘A.entry
   next:=elim (fun p r=>elim (inl∘inl) (inl∘inr∘B.entry) (A.next p r))
    (fun p r=>Sum.map inr id (B.next p r))
   prev:=elim (fun p j=>Sum.map (Prod.map inl id) id (A.prev p j))
    (fun p j=>elim (inl∘Prod.map inr id) (inl∘Prod.map inl id∘A.exitPrev) (B.prev p j))
   exitPrev:=Prod.map inr id∘B.exitPrev}
private lemma ky {α β γ : Type} {A : k5 K α β} {B : k5 K β γ} (h : A.Clean) :
  (k6 A B).Clean:=fun a=>⟨(h a).1,by dsimp[k6];rw[(h a).2];rfl⟩
private lemma Ky {α β γ : Type} {A : k5 K α β} {B : k5 K β γ} {hK : 0 < K}
  {a : α} {b : β} {c : γ} {p₁ p₂ p₃ : Fin K → ℤ} {T₁ T₂ l h : ℕ} (hc : B.Clean)
  (r₁ : RRuns A hK a p₁ b p₂ T₁ l h) (r₂ : RRuns B hK b p₂ c p₃ T₂ l h) :
  RRuns (k6 A B) hK a p₁ c p₃ (T₁+T₂) l h :=
 ⟨fun M E=>k7 (r₁.run M
  { emb:=E.emb∘inl,out:=E.emb∘inr∘B.entry,h_op:=fun _=>E.h_op _,
    h_next:=fun p r=>by
     have e:=E.h_next (inl p) r;dsimp[k6]at e ⊢;rw[e];cases A.next p r<;>rfl,
    h_jz:=fun _=>E.h_jz _,h_out_jz:=fun x=>(E.h_jz _).trans (hc x).1,
    h_prev:=fun _ _ q e=>E.h_prev _ _ (inl q.1,q.2) (by dsimp[k6];rw[e];rfl),
    h_out_prev:=fun x=>E.h_prev (inr (B.entry x)) false
     (inl (A.exitPrev x).1,(A.exitPrev x).2) (by dsimp[k6];rw[(hc x).2];rfl)}) (r₂.run M
  { emb:=E.emb∘inr,out:=E.out,h_op:=fun _=>E.h_op _,h_jz:=fun _=>E.h_jz _,
    h_next:=fun p r=>by
     have e:=E.h_next (inr p) r;dsimp[k6]at e ⊢;rw[e];cases B.next p r<;>rfl,
    h_out_jz:=E.h_out_jz,h_out_prev:=E.h_out_prev,
    h_prev:=fun _ _ q e=>E.h_prev _ _ (inr q.1,q.2) (by dsimp[k6];rw[e];rfl)})⟩
private def Kh {γ α β : Type} [Fintype γ] [DecidableEq γ] (F : γ → k5 K α β) :
  k5 K (γ×α) (γ×β) :=
 { PC:=Σ g,(F g).PC,fin:=inferInstance,deq:=inferInstance
   op:=fun s=>(F s.1).op s.2,joinZero:=fun s=>(F s.1).joinZero s.2
   next:=fun s r=>Sum.map (Sigma.mk s.1) (Prod.mk s.1) ((F s.1).next s.2 r)
   entry:=fun p=>⟨p.1,(F p.1).entry p.2⟩
   prev:=fun s j=>Sum.map (Prod.map (Sigma.mk s.1) id) (Prod.mk s.1) ((F s.1).prev s.2 j)
   exitPrev:=fun p=>(⟨p.1,((F p.1).exitPrev p.2).1⟩,((F p.1).exitPrev p.2).2)}
private lemma qI {γ α β : Type} [Fintype γ] [DecidableEq γ] {F : γ → k5 K α β}
  (h : ∀ g, (F g).Clean):(Kh F).Clean :=
 fun p=>⟨(h p.1 p.2).1,by dsimp[Kh];rw[(h p.1 p.2).2];rfl⟩
private def Ku {α σ β : Type} (B : k5 K (α ⊕ σ) (σ ⊕ β)):k5 K α β :=
 { PC:=B.PC,fin:=B.fin,deq:=B.deq,op:=B.op,joinZero:=B.joinZero,
   entry:=B.entry∘inl
   next:=fun p r=>match B.next p r with
    | inl q=>inl q|inr (inl s)=>inl (B.entry (inr s))|inr (inr b)=>inr b
   prev:=fun p j=>match B.prev p j with
    | inl q=>inl q|inr (inl a)=>inr a|inr (inr s)=>inl (B.exitPrev (inl s))
   exitPrev:=B.exitPrev∘inr}
private lemma w5 {α σ β : Type} {B : k5 K (α ⊕ σ) (σ ⊕ β)} (h : B.Clean) :
  (Ku B).Clean:=fun a=>⟨(h (inl a)).1,by dsimp[Ku];rw[(h (inl a)).2]⟩
private def kM (K : ℕ) {α β : Type} [Fintype α] [DecidableEq α] (f : α → β) (g : β → α) :
  k5 K α β :=
 { PC:=α,fin:=inferInstance,deq:=inferInstance,op:=fun _=>.nop,entry:=id
   next:=fun a _=>inr (f a),joinZero:=fun _=>none,prev:=fun a _=>inr a
   exitPrev:=fun b=>(g b,false)}
private lemma kN (K : ℕ) {α β : Type} [Fintype α] [DecidableEq α] (f : α → β) (g : β → α) :
  (kM K f g).Clean:=fun _=>⟨rfl,rfl⟩
private def wr {γ β : Type} [Fintype γ] [DecidableEq γ] (F : γ → k5 K Unit β) :
  k5 K γ (γ×β):=k6 (kM K (·,()) fst) (Kh F)
private lemma WD {γ β : Type} [Fintype γ] [DecidableEq γ] {F : γ → k5 K Unit β} :
  (wr F).Clean:=ky (kN _ _ _)
private def ku (op : kS K):k5 K Unit Unit :=
 { PC:=Unit,fin:=inferInstance,deq:=inferInstance,op:=fun _=>op,entry:=id
   next:=fun _ _=>inr (),joinZero:=fun _=>none,prev:=fun _ _=>inr ()
   exitPrev:=fun _=>((),false)}
private lemma kD (op : kS K):(ku op).Clean:=fun _=>⟨rfl,rfl⟩
private def kY (op : kS K):k5 K Unit Bool :=
 { PC:=Unit,fin:=inferInstance,deq:=inferInstance,op:=fun _=>op,entry:=id
   next:=fun _ r=>inr r,joinZero:=fun _=>none,prev:=fun _ _=>inr ()
   exitPrev:=fun r=>((),r)}
private lemma kQ (op : kS K):(kY op).Clean:=fun _=>⟨rfl,rfl⟩
private def K1 (i : Fin K):k5 K Bool Unit :=
 { PC:=Option Bool,fin:=inferInstance,deq:=inferInstance,op:=fun _=>.nop,
   entry:=some,next:=fun p _=>match p with | some _=>inl none | none=>inr ()
   joinZero:=fun p=>match p with | some _=>none | none=>some i
   prev:=fun p j=>match p with | some b=>inr b | none=>inl (some j,false)
   exitPrev:=fun _=>(none,false)}
private lemma wJ (i : Fin K):(K1 i).Clean:=fun _=>⟨rfl,rfl⟩
private def KN (i : Fin K):k5 K Unit Unit:=k6 (kY (.dec i)) (K1 i)
private lemma Kl (i : Fin K):(KN i).Clean:=ky (kQ _)
private def KC (i j : Fin K):k5 K Bool Unit :=
 { PC:=Option Bool,fin:=inferInstance,deq:=inferInstance,entry:=some
   op:=fun | some false=>.assertLt i j|some true=>.assertEq i j|none=>.nop
   next:=fun p _=>match p with | some _=>inl none | none=>inr (),joinZero:=fun _=>none
   prev:=fun p b=>match p with | some x=>inr x | none=>inl (some b,false)
   exitPrev:=fun _=>(none,false)}
private lemma w7 (i j : Fin K):(KC i j).Clean:=fun _=>⟨rfl,rfl⟩
private def Wc:ℕ→k5 K Unit Unit→k5 K Unit Unit
 | 0,_=>ku .nop|n+1,R=>k6 R (Wc n R)
private lemma WL:∀ n {R:k5 K Unit Unit},R.Clean→(Wc n R).Clean
 | 0,_,_=>kD _|_+1,_,h=>ky h
private def Kv (u : Fin K → ℕ):Fin K→ℤ:=fun i=>u i
private lemma wv (u : Fin K → ℕ) (i : Fin K) (v : ℕ) :
  update (Kv u) i (v:ℤ)=Kv (update u i v):=by
 funext j;by_cases e:j=i<;>simp[Kv,e]
private def qA (hk : 2 ≤ K) (W : ℕ) (u : Fin K → ℕ):Prop :=
 1≤W∧u ⟨0,by omega⟩=0∧u ⟨1,hk⟩=W∧∀ i,u i ≤ W
private def KV {α β : Type} (hk : 2 ≤ K) (R : k5 K α β) (W : ℕ) (a : α) (u₁ : Fin K → ℕ)
  (b : β) (u₂ : Fin K → ℕ) (lo tm : ℕ):Prop :=
 R.Clean∧∀ _:qA hk W u₁,qA hk W u₂ ∧
  ∃ T,lo ≤ T∧T ≤ tm∧RRuns R (by omega) a (Kv u₁) b (Kv u₂) T W W
private def ki {α β : Type} (hk : 2 ≤ K) (R : k5 K α β) (W : ℕ) (a : α) (u₁ : Fin K → ℕ)
  (b : β) (u₂ : Fin K → ℕ) (lo hi : ℕ):Prop:=KV hk R W a u₁ b u₂ lo (hi*W)
private lemma QV {i : Fin K} (h : 2 ≤ i.1):i≠⟨0,by omega⟩:=qu (by dsimp;omega)
private lemma zB {hk : 2 ≤ K} {i : Fin K} (h : 2 ≤ i.1):i≠⟨1,hk⟩:=qu (by dsimp;omega)
private abbrev zK (K : ℕ):k5 K (Unit⊕Unit) Bool :=
 kM K (elim (fun _=>true) fun _=>false) fun b=>if b then inl ()else inr ()
private abbrev zL (K : ℕ):k5 K (Bool×Unit) (Unit⊕Unit) :=
 kM K (fun p=>if p.1 then inr ()else inl ()) (elim (fun _=>(false,())) fun _=>(true,()))
private abbrev Wo (K : ℕ) {α : Type} [Fintype α] [DecidableEq α]:k5 K (α×Unit) α :=
 kM K fst (·,())
section
variable {α β γ σ : Type} {hk : 2 ≤ K} {W l n l' n' : ℕ} {a : α} {b : β} {c : γ}
 {u v u' : Fin K → ℕ}
private lemma qA.u1r (h : qA hk W u):kk (by omega) (Kv u) W W :=
 ⟨by simp[Kv,h.2.1],fun _=>Nat.cast_nonneg _,⟨⟨1,hk⟩,by simp[Kv,h.2.2.1]⟩,
  fun i=>Nat.cast_le.mpr (h.2.2.2 i)⟩
private lemma qA.u1t (h : qA hk W u) {i : Fin K} (hi : 2 ≤ i.1) {x : ℕ} (hx : x ≤ W) :
  qA hk W (update u i x) :=
 ⟨h.1,(update_of_ne (QV hi).symm ..).trans h.2.1,
  (update_of_ne (zB hi).symm ..).trans h.2.2.1,
  fun j=>by by_cases e:j=i<;>[simp[e,hx];simp[e,h.2.2.2 j]]⟩
private lemma KV.w {R : k5 K α β} (r : KV hk R W a u b v l n) (hl : l' ≤ l) (hh : n ≤ n') :
  KV hk R W a u b v l' n' :=
 ⟨r.1,fun o=>let ⟨q,T,x,y,z⟩:=r.2 o;⟨q,T,hl.trans x,y.trans hh,z⟩⟩
private lemma KV.s {R : k5 K α β} (r : KV hk R W a u b v 0 n) (h : 1 ≤ W → n ≤ n' * W) :
  ki hk R W a u b v 0 n' :=
 ⟨r.1,fun o=>let ⟨q,T,x,y,z⟩:=r.2 o;⟨q,T,x,y.trans (h o.1),z⟩⟩
private lemma KV.q {A : k5 K α β} {B : k5 K β γ} (r₁ : KV hk A W a u b v l n)
  (r₂ : KV hk B W b v c u' l' n'):KV hk (k6 A B) W a u c u' (l+l') (n+n') :=
 ⟨ky r₁.1,fun o=>let ⟨h₂,_,a1,b1,x1⟩:=r₁.2 o;let ⟨h₃,_,a2,b2,x2⟩:=r₂.2 h₂
  ⟨h₃,_,Nat.add_le_add a1 a2,Nat.add_le_add b1 b2,Ky r₂.1 x1 x2⟩⟩
private lemma qr [Fintype α] [DecidableEq α] (f : α → β) (g : β → α) (h : g (f a) = a) :
  KV hk (kM K f g) W a u (f a) u 0 1 :=
 ⟨kN K f g,fun o=>⟨o,1,zero_le,le_rfl,⟨fun M E=>by
  have r:=KD M (E.h_op a) (K3 E a false (f a) _ rfl (Prod.ext h rfl)) o.u1r
  rwa[E.h_next a false]at r⟩⟩⟩
private lemma wp [Fintype α] [DecidableEq α] (f : α → β) (g : β → α) (h : g (f a) = a) :
  ki hk (kM K f g) W a u (f a) u 0 1:=(qr f g h).s (by omega)
private lemma Wi [Fintype α] [DecidableEq α]:ki hk (Wo K) W (a,()) u a u 0 1 :=
 wp _ _ rfl
private lemma u0y [Fintype α] [DecidableEq α]:ki hk (kM K (·,()) fst) W a u (a,()) u 0 1 :=
 wp _ _ rfl
private lemma Zy [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {p : α × β} :
  ki hk (kM K swap swap) W p u p.swap u 0 1:=wp _ _ rfl
private lemma u0R [Fintype α] [DecidableEq α]:ki hk (kM K id id) W a u a u 0 1 :=
 wp _ _ rfl
private lemma jF [Fintype γ] [DecidableEq γ] {F : γ → k5 K α β} (hc : ∀ g, (F g).Clean)
  (g : γ) (r : KV hk (F g) W a u b v l n):KV hk (Kh F) W (g,a) u (g,b) v l n :=
 ⟨qI hc,fun o=>let ⟨q,T,x,y,z⟩:=r.2 o;⟨q,T,x,y,⟨fun M E=>z.run M
  { emb:=fun p=>E.emb ⟨g,p⟩,out:=fun x=>E.out (g,x),
    h_op:=fun p=>E.h_op ⟨g,p⟩,h_jz:=fun p=>E.h_jz ⟨g,p⟩,
    h_next:=fun p s=>by rw[E.h_next ⟨g,p⟩ s];dsimp[Kh];cases (F g).next p s<;>rfl,
    h_prev:=fun _ _ d e=>E.h_prev _ _ (⟨g,d.1⟩,d.2) (by dsimp[Kh];rw[e];rfl),
    h_out_jz:=fun x=>E.h_out_jz (g,x),h_out_prev:=fun x=>E.h_out_prev (g,x)}⟩⟩⟩
private lemma Qz [Fintype γ] [DecidableEq γ] {F : γ → k5 K Unit β} (hc : ∀ g, (F g).Clean)
  (g : γ) (r : KV hk (F g) W () u b v 0 n):KV hk (wr F) W g u (g,b) v 0 (1+n) :=
 (qr (·,()) fst rfl).q (jF hc g r)
private lemma Zz {B : k5 K (α ⊕ σ) (σ ⊕ β)} (hc : B.Clean) (N : ℕ) (tg : ℕ → α ⊕ σ)
  (us : ℕ → Fin K → ℕ) (tb : ℕ → ℕ) (h0 : tg 0 = inl a)
  (hs : ∀ t < N, ∃ s, tg (t + 1) = inr s ∧ KV hk B W (tg t) (us t) (inl s) (us (t + 1)) l (tb t))
  (hf : KV hk B W (tg N) (us N) (inr b) u l' n') :
  KV hk (Ku B) W a (us 0) b u (N*l+l') ((∑ t ∈ range N,tb t)+n') :=
 ⟨w5 hc,fun hu0=>by
  have ok k (h:k ≤ N):qA hk W (us k):=by
   induction k with
   | zero=>exact hu0
   | succ k ih=>obtain ⟨_,_,r⟩:=hs k (by omega);exact(r.2 (ih (by omega))).1
  choose s es rs using hs;choose tm mt using fun t h=>((rs t h).2 (ok t h.le)).2
  rcases hf.2 (ok N le_rfl)with⟨oF,F,_,_,rf⟩;let q t:=if h:t < N then tm t h else 0
  have hl:=sum_le_sum (s:=range N) (f:=fun _=>l) (g:=q) fun t h=>by
   have g:=mem_range.mp h;simpa[q,g]using(mt t g).1
  have hh:=sum_le_sum (s:=range N) (f:=q) (g:=tb) fun t h=>by
   have g:=mem_range.mp h;simpa[q,g]using(mt t g).2.1
  simp only[sum_const,card_range,smul_eq_mul]at hl
  refine⟨oF,(∑ t ∈ range N,q t)+F,by omega,by omega,⟨fun M E=>?_⟩⟩
  let D:REmbed B M :=
   { emb:=E.emb,out:=elim (fun x=>E.emb (B.entry (inr x))) E.out,h_op:=E.h_op,
     h_next:=fun p r=>by
      rw[E.h_next p r];dsimp only[Ku];rcases B.next p r with _|_|_<;>rfl,
     h_jz:=E.h_jz,h_prev:=fun _ _ _ e=>E.h_prev _ _ _ (by simp[Ku,e]),
     h_out_jz:=fun | inl _=>(E.h_jz _).trans (hc _).1|inr y=>E.h_out_jz y,
     h_out_prev:=fun
      | inl x=>E.h_prev _ false _ (by dsimp[Ku];rw[(hc (inr x)).2])
      | inr y=>E.h_out_prev y}
  have hp k (h:k ≤ N):kU (M.compile (by omega)) (by omega)
    (ka (E.emb (B.entry (inl a))) (Kv (us 0)))
    (ka (E.emb (B.entry (tg k))) (Kv (us k))) (∑ t ∈ range k,q t) W W:=by
   induction k with
   | zero =>
    rw[sum_range_zero,←h0];rcases Nat.eq_zero_or_pos N with rfl|p
    · exact Kd _ _ ((rf.run M D).2 0 zero_le)
    · exact Kd _ _ (((mt 0 p).2.2.run M D).2 0 zero_le)
   | succ k ih =>
    have g:k < N:=by omega
    rw[sum_range_succ,es k g];simp only[q,dif_pos g]
    exact k7 (ih g.le) ((mt k g).2.2.run M D)
  exact k7 (hp N le_rfl) (rf.run M D)⟩
private lemma Zw (i : Fin K) (b : Bool) (u : Fin K → ℕ) (hb : b = decide (u i = 0)) :
  KV hk (K1 i) W b u () u 0 2 :=
 ⟨wJ i,fun o=>⟨o,2,zero_le,le_rfl,⟨fun M E=>by
  have s1:=KD M (E.h_op (some b)) (by
   rw[kt,E.h_next (some b) false];dsimp[K1]
   rw[E.h_jz none];dsimp[K1];rw[E.h_prev none _ _ rfl,hb];simp[Kv]) o.u1r
  have s2:=KD M (E.h_op none) (K3 E none false () _ rfl rfl) o.u1r
  rw[E.h_next (some b) false]at s1;rw[E.h_next none false]at s2;exact k7 s1 s2⟩⟩⟩
private lemma zH (i : Fin K) (hi : 2 ≤ i.1) (u : Fin K → ℕ) (h : u i + 1 ≤ W) :
  KV hk (ku (.inc i)) W () u () (update u i (u i+1)) 0 (2*u i+3) :=
 ⟨kD _,fun o=>⟨o.u1t hi h,_,zero_le,le_rfl,⟨fun M E=>by
  have r:=w6 M (QV hi) (E.h_op ()) rfl h (K3 E () false () _ rfl rfl) o.u1r
  rwa[E.h_next () false,wv]at r⟩⟩⟩
private lemma zE (i : Fin K) (hi : 2 ≤ i.1) (u : Fin K → ℕ) (h1 : 1 ≤ u i) :
  KV hk (KN i) W () u () (update u i (u i-1)) 0 (2*u i+3) :=
 (KV.q (b:=decide (u i=1)) (v:=update u i (u i-1)) (n:=1+2*u i)
  ⟨kQ _,fun o=>have:=o.2.2.2 i;⟨o.u1t hi (by omega),_,zero_le,le_rfl,
   ⟨fun M E=>by
    have r:=wY M (QV hi) (E.h_op ()) h1 rfl
     ⟨⟨1,hk⟩,(zB hi).symm,by simp[Kv,o.2.2.1]⟩ (K3 E () _ _ _ rfl rfl) o.u1r
    rwa[E.h_next () _,wv]at r⟩⟩⟩
  (Zw i _ _ (by by_cases e:u i=1<;>[simp[e];(simp[e];omega)]))).w le_rfl (by omega)
private lemma jP (i : Fin K) (hi : 2 ≤ i.1) (u : Fin K → ℕ) (h1 : 1 ≤ u i) (h : 2 * u i ≤ W) :
  KV hk (ku (.double i)) W () u () (update u i (2*u i)) 0 (6*u i+1) :=
 ⟨kD _,fun o=>⟨o.u1t hi h,1+6*u i,zero_le,by omega,⟨fun M E=>by
  have r:=w8 M (QV hi) (E.h_op ()) h1 rfl h (K3 E () false () _ rfl rfl) o.u1r
  rwa[E.h_next () false,wv]at r⟩⟩⟩
private lemma jN (i : Fin K) (hi : 2 ≤ i.1) (u : Fin K → ℕ) (h1 : 1 ≤ u i) :
  KV hk (kY (.div2 i)) W () u (decide (u i%2=1)) (update u i (u i/2)) 0 (3*u i+2) :=
 ⟨kQ _,fun o=>have:=o.2.2.2 i;⟨o.u1t hi (by omega),3*u i+1+u i%2,zero_le,by omega,
  ⟨fun M E=>by
   have r:=q3 M (QV hi) (E.h_op ()) h1 rfl
    ⟨⟨1,hk⟩,(zB hi).symm,by simp[Kv,o.2.2.1]⟩ (K3 E () _ _ _ rfl rfl) o.u1r
   rwa[E.h_next () _,wv]at r⟩⟩⟩
private lemma jI (i : Fin K) (u : Fin K → ℕ) :
  KV hk (kY (.isZero i)) W () u (decide (u i=0)) u 0 1 :=
 ⟨kQ _,fun o=>⟨o,1,zero_le,le_rfl,⟨fun M E=>by
  have r:=Wv M (E.h_op ()) (K3 E () _ _ _ rfl rfl) o.u1r
  simpa[E.h_next () _,kY,Kv]using r⟩⟩⟩
private lemma jL (i j : Fin K) (hij : i ≠ j) (u : Fin K → ℕ) (h1 : 1 ≤ u i) (hle : u i ≤ u j) :
  KV hk (kY (.cmp i j)) W () u (decide (u i=u j)) u 0 (2*u i+1) :=
 ⟨kQ _,fun o=>⟨o,1+2*u i,zero_le,by omega,⟨fun M E=>by
  have r:=Wu M hij (E.h_op ()) h1 rfl (Nat.cast_le.mpr hle)
   (K3 E () _ _ _ rfl rfl) o.u1r
  simpa[E.h_next () _,kY,Kv]using r⟩⟩⟩
private lemma jR (i j : Fin K) (b : Bool) (u : Fin K → ℕ) (hb : b = decide (u i = u j))
  (h1 : 1 ≤ u i) (hle : u i ≤ u j):KV hk (KC i j) W b u () u 0 (2*u i+2) :=
 ⟨w7 i j,fun o=>⟨o,1+2*u i+1,zero_le,by omega,⟨fun M E=>by
  have s2:=KD M (E.h_op none) (K3 E none false () _ rfl rfl) o.u1r
  rw[E.h_next none false]at s2;dsimp only[KC]
  rw[show E.emb (some b)=if Kv u i=Kv u j then E.emb (some true)
   else E.emb (some false)by subst hb;by_cases e:u i=u j<;>simp[Kv,e]]
  exact k7 (wa M (E.h_op (some false)) (E.h_op (some true))
   (E.h_next (some false) false) (E.h_next (some true) false) (E.h_jz none)
   (E.h_prev none false _ rfl) (E.h_prev none true _ rfl) h1 rfl (by simp[Kv,hle])
   o.u1r) s2⟩⟩⟩
private lemma zI (t : ℕ):KV hk (zK K) W (Qb t) u (decide (t=0)) u 0 1 :=
 (show elim (fun _=>true) (fun _=>false) (Qb t)=decide (t=0)by
  by_cases e:t=0<;>simp[Qb,e])▸qr _ _ (by by_cases e:t=0<;>simp[Qb,e])
private lemma zy (f : Bool):KV hk (zL K) W (f,()) u (if f then inr () else inl ()) u 0 1 :=
 qr _ _ (by cases f<;>rfl)
end
private lemma ki.mono {α β : Type} {hk : 2 ≤ K} {R : k5 K α β} {W lo hi lo' hi' : ℕ} {a : α}
  {b : β} {u₁ u₂ : Fin K → ℕ} (r : ki hk R W a u₁ b u₂ lo hi) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
  ki hk R W a u₁ b u₂ lo' hi':=r.w hl (mul_le_mul_right W hh)
private lemma ki.z {α β : Type} {hk : 2 ≤ K} {R : k5 K α β} {W hi hi' : ℕ} {a : α} {b : β}
  {u₁ u₂ : Fin K → ℕ} (r : ki hk R W a u₁ b u₂ 0 hi) (hh : hi ≤ hi') :
  ki hk R W a u₁ b u₂ 0 hi':=r.mono le_rfl hh
private lemma ki.eq {α β : Type} {hk : 2 ≤ K} {R : k5 K α β} {W lo hi : ℕ} {a a' : α}
  {b b' : β} {u₁ u₁' u₂ u₂' : Fin K → ℕ} (r : ki hk R W a u₁ b u₂ lo hi)
  (ea : a = a') (e1 : u₁ = u₁') (eb : b = b') (e2 : u₂ = u₂') :
  ki hk R W a' u₁' b' u₂' lo hi:=ea▸e1▸eb▸e2▸r
private lemma ki.seq {α β γ : Type} {hk : 2 ≤ K} {A : k5 K α β} {B : k5 K β γ}
  {W l₁ h₁ l₂ h₂ : ℕ} {a : α} {b : β} {c : γ} {u₁ u₂ u₃ : Fin K → ℕ}
  (r₁ : ki hk A W a u₁ b u₂ l₁ h₁) (r₂ : ki hk B W b u₂ c u₃ l₂ h₂) :
  ki hk (k6 A B) W a u₁ c u₃ (l₁+l₂) (h₁+h₂):=(r₁.q r₂).w le_rfl (by rw[add_mul])
private lemma kZ (hk : 2 ≤ K) {α β : Type} [Fintype α] [DecidableEq α] (f : α → β) (g : β → α)
  {W : ℕ} (a : α) (u : Fin K → ℕ) (hfg : g (f a) = a):ki hk (kM K f g) W a u (f a) u 0 1 :=
 wp f g hfg
private lemma KO (hk : 2 ≤ K) {W : ℕ} (u : Fin K → ℕ):ki hk (ku .nop) W () u () u 0 1 :=
 wp id id rfl
private lemma Wf {γ α β : Type} [Fintype γ] [DecidableEq γ] {hk : 2 ≤ K} {F : γ → k5 K α β}
  (hc : ∀ g, (F g).Clean) {W lo hi : ℕ} (g : γ) {a : α} {b : β} {u₁ u₂ : Fin K → ℕ}
  (r : ki hk (F g) W a u₁ b u₂ lo hi):ki hk (Kh F) W (g,a) u₁ (g,b) u₂ lo hi :=
 jF hc g r
private lemma Wd {α β : Type} {hk : 2 ≤ K} {T F : k5 K α β} (hF : F.Clean) {W lo hi : ℕ}
  {a : α} {b : β} {u₁ u₂ : Fin K → ℕ} (r : ki hk T W a u₁ b u₂ lo hi) :
  ki hk (Kh fun z:Bool=>if z then T else F) W (true,a) u₁ (true,b) u₂ lo hi :=
 Wf (fun | false=>hF | true=>r.1) true r
private lemma wW {α β : Type} {hk : 2 ≤ K} {T F : k5 K α β} (hT : T.Clean) {W lo hi : ℕ}
  {a : α} {b : β} {u₁ u₂ : Fin K → ℕ} (r : ki hk F W a u₁ b u₂ lo hi) :
  ki hk (Kh fun z:Bool=>if z then T else F) W (false,a) u₁ (false,b) u₂ lo hi :=
 Wf (fun | false=>r.1 | true=>hT) false r
private lemma KI {γ β : Type} [Fintype γ] [DecidableEq γ] {hk : 2 ≤ K} {F : γ → k5 K Unit β}
  (hc : ∀ g, (F g).Clean) {W lo hi : ℕ} (g : γ) {b : β} {u₁ u₂ : Fin K → ℕ}
  (r : ki hk (F g) W () u₁ b u₂ lo hi):ki hk (wr F) W g u₁ (g,b) u₂ lo (1+hi) :=
 ((wp (·,()) fst rfl).seq (Wf hc g r)).mono (by omega) le_rfl
private lemma wI {β : Type} {hk : 2 ≤ K} {T F : k5 K Unit β} (hF : F.Clean) {W lo hi : ℕ}
  {b : β} {u₁ u₂ : Fin K → ℕ} (r : ki hk T W () u₁ b u₂ lo hi) :
  ki hk (wr fun z:Bool=>if z then T else F) W true u₁ (true,b) u₂ lo (1+hi) :=
 KI (fun | false=>hF | true=>r.1) true r
private lemma wq {β : Type} {hk : 2 ≤ K} {T F : k5 K Unit β} (hT : T.Clean) {W lo hi : ℕ}
  {b : β} {u₁ u₂ : Fin K → ℕ} (r : ki hk F W () u₁ b u₂ lo hi) :
  ki hk (wr fun z:Bool=>if z then T else F) W false u₁ (false,b) u₂ lo (1+hi) :=
 KI (fun | false=>r.1 | true=>hT) false r
private lemma Ko {γ α β : Type} [Fintype γ] [DecidableEq γ] {hk : 2 ≤ K} {R : k5 K α β}
  {W lo hi : ℕ} (g : γ) {a : α} {b : β} {u₁ u₂ : Fin K → ℕ} (r : ki hk R W a u₁ b u₂ lo hi) :
  ki hk (Kh fun _:γ=>R) W (g,a) u₁ (g,b) u₂ lo hi:=Wf (fun _=>r.1) g r
private lemma wu {α σ β : Type} {hk : 2 ≤ K} {B : k5 K (α ⊕ σ) (σ ⊕ β)} (hc : B.Clean)
  {W lo hi loF hiF : ℕ} (N : ℕ) (tg : ℕ → α ⊕ σ) (us : ℕ → Fin K → ℕ) {a : α} {b : β}
  {uF : Fin K → ℕ} (h0 : tg 0 = inl a)
  (hs : ∀ t < N, ∃ s, tg (t + 1) = inr s ∧ ki hk B W (tg t) (us t) (inl s) (us (t + 1)) lo hi)
  (hf : ki hk B W (tg N) (us N) (inr b) uF loF hiF) :
  ki hk (Ku B) W a (us 0) b uF (N*lo+loF) (N*hi+hiF) :=
 (Zz hc N tg us (fun _=>hi*W) h0 hs hf).w le_rfl (by simp[add_mul,mul_assoc])
private lemma K7 (hk : 2 ≤ K) (i : Fin K) {W : ℕ} (b : Bool) (u : Fin K → ℕ)
  (hb : b = decide (u i = 0)):ki hk (K1 i) W b u () u 0 2 :=
 (Zw i b u hb).s (by omega)
private lemma K5 (hk : 2 ≤ K) (i : Fin K) (hi : 2 ≤ i.1) {W : ℕ} (u : Fin K → ℕ)
  (hbd : u i + 1 ≤ W):ki hk (ku (.inc i)) W () u () (update u i (u i+1)) 0 5 :=
 (zH i hi u hbd).s (by omega)
private lemma Kj (hk : 2 ≤ K) (i : Fin K) (hi : 2 ≤ i.1) {W : ℕ} (u : Fin K → ℕ)
  (h1 : 1 ≤ u i):ki hk (KN i) W () u () (update u i (u i-1)) 0 5 :=
 ⟨Kl i,fun o=>have:=o.2.2.2 i;((zE i hi u h1).w le_rfl (by omega)).2 o⟩
private lemma Ql (hk : 2 ≤ K) (i : Fin K) (hi : 2 ≤ i.1) {W : ℕ} (u : Fin K → ℕ) (h1 : 1 ≤ u i)
  (hbd : 2 * u i ≤ W):ki hk (ku (.double i)) W () u () (update u i (2*u i)) 0 7 :=
 (jP i hi u h1 hbd).s (by omega)
private lemma wS (hk : 2 ≤ K) (i : Fin K) (hi : 2 ≤ i.1) {W : ℕ} (u : Fin K → ℕ)
  (h1 : 1 ≤ u i) : ki hk (kY (.div2 i)) W () u (decide (u i%2=1)) (update u i (u i/2)) 0 5 :=
 ⟨kQ _,fun o=>have:=o.2.2.2 i;((jN i hi u h1).w le_rfl (by omega)).2 o⟩
private lemma Ks (hk : 2 ≤ K) (i : Fin K) {W : ℕ} (u : Fin K → ℕ) :
  ki hk (kY (.isZero i)) W () u (decide (u i=0)) u 0 1:=(jI i u).s (by omega)
private lemma Qm (hk : 2 ≤ K) (i j : Fin K) (hij : i ≠ j) {W : ℕ} (u : Fin K → ℕ)
  (h1 : 1 ≤ u i) (hle : u i ≤ u j) : ki hk (kY (.cmp i j)) W () u (decide (u i=u j)) u 0 3 :=
 ⟨kQ _,fun o=>have:=o.2.2.2 i;((jL i j hij u h1 hle).w le_rfl (by omega)).2 o⟩
private lemma Qk (hk : 2 ≤ K) (i j : Fin K) {W : ℕ} (b : Bool) (u : Fin K → ℕ)
  (hb : b = decide (u i = u j)) (h1 : 1 ≤ u i) (hle : u i ≤ u j) :
  ki hk (KC i j) W b u () u 0 4 :=
 ⟨w7 i j,fun o=>have:=o.2.2.2 i;((jR i j b u hb h1 hle).w le_rfl (by omega)).2 o⟩
private lemma qG (hk : 2 ≤ K) {W : ℕ} (u : Fin K → ℕ) :
  ki hk (ku (.bounce ⟨1,hk⟩)) W () u () u (2*W) 3 :=
 ⟨kD _,fun o=>⟨o,1+2*W,by omega,by have:=o.1;omega,⟨fun M E=>by
  have r:=w9 M (E.h_op ()) o.1 (congrArg Nat.cast o.2.2.1)
   (K3 E () false () _ rfl rfl) o.u1r
  rwa[E.h_next () false]at r⟩⟩⟩
private lemma WC {hk : 2 ≤ K} (n : ℕ) {R : k5 K Unit Unit} (_hc : R.Clean) {W hi : ℕ}
  (us : ℕ → Fin K → ℕ) (hs : ∀ k < n, ki hk R W () (us k) () (us (k + 1)) 0 hi) :
  ki hk (Wc n R) W () (us 0) () (us n) 0 (n*hi+1):=by
 induction n generalizing us with
 | zero=>exact(KO hk _).z (by omega)
 | succ n ih=>exact((hs 0 (zero_lt_succ n)).seq
   (ih (fun k=>us (k+1)) fun _ h=>hs _ (succ_lt_succ h))).z (by rw[succ_mul];omega)
private def WX (s : Fin K) (ent : k5 K Bool Unit) (body : k5 K Unit Unit) :
  k5 K Unit Unit :=
 Ku (k6 (zK K) (k6 ent (k6 (kY (.isZero s))
  (k6 (wr fun z=>if z then ku .nop else body) (zL K)))))
private lemma wH {hk : 2 ≤ K} (s : Fin K) {ent : k5 K Bool Unit}
  {body : k5 K Unit Unit} (hbc : body.Clean) {W he hb : ℕ} (N : ℕ) (us : ℕ → Fin K → ℕ)
  (hent : ∀ t ≤ N, ki hk ent W (decide (t = 0)) (us t) () (us t) 0 he)
  (hz : ∀ t < N, us t s ≠ 0) (hzN : us N s = 0)
  (hbd : ∀ t < N, ki hk body W () (us t) () (us (t + 1)) 0 hb) :
  ki hk (WX s ent body) W () (us 0) () (us N) 0 ((N+1)*(he+hb+6)) :=
 (wu (ky (kN _ _ _)) N Qb us (hi:=he+hb+5) (hiF:=he+5) rfl
  (fun t g=>⟨(),if_neg (by omega),(((zI t).s (n':=1) (by omega)).seq ((hent t g.le).seq
   ((decide_eq_false (hz t g)▸Ks hk s _).seq ((wq (kD _) (hbd t g)).seq
    ((zy false).s (n':=1) (by omega)))))).z (by omega)⟩)
  ((((zI N).s (n':=1) (by omega)).seq ((hent N le_rfl).seq
   ((decide_eq_true hzN▸Ks hk s _).seq ((wI hbc (KO hk _)).seq
    ((zy true).s (n':=1) (by omega)))))).z (by omega))).z (by linarith)
private def KP (s sc : Fin K) (body : k5 K Unit Unit):k5 K Unit Unit :=
 WX s (K1 sc) (k6 (KN s) (k6 (ku (.inc sc)) body))
private lemma we (s sc : Fin K) (b : k5 K Unit Unit):(KP s sc b).Clean :=
 w5 (ky (kN _ _ _))
private lemma jW {hk : 2 ≤ K} (s sc : Fin K) (hs : 2 ≤ s.1) (hc : 2 ≤ sc.1) (hne : s ≠ sc)
  {body : k5 K Unit Unit} {W hi : ℕ} (N : ℕ) (us : ℕ → Fin K → ℕ) (hN : N ≤ W)
  (iv : ∀ t ≤ N, us t s = N - t ∧ us t sc = t)
  (hb : ∀ t < N, ki hk body W () (update (update (us t) s (N - 1 - t)) sc (t + 1)) ()
   (us (t + 1)) 0 hi) : ki hk (KP s sc body) W () (us 0) () (us N) 0 ((N+1)*(hi+18)) :=
 (wH s (ky (Kl s)) N us (fun t g=>K7 hk sc _ _ (by simp[(iv t g).2]))
  (fun t g=>by rw[(iv t g.le).1];omega) (by simp[(iv N le_rfl).1])
  fun t g=>let ⟨e1,e2⟩:=iv t g.le
   (Kj hk s hs _ (by omega)).seq ((K5 hk sc hc _ (by simp[hne.symm,e2];omega)).seq
    ((hb t g).eq rfl (by simp[hne.symm,e1,e2,show N-1-t=N-t-1 by omega])
     rfl rfl))).z (mul_le_mul_left _ (by omega))
private lemma jH {hk : 2 ≤ K} (s d : Fin K) (hs : 2 ≤ s.1) (hd : 2 ≤ d.1) (hne : s ≠ d) {W : ℕ}
  (u : Fin K → ℕ) (hd0 : u d = 0) (hsW : u s ≤ W):ki hk (KP s d (ku .nop)) W () u ()
   (update (update u s 0) d (u s)) 0 ((u s+1)*19) :=
 (jW s d hs hd hne (u s) (fun t=>update (update u s (u s-t)) d t) hsW
  (fun _ _=>⟨by simp[hne],by simp⟩) fun t _=>(KO hk _).eq rfl rfl rfl (by
   simp[update_comm hne,show u s-1-t=u s-(t+1)by omega])).eq
  rfl (by dsimp only[Nat.sub_zero];rw[WV (by simp[hne.symm,hd0]),WV rfl]) rfl (by simp)
private def wU (sub : Bool) (c : ℕ) (s d sc : Fin K):k5 K Unit Unit :=
 k6 (KP s sc (Wc c (if sub then KN d else ku (.inc d)))) (KP sc s (ku .nop))
private lemma WZ (hk : 2 ≤ K) (sub : Bool) (c : ℕ) (s d sc : Fin K) (hs : 2 ≤ s.1)
  (hd : 2 ≤ d.1) (hc : 2 ≤ sc.1) (h1 : s ≠ d) (h2 : s ≠ sc) (h3 : d ≠ sc) {W : ℕ}
  (u : Fin K → ℕ) (hsc : u sc = 0) (hsW : u s ≤ W)
  (hbd : if sub then c * u s ≤ u d else u d + c * u s ≤ W) :
  ki hk (wU sub c s d sc) W () u ()
   (update u d (if sub then u d-c*u s else u d+c*u s)) 0 ((u s+1)*(5*c+42)):=by
 let f x:=if sub then u d-x else u d+x
 let v t:=update (update (update u s (u s-t)) sc t) d (f (c*t))
 have e0:v 0=u:=by
  dsimp[v];rw[WV (by rw[update_of_ne h3,update_of_ne h1.symm];cases sub<;>simp[f]),
   WV (by simp[h2.symm,hsc]),WV rfl]
 have ev:update (update (v (u s)) sc 0) s (v (u s) sc)=update u d (f (c*u s)):=by
  funext j;by_cases a:j=s;· subst a;simp[v,h1,h3.symm]
  by_cases b:j=sc;· subst b;simp[a,v,hsc,h3.symm]
  by_cases g:j=d;· subst g;simp[v,a,b]
  simp[v,a,b,g]
 refine(((jW s sc hs hc h2 (hi:=5*c+5) (u s) v hsW
   (fun _ _=>⟨by simp[v,h1,h2],by simp[v,h3.symm]⟩) fun t ht=>?_).eq rfl e0 rfl
   rfl).seq ((jH sc s hc hs h2.symm (v (u s)) (by simp[v,h1,h2])
   (by simp[v,h3.symm,hsW])).eq rfl rfl rfl ev)).z
  (by simp only[v,update_of_ne h3.symm,update_self];linarith)
 let b0:=update (update (v t) s (u s-1-t)) sc (t+1)
 have hm:=mul_le_mul_left c (show t+1≤u s by omega);rw[mul_succ]at hm
 refine((WC c (by cases sub<;>[exact kD _;exact Kl d]) (hi:=5)
  (fun k=>update b0 d (f (c*t+k))) fun k _=>?_).eq rfl
  (WV (by simp[b0,v,h3,h1.symm])) rfl (by
   funext j;by_cases a:j=d;· subst a;simp[v,mul_succ]
   by_cases b:j=sc;· subst b;simp[a,b0,v]
   by_cases g:j=s;· subst g;simp[a,b,b0,v];omega
   simp[b0,v,a,b,g])).z (by omega)
 cases sub<;>simp only[f,Bool.false_eq_true,ite_false,ite_true]at hbd ⊢
 · exact(K5 hk d hd _ (by simp;omega)).eq rfl rfl rfl (by simp[add_assoc])
 · exact(Kj hk d hd _ (by simp;omega)).eq rfl rfl rfl (by simp[Nat.sub_sub,add_assoc])
private def WM (i : Fin K):k5 K Unit Bool :=
 k6 (kY (.isZero i)) (k6 (wr fun z =>
   if z then kM K (fun _=>false) (fun _=>())else kY (.div2 i))
  (k6 (kM K swap swap)
   (k6 (Kh fun b:Bool=>if b then kM K (fun _=>()) (fun _=>false)else K1 i) (Wo K))))
private abbrev jU {β : ℕ} (p : Bool × Fin (2 ^ β)):Fin (2^(β+1)) :=
 ⟨2*p.2.1+p.1.toNat,by have:=p.2.2;cases p.1<;>(dsimp[Bool.toNat];rw[pow_succ'];omega)⟩
private abbrev jJ {β : ℕ} (a : Fin (2 ^ (β + 1))):Bool×Fin (2^β) :=
 (decide (a.1%2=1),⟨a.1/2,div_lt_of_lt_mul (by rw[←pow_succ'];exact a.2)⟩)
private def Kk:∀ β,Fin K→k5 K Unit (Fin (2^β))
 | 0,_=>kM K (fun _=>⟨0,Nat.one_pos⟩) (fun _=>())
 | β+1,i=>k6 (WM i) (k6 (wr fun _=>Kk β i) (kM K jU jJ))
private lemma KY:∀ β (i:Fin K),(Kk β i).Clean
 | 0,_=>kN _ _ _|_+1,_=>ky (ky (kQ _))
private lemma wd (hk : 2 ≤ K) (β : ℕ) (i : Fin K) (hi : 2 ≤ i.1) {W : ℕ} (u : Fin K → ℕ) :
  ki hk (Kk β i) W () u ⟨u i%2^β,mod_lt _ (by positivity)⟩
   (update u i (u i/2^β)) 0 (16*(β+1)):=by
 have q (v:Fin K→ℕ) :
   ki hk (WM i) W () v (decide (v i%2=1)) (update v i (v i/2)) 0 12:=by
  by_cases h:v i=0
  · exact(((decide_eq_true h▸Ks hk i v).seq ((wI (kQ _)
     (wp (fun _=>false) (fun _=>()) rfl)).seq (Zy.seq ((wW (kN _ _ _)
      (K7 hk i true v (by simp[h]))).seq Wi)))).z (by omega)).eq
     rfl rfl (by simp[h]) (WV (by simp[h])).symm
  · set b:=decide (v i%2=1);let w:=update v i (v i/2)
    have d:ki hk (Kh fun x:Bool=>if x then kM K (fun _=>()) (fun _=>false)
      else K1 i) W (b,false) w (b,()) w 0 2:=by
     by_cases o:v i%2=1
     · rw[show b=true from decide_eq_true o]
       exact(Wd (wJ i) (wp (fun _=>()) (fun _=>false) rfl)).z (by omega)
     · rw[show b=false from decide_eq_false o]
       exact wW (kN _ _ _) (K7 hk i false w (by simp[w];omega))
    exact((decide_eq_false h▸Ks hk i v).seq ((wq (kN _ _ _)
     (wS hk i hi v (by omega))).seq (Zy.seq (d.seq Wi)))).z (by omega)
 induction β generalizing u with
 | zero=>exact((wp (fun _=>(⟨0,Nat.one_pos⟩:Fin 1)) (fun _=>()) rfl).z
   (by omega)).eq rfl rfl (Fin.ext (by simp[mod_one])) (by simp)
 | succ β ih =>
  refine(((q u).seq ((KI (fun _=>KY β i) _ (ih _)).seq
   (wp jU jJ (by
    cases decide (u i%2=1)<;>refine Prod.ext ?_ (Fin.ext (by dsimp;omega)) <;>
     [simp only[decide_eq_false_iff_not];simp only[decide_eq_true_iff]]<;>(dsimp;omega))))).z
   (by omega)).eq rfl rfl (Fin.ext ?_) (by simp[div_div_eq_div_mul,pow_succ'])
  have hb:(decide (u i%2=1)).toNat=u i%2:=by
   rcases mod_two_eq_zero_or_one (u i)with e|e<;>simp[e]
  have:=mod_lt (u i/2) (@Nat.pow_pos 2 β Nat.zero_lt_two)
  have e:u i=2*(u i/2%2^β)+u i%2+u i/2/2^β*(2*2^β):=by
   have:=div_add_mod (u i/2) (2^β);have:=div_add_mod (u i) 2;linarith
  simp only[update_self,hb,pow_succ'];conv_rhs=>rw[e,add_mul_mod_self_right,mod_eq_of_lt (by omega)]
private def WK (i w : Fin K):k5 K Unit Unit :=
 k6 (ku (.inc i)) (k6 (Ku (k6 (zK K) (k6 (wr fun _=>KN i)
  (k6 (Wo K) (k6 (K1 i) (k6 (ku (.inc i)) (k6 (kY (.cmp i w))
   (k6 (wr fun e=>if e then ku .nop else ku (.double i)) (zL K))))))))) (KN i))
private lemma Qn (i w : Fin K):(WK i w).Clean:=ky (kD _)
private lemma QD (hk : 2 ≤ K) (i : Fin K) (hi : 2 ≤ i.1) {m : ℕ} (u : Fin K → ℕ)
  (h0 : u i = 0) : ki hk (WK i ⟨1,hk⟩) (2^m) () u () (update u i (2^m-1)) 0 120:=by
 let w:Fin K:=⟨1,hk⟩;let p k:=update u i (2^k);have t k:1≤2^k:=one_le_two_pow
 have st k (hk':k ≤ m):=by
  have hl:2^k≤2^m:=pow_le_pow_right (by omega) hk';let f:=decide (k=m)
  let ud:=update u i (2^k-1)
  have hc (e:Bool):(if e then ku (K:=K) .nop else ku (.double i)).Clean:=by
   cases e<;>exact kD _
  have br:KV hk (wr fun e=>if e then ku .nop else ku (.double i)) (2^m) f (p k)
    (f,()) (if f then p m else p (k+1)) 0 (6*2^k+3):=by
   by_cases e:k=m
   · subst e;simpa[f]using(Qz hc true (qr id id rfl)).w le_rfl (by omega)
   · have:2*2^k≤2^m:=pow_succ' 2 k▸pow_le_pow_right (by omega) (by omega)
     simpa[f,e,p,pow_succ']using(Qz hc false (jP i hi (p k) (by simp[p,t])
      (by simpa[p]))).w le_rfl (by simp[p];omega)
  have cp:KV hk (kY (.cmp i w)) (2^m) () (p k) f (p k) 0 (2*2^k+1) :=
   ⟨kQ _,fun o=>by
    have r:=(jL i w (zB hi) (p k) (by simp[p,t]) (by simpa[p,w,o.2.2.1]using hl)).2 o
    rwa[show decide (p k i=p k w)=f by simp[p,w,o.2.2.1,f,pow_right_inj (by omega:1<2)],
     show p k i=2^k by simp[p]]at r⟩
  exact((zI k).q ((Qz (fun _=>Kl i) _ (show KV hk _ _ _ _ _ ud 0 (2*2^k+3)
    by simpa[p,ud]using zE i hi (p k) (by simp[p,t]))).q ((qr fst (·,()) rfl).q
   ((Zw i _ ud (by by_cases e:k=0<;>[simp[ud,e];
     (have:=one_lt_two_pow e;simp[ud,e];omega)])).q
   ((show KV hk _ _ _ ud _ (p k) 0 (2*(2^k-1)+3)by
     simpa[ud,p,sub_add_cancel (t k)]using
      zH i hi ud (by simpa[ud,sub_add_cancel (t k)]using hl)).q
   (cp.q (br.q (zy f)))))))).w le_rfl (show _≤18*2^k+24 by omega)
 refine((show KV hk _ (2^m) _ u _ (p 0) 0 3 by
   simpa[h0,p]using zH i hi u (by simpa only[h0,zero_add]using t m)).q
  ((Zz (ky (kN _ _ _)) m Qb p _ rfl
   (fun k g=>⟨(),if_neg (by omega),by simpa[g.ne]using st k g.le⟩)
   (by simpa using st m le_rfl)).q (show KV hk _ _ _ _ _ _ 0 (2*2^m+3)by
    simpa[p]using zE i hi (p m) (by simp[p,t])))).s fun _=>?_
 have hs n:∑ k ∈ range n,2^k≤2^n:=by
  induction n with | zero=>simp|succ _ ih=>rw[sum_range_succ,pow_succ];omega
 have:=hs m;have:=lt_two_pow_self (n:=m);have:=t m
 rw[sum_add_distrib,←mul_sum,sum_const,card_range,smul_eq_mul];omega
private def qK (i w : Fin K):k5 K Unit Unit :=
 Ku (k6 (zK K) (k6 (wr fun _=>ku (.inc i)) (k6 (Wo K)
  (k6 (KC i w) (k6 (KN i) (k6 (kY (.isZero i))
   (k6 (wr fun z=>if z then ku .nop
     else k6 (kY (.div2 i)) (kM K (fun _=>()) fun _=>true)) (zL K))))))))
private lemma QE (hk : 2 ≤ K) (i : Fin K) (hi : 2 ≤ i.1) {m : ℕ} (u : Fin K → ℕ)
  (h0 : u i = 2 ^ m - 1):ki hk (qK i ⟨1,hk⟩) (2^m) () u () (update u i 0) 0 58:=by
 let w:Fin K:=⟨1,hk⟩;let p t:=update u i (2^(m-t)-1);have r k:1≤2^k:=one_le_two_pow
 have st t (ht:t ≤ m):=by
  have:=r (m-t);have hl:2^(m-t)≤2^m:=pow_le_pow_right (by omega) (by omega)
  let f:=decide (t=m);let up:=update u i (2^(m-t));have hc:∀ e:Bool,(if e then ku (K:=K) .nop
    else k6 (kY (.div2 i)) (kM K (fun _=>()) fun _=>true)).Clean
   | false=>ky (kQ _) | true=>kD _
  have br:KV hk (wr fun e=>if e then ku .nop else
    k6 (kY (.div2 i)) (kM K (fun _=>()) fun _=>true)) (2^m) f (p t) (f,())
    (if f then p m else p (t+1)) 0 (3*2^(m-t)+5):=by
   by_cases g:t=m
   · subst g;simpa[f]using(Qz hc true (qr id id rfl)).w le_rfl (by omega)
   · have:2^(m-t)=2*2^(m-(t+1)):=by
      conv_lhs=>rw[show m-t=m-(t+1)+1 by omega,pow_succ']
     have:=r (m-(t+1))
     have hd:=((jN (hk:=hk) (W:=2^m) i hi (p t) (by simp[p];omega)).q
      (qr (fun _=>()) (fun _=>true) (by simp[p];omega))).w le_rfl
      (show _≤3*2^(m-t)+4 by simp[p];omega)
     rw[show update (p t) i (p t i/2)=p (t+1)by
      simp[p,show (2^(m-t)-1)/2=2^(m-(t+1))-1 by omega]]at hd
     simpa[f,g]using(Qz hc false hd).w le_rfl (by omega)
  have jc:KV hk (KC i w) (2^m) (decide (t=0)) up () up 0 (2*2^(m-t)+2) :=
   ⟨w7 i w,fun o=>by
    have e:decide (t=0)=decide (up i=up w):=by
     simp only[up,w,o.2.2.1,update_self,pow_right_inj (by omega:1<2)]
     by_cases g:t=0<;>[simp[g];(simp[g];omega)]
    simpa[up]using(jR i w _ up e (by simp[up,r]) (by simpa[up,w,o.2.2.1]using hl)).2 o⟩
  exact((zI t).q ((Qz (fun _=>kD _) _
   (show KV hk _ _ _ _ _ up 0 (2*(2^(m-t)-1)+3)by
    simpa[p,up,sub_add_cancel (r _)]using zH i hi (p t) (by simp[p];omega))).q
   ((qr fst (·,()) rfl).q (jc.q ((show KV hk _ _ _ up _ (p t) 0 (2*2^(m-t)+3)by
     simpa[up,p]using zE i hi up (by simp[up,r])).q
   (((show decide (p t i=0)=f by by_cases g:t=m<;>[simp[p,f,g];
     (have:=one_lt_two_pow (by omega:m-t≠0);simp[p,f,g];omega)]) ▸
    jI i (p t)).q (br.q (zy f)))))))).w le_rfl (show _≤12*2^(m-t)+22 by omega)
 have lp:=Zz (ky (kN _ _ _)) m Qb p _ rfl
  (fun t g=>⟨(),if_neg (by omega),by simpa[g.ne]using st t g.le⟩)
  (by simpa[p]using st m le_rfl)
 rw[show p 0=u from WV (by simpa using h0)]at lp;refine lp.s fun _=>?_
 have hs n:∑ t ∈ range n,2^(n-t)≤2*2^n:=by
  induction n with | zero=>simp|succ _ ih=>rw[sum_range_succ',pow_succ'];simp at ih ⊢;omega
 have:=hs m;have:=lt_two_pow_self (n:=m);have:=r m
 rw[sum_add_distrib,←mul_sum,sum_const,card_range,smul_eq_mul];omega
private def Zp (i : Fin K):k5 K Unit Bool :=
 k6 (kY (.isZero i)) (k6 (wr fun z=>if z then ku .nop else KN i) (Wo K))
private def Zq (i : Fin K):k5 K Bool Unit :=
 k6 (wr fun z=>if z then ku .nop else ku (.inc i)) (k6 (Wo K) (K1 i))
private def zx (i : Fin K):k5 K Unit (Fin 3) :=
 k6 (Zp i) (k6 (wr fun z=>if z then kM K (fun _=>true) (fun _=>())else Zp i)
  (kM K (fun p:Bool×Bool=>if p.1 then 0 else if p.2 then 1 else 2)
   fun r=>(decide (r.1=0),decide (r.1≤1))))
private def zF (i : Fin K):k5 K (Fin 3) Unit :=
 k6 (kM K (fun r:Fin 3=>(decide (r.1=0),decide (r.1≤1)))
   fun p=>if p.1 then 0 else if p.2 then 1 else 2)
  (k6 (Kh fun z:Bool=>if z then kM K (fun _=>()) (fun _=>true)else Zq i)
   (k6 (Wo K) (Zq i)))
private def Wt (i : Fin K):k5 K Bool Unit :=
 k6 (kM K (·,()) fst) (k6 (Kh fun _=>zx i)
  (k6 (kM K snd fun r:Fin 3=>(decide (r.1≤1),r)) (zF i)))
private lemma Zu {hk : 2 ≤ K} (i : Fin K) (hi : 2 ≤ i.1) {W : ℕ} (u : Fin K → ℕ) :
  ki hk (zx i) W () u ⟨min (u i) 2,by omega⟩ (update u i (u i-2)) 0 28:=by
 have f (v:Fin K→ℕ) :
   ki hk (Zp i) W () v (decide (v i=0)) (update v i (v i-1)) 0 12:=by
  by_cases h:v i=0
  · exact(((decide_eq_true h▸Ks hk i v).seq ((wI (Kl i) (KO hk v)).seq
     Wi)).z (by omega)).eq rfl rfl (by simp[h]) (WV (by simp[h])).symm
  · exact(((decide_eq_false h▸Ks hk i v).seq ((wq (kD _)
     (Kj hk i hi v (by omega))).seq Wi)).z (by omega)).eq rfl rfl (by simp[h]) rfl
 by_cases h:u i=0
 · exact(((decide_eq_true h▸f u).seq ((wI (ky (kQ _))
    (wp (fun _=>true) (fun _=>()) rfl)).seq (wp _ _ rfl))).z (by omega)).eq
    rfl rfl (Fin.ext (by simp[h])) (by simp[h])
 · exact(((decide_eq_false h▸f u).seq ((wq (kN _ _ _) (f _)).seq (wp _ _
    (by by_cases g:u i=1<;>[simp[g];simp[show u i-1≠0 by omega]])))).z
    (by omega)).eq rfl rfl (Fin.ext (by by_cases g:u i=1<;>[simp[g];
     simp[show u i-1≠0 by omega,show min (u i) 2=2 by omega]])) (by simp[Nat.sub_sub])
private lemma Zx {hk : 2 ≤ K} (i : Fin K) (hi : 2 ≤ i.1) {W : ℕ} (v : ℕ) (u : Fin K → ℕ)
  (hu : u i = v - 2) (hv : v ≤ W) :
  ki hk (zF i) W ⟨min v 2,by omega⟩ u () (update u i v) 0 38:=by
 have f (z:Bool) (w:Fin K→ℕ) (hz:z=true→w i=0)
   (hb:(if z then 0 else w i+1)≤W) :
   ki hk (Zq i) W z w () (update w i (if z then 0 else w i+1)) 0 10:=by
  cases z
  · exact((wq (kD _) (K5 hk i hi w hb)).seq
     (Wi.seq (K7 hk i false _ (by simp)))).z (by omega)
  · exact(((wI (kD _) (KO hk w)).seq (Wi.seq
     (K7 hk i true w (by simp[hz rfl])))).z (by omega)).eq rfl rfl rfl (WV (hz rfl)).symm
 have hm:ki hk _ W (⟨min v 2,by omega⟩:Fin 3) u (decide (v=0),decide (v ≤ 1)) u 0 1 :=
  (wp (fun r:Fin 3=>(decide (r.1=0),decide (r.1≤1)))
   (fun p=>if p.1 then 0 else if p.2 then 1 else 2)
   (Fin.ext (by
    by_cases a:v=0;· simp[a]
    by_cases b:v=1<;>[simp[b];simp[show min v 2=2 by omega]]))).eq
   rfl rfl (Prod.ext (by simp) (by dsimp;by_cases g:v≤1 <;>
    [simp[g,show min v 2≤1 by omega];simp[g,show ¬min v 2≤1 by omega]])) rfl
 by_cases h0:v=0
 · subst h0;exact((hm.seq ((Wd (ky WD) (wp (fun _=>()) (fun _=>true) rfl)).seq
    (Wi.seq (f true u (fun _=>hu) zero_le)))).z (by omega)).eq rfl rfl rfl (by simp)
 · have e1:(if decide (v ≤ 1)then 0 else u i+1)=v-1:=by
    by_cases g:v≤1<;>[simp[g];(simp[g,hu];omega)]
   have r1:=(f (decide (v ≤ 1)) u (fun g=>by simp at g;omega) (by rw[e1];omega)).eq
    rfl rfl rfl (show _=update u i (v-1)by rw[e1])
   have r2:=(f false (update u i (v-1)) nofun (by simp;omega)).eq rfl rfl rfl
    (show _=update u i v by
     simp only[Bool.false_eq_true,ite_false,update_self,update_idem];exact congrArg _ (by omega))
   exact((hm.eq rfl rfl (show _=(false,decide (v ≤ 1))by simp[h0]) rfl).seq
    ((wW (kN _ (fun _=>()) (fun _=>true)) r1).seq ((Wi (a:=false)).seq r2))).z
    (by omega)
private def KQ (s sc : Fin K):k5 K Bool Unit :=
 k6 (wr fun b=>k6 (KP s sc (ku .nop)) (if b then ku (.inc s)else ku .nop))
  (k6 (kM K (fun p:Bool×Unit=>!p.1) fun z=>(!z,())) (k6 (K1 s)
   (WX sc (Wt s) (k6 (KN sc) (k6 (ku (.inc s)) (ku (.inc s)))))))
private lemma wM (hk : 2 ≤ K) (s sc : Fin K) (hs : 2 ≤ s.1) (hc : 2 ≤ sc.1)
  (hne : s ≠ sc) {W : ℕ} (b : Bool) (u : Fin K → ℕ) (hsc : u sc = 0) (hbd : 2 * u s + b.toNat ≤ W) :
  ki hk (KQ s sc) W b u () (update u s (2*u s+b.toNat)) 0 (120*(u s+2)):=by
 let w t:=update (update u s (2*t+b.toNat)) sc (u s-t)
 have h1:ki hk (if b then ku (.inc s)else ku .nop) W ()
   (update (update u s 0) sc (u s)) () (w 0) 0 5:=by
  cases b
  · exact((KO hk _).z (by omega)).eq rfl rfl rfl (by simp[w])
  · exact(K5 hk s hs _ (by simp[hne];simp at hbd;omega)).eq rfl rfl rfl
     (by simp[w,update_comm hne])
 have hj t (_:t ≤ u s):ki hk (Wt s) W (decide (t=0)) (w t) () (w t) 0 72 :=
  ((u0y.seq ((Ko _ (Zu s hs (w t))).seq
   ((wp snd (fun r:Fin 3=>(decide (r.1≤1),r)) (Prod.ext (by
    simp only[w,update_of_ne hne,update_self];by_cases e:t=0
    · cases b<;>simp[e]
    · rw[decide_eq_false e,decide_eq_false (by cases b<;>dsimp<;>omega)]) rfl)).seq
   (Zx s hs (w t s) _ (by simp) (by simp[w,hne];omega))))).z (by omega)).eq
   rfl rfl rfl (by simp)
 have lp:=(wH sc (ky (Kl sc)) (u s) w hj (fun _ _=>by simp[w];omega)
  (by simp[w]) fun t _=>((Kj hk sc hc (w t) (by simp[w];omega)).seq
   ((K5 hk s hs _ (by simp[w,hne];omega)).seq
    (K5 hk s hs _ (by simp[w,hne];omega)))).eq rfl rfl rfl (by
   simp only[w,update_self,update_idem,update_of_ne hne,show u s-t-1=u s-(t+1)by omega,
    show 2*t+b.toNat+1+1=2*(t+1)+b.toNat by omega]
   rw[update_comm hne.symm,update_idem])).eq rfl rfl rfl
  (by simp only[w,Nat.sub_self];exact WV (by simp[hne.symm,hsc]))
 exact((KI (F:=fun z=>k6 (KP s sc (ku .nop))
   (if z then ku (.inc s)else ku .nop)) (fun _=>ky (we s sc _)) b
  ((jH s sc hs hc hne u hsc (by omega)).seq h1)).seq
  ((wp (fun p:Bool×Unit=>!p.1) (fun z=>(!z,())) (by simp)).seq
   ((K7 hk s (!b) (w 0) (by cases b<;>simp[w,hne])).seq lp))).z (by omega)
private def K2:∀ β,Fin K→Fin K→k5 K (Fin (2^β)) Unit
 | 0,_,_=>kM K (fun _=>()) (fun _=>⟨0,Nat.one_pos⟩)
 | β+1,s,sc=>k6 (kM K (fun a:Fin (2^(β+1))=>(decide (a.1%2=1),
   (⟨a.1/2,div_lt_of_lt_mul (by rw[←pow_succ'];exact a.2)⟩:Fin (2^β))))
   fun p=>⟨2*p.2.1+p.1.toNat,by have:=p.2.2;cases p.1<;>(dsimp[Bool.toNat];rw[pow_succ'];omega)⟩)
  (k6 (Kh fun _=>K2 β s sc) (k6 (Wo K) (KQ s sc)))
private lemma KJ (hk : 2 ≤ K) (β : ℕ) (s sc : Fin K) (hs : 2 ≤ s.1)
  (hc : 2 ≤ sc.1) (hne : s ≠ sc) {W : ℕ} (a : Fin (2 ^ β)) (u : Fin K → ℕ) (hsc : u sc = 0)
  (hbd : u s * 2 ^ β + a.1 ≤ W) : ki hk (K2 β s sc) W a u () (update u s (u s*2^β+a.1))
   0 (125*(β+1)*(u s*2^β+a.1+2)):=by
 induction β generalizing u with
 | zero=>exact((wp (fun _:Fin 1=>()) (fun _=>⟨0,Nat.one_pos⟩)
   (Fin.ext (by simp))).eq rfl rfl rfl (by simp)).z (by omega)
 | succ β ih =>
  have eb:(decide (a.1%2=1)).toNat=a.1%2:=by
   rcases mod_two_eq_zero_or_one a.1 with e|e<;>simp[e]
  have f:2*(u s*2^β+a.1/2)+(decide (a.1%2=1)).toNat =
    u s*2^(β+1)+a.1:=by
   rw[eb,show u s*2^(β+1)=2*(u s*2^β) from (by rw[pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2])]
   have:=div_add_mod a.1 2;omega
  let b:Fin (2^β):=⟨a.1/2,div_lt_of_lt_mul (by rw[←pow_succ'];exact a.2)⟩
  refine(((wp (fun x:Fin (2^(β+1))=>(decide (x.1%2=1),
    (⟨x.1/2,div_lt_of_lt_mul (by rw[←pow_succ'];exact x.2)⟩:Fin (2^β))))
    (fun p=>⟨2*p.2.1+p.1.toNat,by have:=p.2.2;cases p.1<;>(dsimp[Bool.toNat];rw[pow_succ'];omega)⟩)
    (Fin.ext (by dsimp only;rw[eb];exact div_add_mod a.1 2))).seq
   ((Ko _ (ih b u hsc (by dsimp only[b];omega))).seq (Wi.seq
    (wM hk s sc hs hc hne _ _ (by simp[hne.symm,hsc])
     (by simp only[update_self];dsimp only[b];rw[f];exact hbd))))).eq
   rfl rfl rfl (by simp only[update_self,update_idem];dsimp only[b];rw[f])).z ?_
  let X:=u s*2^β+a.1/2;simp only[update_self];dsimp only[b];rw[←f]
  refine le_trans ?_ (mul_le_mul_left (125*(β+2)) (show X+2≤2*X+_+2 by omega))
  have:125*(β+2)*(X+2)=125*(β+1)*(X+2)+125*(X+2):=by simp only[Nat.mul_add,Nat.add_mul];omega
  dsimp only[X]at this ⊢;omega
end
private abbrev u1z:=TuringMachine
private abbrev kV (M : TuringMachine):=Fin (M.numStates+2)×Fin (kp M+1)
private abbrev qW (M : u1z):=Fin 3×Fin 3×(Fin 5→Fin (M.numSyms+4))
private abbrev qV (M : u1z):=kV M×qW M
private abbrev jK (M : u1z):=(kV M×Fin 3)×qW M
private def WU {A S : ℕ} (hA : 0 < A) (tp : Fin (S + 1) → Fin A) (h : ℕ) (o : Fin 5):Fin A :=
 if _:2≤h+o.1∧h+o.1≤S+2 then tp ⟨h+o.1-2,by omega⟩else⟨0,hA⟩
private def WS (M : u1z) (w : qV M):kq M (w.2.1.1+w.2.2.1.1) :=
 (w.1.1,⟨w.2.1.1,by omega⟩,fun i=>w.2.2.2 ⟨2-w.2.1.1+i.1,by omega⟩)
private def Qa (M : u1z) (w : qV M):Bool :=
 decide (w.1.1.1=1)&&(kv (WS M w) w.1.2.1).isNone
private def zw (M : u1z) (k : ℕ):Fin (kp M+1) :=
 if h:k < kp M+1 then⟨k,h⟩else 0
private def QX (M : u1z) (rev : Bool) (w : qV M):jK M :=
 let lo:=w.2.1;let hi:=w.2.2.1
 let s:=if rev then kR (WS M w,w.1.2.1)else k9 (WS M w,w.1.2.1)
 (((s.1.1,zw M s.2),if s.1.2.1.1+1=lo.1 then 0 else if s.1.2.1.1=lo.1+1 then 2 else 1),
  lo,hi,fun o=>if _:2≤o.1+lo.1∧o.1≤2+hi.1 then s.1.2.2 ⟨o.1+lo.1-2,by omega⟩else w.2.2.2 o)
private def zD (M : u1z) (rev : Bool) (wo : jK M):qV M :=
 let (((q,k),sh),lo,hi,nc):=wo;let h:=lo.1+sh.1-1
 let c:kq M (lo.1+hi.1):=(q,if g:h < lo.1+hi.1+1 then⟨h,g⟩
  else⟨lo.1,by omega⟩,fun i=>nc ⟨2-lo.1+i.1,by omega⟩)
 let s:=if rev then k9 (c,k.1)else kR (c,k.1)
 ((s.1.1,zw M s.2),lo,hi,fun o=>if _:2≤o.1+lo.1∧o.1≤2+hi.1 then
  s.1.2.2 ⟨o.1+lo.1-2,by omega⟩else nc o)
private def zG (M : u1z) (rev : Bool) (w : qV M):Fin 3 :=
 let s:=if rev then k9 (WS M w,w.1.2.1)else kR (WS M w,w.1.2.1)
 if s.1.2.1.1=w.2.1.1+1 then 0 else if s.1.2.1.1+1=w.2.1.1 then 2 else 1
section
variable {M : TuringMachine} {S : ℕ}
private abbrev WT (c : kq M S) (k : ℕ) (hk : k ≤ kp M):qV M :=
 ((c.1,⟨k,lt_succ_of_le hk⟩),⟨min c.2.1.1 2,by omega⟩,⟨min (S-c.2.1.1) 2,by omega⟩,
  WU (by omega) c.2.2 c.2.1.1)
private def qt {R : ℕ} (c : kq M S) (d : kq M R) (a b : ℕ):Prop :=
 d.1=c.1∧d.2.1.1+a=c.2.1.1+b∧∀ (i:Fin (R+1)) (j:Fin (S+1)),i.1+a=j.1+b→d.2.2 i=c.2.2 j
private lemma QW (c x : kq M S) {d : kq M (min c.2.1.1 2 + min (S - c.2.1.1) 2)}
  (h : qt x d c.2.1.1 (min c.2.1.1 2)) (b1 : x.2.1.1 ≤ c.2.1.1 + 1)
  (b2 : c.2.1.1 ≤ x.2.1.1 + 1) :
  (k2 d=d↔k2 x=x)∧qt (k2 x) (k2 d) c.2.1.1 (min c.2.1.1 2) ∧
  kK d=kK x∧(∀ p,(kb d p).isSome=(kb x p).isSome ∧
   ∀ u v,kb x p=some u→kb d p=some v→qt u v c.2.1.1 (min c.2.1.1 2)) ∧
  ∀ k,kv d k=kv x k∧kW d k=kW x k:=by
 let ch:=c.2.1.1;let lo:=min ch 2;let R:=lo+min (S-ch) 2
 have:=c.2.1.2;have:=x.2.1.2;have:=d.2.1.2;have:=h.2.1
 have t:d.2.1.1=0↔x.2.1.1=0:=by omega
 have l:d.2.2 d.2.1=x.2.2 x.2.1:=h.2.2 _ _ (by omega)
 have cu p r s (hp:r.1+ch=p.1+lo) (i:Fin (R+1)) (j:Fin (S+1))
   (e:i.1+ch=j.1+lo):update d.2.2 r s i=update x.2.2 p s j:=by
  by_cases g:i=r
  · simp[g,show j=p from Fin.ext (by rw[g]at e;omega)]
  · rw[update_of_ne g,update_of_ne fun k=>g (Fin.ext (by rw[k]at e;omega))]
    exact h.2.2 i j e
 have st:(k2 d=d↔k2 x=x)∧qt (k2 x) (k2 d) ch lo:=by
  unfold k2;rw[h.1,l];by_cases h1:x.1.1=1
  · simp only[h1,ite_true];exact⟨by simp,h⟩
  simp only[h1,ite_false];set r:=M.trans x.1 (x.2.2 x.2.1)
  have o:(r.2.2.moveHead d.2.1.1<R+1↔r.2.2.moveHead x.2.1.1<S+1) ∧
    (r.2.2.moveHead x.2.1.1<S+1 → r.2.2.moveHead d.2.1.1+ch=r.2.2.moveHead x.2.1.1+lo):=by
   cases r.2.2<;>simp only[TapeMove.moveHead]<;>dsimp[R,lo]at *<;>omega
  by_cases hb:r.2.2.moveHead x.2.1.1<S+1
  · rw[dif_pos (o.1.mpr hb),dif_pos hb]
    have fx {N} (y:kq M N) (hy:r.2.2.moveHead y.2.1.1<N+1) :
      ((r.1,⟨_,hy⟩,update y.2.2 y.2.1 r.2.1):kq M N)=y ↔
       r.1=y.1∧r.2.2.moveHead y.2.1.1=y.2.1.1∧r.2.1=y.2.2 y.2.1 :=
     ⟨fun e=>⟨congrArg fst e,congrArg (·.2.1.1) e,by simpa using congrArg (·.2.2 y.2.1) e⟩,
      fun ⟨a,b,g⟩=>Prod.ext a (Prod.ext (Fin.ext b) (WV g.symm))⟩
    rw[fx d,fx x,h.1,l];have ha:=o.2 hb
    exact⟨and_congr_right fun _=>and_congr_left fun _=>by omega,rfl,ha,cu _ _ _ h.2.1⟩
  · rw[dif_neg (mt o.1.mp hb),dif_neg hb];exact⟨by simp,h⟩
 have pr p:(kb d p).isSome=(kb x p).isSome ∧
   ∀ u v,kb x p=some u→kb d p=some v→qt u v ch lo:=by
  let q:Fin (M.numStates+2):=⟨p.1%_,mod_lt _ (by omega)⟩
  let z:Fin (M.numSyms+4):=⟨p.1/(M.numStates+2)%_,mod_lt _ (by omega)⟩;let rs:=M.trans q z
  have w (px:Fin (S+1)) (pd:Fin (R+1)) (m:TapeMove) (hp:pd.1+ch=px.1+lo) :
    let f {N} (y:kq M N) (py:Fin (N+1)):Option (kq M N) :=
     if rs.1=y.1∧rs.2.1=y.2.2 py∧rs.2.2=m∧¬(q=y.1∧py=y.2.1∧z=y.2.2 py)
      then some (q,py,update y.2.2 py z)else none
    (f d pd).isSome=(f x px).isSome∧∀ u v,f x px=some u→f d pd=some v→qt u v ch lo:=by
   have eh:pd=d.2.1↔px=x.2.1:=by rw[Zo,Zo];omega
   dsimp only;simp only[h.1,h.2.2 pd px hp,eh];split_ifs
   · exact⟨rfl,fun _ _ a b=>by cases a;cases b;exact⟨rfl,hp,cu px pd z hp⟩⟩
   · simp
  unfold kb;by_cases hq:p.1%(M.numStates+2)=1;· simp[hq]
  simp only[hq,ite_false]
  rcases (by omega:∀ n<4,n=0∨n=1∨n=2∨n=3) _
   (div_div_eq_div_mul .. ▸ div_lt_of_lt_mul p.2)with e|e|e|e <;>
   simp only[Kg,e,ite_true,ite_false,Nat.one_ne_zero,OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one]
  · by_cases g:x.2.1.1=0<;>[simp only[g,t.mpr g,ite_true];simp[g,mt t.mp g]]
    exact w _ _ _ (by dsimp;omega)
  · by_cases g:x.2.1.1<S
    · rw[dif_pos (by omega),dif_pos (by dsimp[R,lo]at *;omega)];exact w _ _ _ (by dsimp;omega)
    · rw[dif_neg (by omega),dif_neg (by dsimp[R,lo]at *;omega)];simp
  · rw[dif_pos x.2.1.2,dif_pos d.2.1.2];exact w _ _ _ h.2.1
  · by_cases g:x.2.1.1=0;· simp[g,t.mpr g]
    have:=mt t.mp g;rw[if_neg (by omega),if_pos (by omega),dif_pos (by omega),
     if_neg (by omega),if_pos (by omega),dif_pos (by omega)]
    exact w _ _ _ (by dsimp;omega)
 have ef (P:Fin (kp M)→Bool) :
   (fun p=>P p&&(kb d p).isSome)=fun p=>P p&&(kb x p).isSome :=
  funext fun p=>by rw[(pr p).1]
 exact⟨st.1,st.2,by unfold kK;simp only[h.1,l,t],pr,fun k =>
  ⟨by unfold kv;rw[ef],by unfold kW;rw[ef]⟩⟩
private lemma Zs (c : kq M S) (k : ℕ) (hk : k ≤ kp M) :
  qt c (WS M (WT c k hk)) c.2.1.1 (min c.2.1.1 2) :=
 ⟨rfl,add_comm ..,fun i _ _=>by
  have:=c.2.1.2;have:=i.2;dsimp[WS,WT,WU]
  rw[dif_pos (by omega)];exact congrArg c.2.2 (Fin.ext (by dsimp;omega))⟩
private lemma Zr (x : kq M S) : x.2.1.1≤(k2 x).2.1.1+1∧(k2 x).2.1.1≤x.2.1.1+1 ∧
  ∀ j,j≠x.2.1→(k2 x).2.2 j=x.2.2 j:=by
 unfold k2;split_ifs;· exact⟨by omega,by omega,fun _ _=>rfl⟩
 dsimp only;split_ifs
 · have:=x.2.1.2;dsimp only;refine⟨?_,?_,fun _ h=>update_of_ne h ..⟩ <;>
    (cases (M.trans x.1 (x.2.2 x.2.1)).2.2<;>dsimp[TapeMove.moveHead]<;>omega)
 · exact⟨by omega,by omega,fun _ _=>rfl⟩
private lemma u0P (rev : Bool) (c : kq M S) (k : ℕ) (hv : K9 (c, k)) (hk : k ≤ kp M)
  (ha : if rev then ∃ s, K9 s ∧ ¬(k2 s.1 = s.1 ∧ kv s.1 s.2 = none) ∧
    k9 s = (c, k) else ¬(k2 c = c ∧ kv c k = none)) :
  let w:=WT c k hk;let wo:=QX M rev w
  let s:=if rev then kR (c,k)else k9 (c,k);let sh:=wo.1.2
  ∃ d0:s.2≤kp M,zD M rev wo=w∧wo.1.1=(s.1.1,⟨s.2,lt_succ_of_le d0⟩) ∧
   1≤c.2.1.1+sh.1∧c.2.1.1+sh.1≤S+1∧s.1.2.1.1=c.2.1.1+sh.1-1 ∧
   wo.2=(⟨min c.2.1.1 2,by omega⟩,⟨min (S-c.2.1.1) 2,by omega⟩,
    WU (by omega) s.1.2.2 c.2.1.1) ∧
   (∀ j:Fin (S+1),j.1+2<c.2.1.1∨c.2.1.1+2<j.1→s.1.2.2 j=c.2.2 j) ∧
   zG M rev (WT s.1 s.2 d0)=sh:=by
 let ch:=c.2.1.1;have:=c.2.1.2;let w:=WT c k hk;let cm:=WS M w
 let lo:=min ch 2;let hi:=min (S-ch) 2
 rcases QW c c (Zs c k hk) (by omega) (by omega)with⟨fx,st,cd,pr,np⟩
 have pd p (hp:(kb c p).isSome=true) :
   ∃ x xm,kb c p=some x∧kb cm p=some xm∧qt x xm ch lo ∧
    x.2.1.1≤ch+1∧ch ≤ x.2.1.1+1∧∀ j:Fin (S+1),j.1≠x.2.1.1→x.2.2 j=c.2.2 j:=by
  obtain ⟨x,hx⟩:=u1q.mp hp;obtain ⟨xm,mx⟩:=u1q.mp ((pr p).1.trans hp)
  rcases Zr x with⟨a1,a2,ao⟩;rw[(kE.1 c x p hx).1]at a1 a2 ao
  exact⟨x,xm,hx,mx,(pr p).2 x xm hx mx,a1,a2,fun j g=>(ao j (qu g)).symm⟩
 obtain ⟨⟨c1,k1⟩,sm,er,em,im,ir,w1,d0,cp,a1,a2,eo⟩ :
   ∃ (s1:kq M S×ℕ) (sm:kq M (lo+hi)),(if rev then kR (c,k)else k9 (c,k))=s1 ∧
    (if rev then kR (cm,k)else k9 (cm,k))=(sm,s1.2) ∧
    (if rev then k9 (sm,s1.2)else kR (sm,s1.2))=(cm,k) ∧
    (if rev then k9 s1 else kR s1)=(c,k)∧K9 s1∧s1.2≤kp M ∧
    qt s1.1 sm ch lo∧s1.1.2.1.1≤ch+1∧ch ≤ s1.1.2.1.1+1 ∧
    ∀ j:Fin (S+1),j.1≠ch→j.1≠s1.1.2.1.1→s1.1.2.2 j=c.2.2 j:=by
  cases rev<;>simp only[Bool.false_eq_true,ite_false,ite_true]at ha ⊢
  · rcases Ke (c,k) hv ha with⟨v1,ir⟩
    rcases Ke (cm,k) (hv.imp id fun ⟨a,b⟩=>⟨a,(pr ⟨k-1,a⟩).1.trans b⟩)
     (fun ⟨a,b⟩=>ha ⟨fx.mp a,(np k).1▸b⟩)with⟨_,im⟩
    cases hn:kv c k with
    | some p =>
     rcases pd p ((kB c).2.2 k p hn).2.1 with⟨x,xm,hx,mx,cp,a1,a2,ao⟩
     have f:k9 (c,k)=(x,0):=by simp[k9,hn,hx]
     have q:k9 (cm,k)=(xm,0):=by unfold k9;dsimp only;rw[(np k).1,hn];dsimp only;rw[mx]
     exact⟨_,xm,f,q,q▸im,f▸ir,f▸v1,zero_le,cp,a1,a2,fun j _=>ao j⟩
    | none =>
     have n:k2 c≠c:=fun e=>ha ⟨e,hn⟩
     have f:k9 (c,k)=(k2 c,(kK c).1+1):=by simp[k9,hn,n]
     have q:k9 (cm,k)=(k2 cm,(kK c).1+1):=by
      unfold k9;dsimp only;rw[(np k).1,hn];dsimp only;rw[if_neg (mt fx.mp n),cd]
     rcases Zr c with⟨a1,a2,ao⟩
     exact⟨_,_,f,q,q▸im,f▸ir,f▸v1,(kK c).2,st,a2,a1,fun j g _=>ao j (qu g)⟩
  · rcases ha with⟨⟨x0,k0⟩,v0,a0,f0⟩
    have r:kR (c,k)=(x0,k0):=f0▸(Ke _ v0 a0).2
    have d2:k0≤kp M:=by rcases v0 with rfl|⟨g,_⟩<;>omega
    by_cases kz:k=0
    · subst kz
      have n:k2 c≠c:=by
       unfold k9 at f0;cases hn:kv x0 k0<;>simp only[hn]at f0
       · split_ifs at f0 with g
         · exact(a0 ⟨g,hn⟩).elim
         · exact absurd (congrArg snd f0) (by omega)
       · obtain ⟨y,hy⟩:=u1q.mp ((kB x0).2.2 _ _ hn).2.1
         simp only[hy]at f0;rcases kE.1 x0 y _ hy with⟨ys,ne,_⟩
         cases congrArg fst f0;exact fun g=>ne (g.symm.trans ys)
      have sm:=mt fx.mp n;rcases Zr c with⟨a1,a2,ao⟩
      have pe:=((QW c _ st a2 a1).2.2.2.2 (kK c).1).2
      have pm:kb (k2 cm) (kK c)=some cm:=cd▸kE.2 cm sm
      have nx:kv (k2 cm) (kW (k2 c) (kK c).1)=some (kK c) :=
       pe▸((kB (k2 cm)).1 _ (by simp[pm])).1
      cases (show (k2 c,kW (k2 c) (kK c).1)=(x0,k0)by
       simpa[kR,n]using r)
      exact⟨_,_,r,by unfold kR;dsimp only;rw[if_pos rfl,if_neg sm,cd,pe],
       by unfold k9;dsimp only;rw[nx];dsimp only;rw[pm],
       f0,v0,d2,st,a2,a1,fun j g _=>ao j (qu g)⟩
    · obtain ⟨h1,h2⟩:=hv.resolve_left kz
      rcases pd ⟨k-1,h1⟩ h2 with⟨x,xm,hx,mx,cp,a1,a2,ao⟩
      rcases kE.1 cm xm _ mx with⟨xs,nm,xc⟩
      have hl:kH xm=kH x:=((QW c x cp a1 a2).2.2.2.2 (kp M)).2
      cases (show (x,kH x)=(x0,k0)by simpa[kR,kz,h1,hx]using r)
      exact⟨_,xm,r,by unfold kR;dsimp only;rw[if_neg kz,dif_pos h1,mx];simp only[hl],
       by
        dsimp only;rw[←hl];unfold k9;dsimp only;rw[(kB xm).2.1.1]
        dsimp only;rw[if_neg fun g=>nm (g.symm.trans xs),xs,xc]
        exact Prod.ext rfl (by dsimp;omega),f0,v0,d2,cp,a1,a2,fun j _=>ao j⟩
 dsimp only at em im cp a1 a2 eo d0
 have:=sm.2.1.2;have:=c1.2.1.2;have:=cp.2.1;have km:=lt_succ_of_le d0
 let sh:Fin 3:=if sm.2.1.1+1=lo then 0 else if sm.2.1.1=lo+1 then 2 else 1
 have v:QX M rev w=(((sm.1,⟨k1,km⟩),sh),⟨lo,by omega⟩,⟨hi,by omega⟩,
   fun o=>if _:2≤o.1+lo∧o.1≤2+hi then sm.2.2 ⟨o.1+lo-2,by omega⟩
    else w.2.2.2 o):=by
  unfold QX;dsimp only
  rw[show (if rev then kR (WS M w,w.1.2.1)else k9 (WS M w,w.1.2.1)) =
   (sm,k1)from em];simp only[zw,dif_pos km];rfl
 have t:lo+sh.1=sm.2.1.1+1:=by
  have:lo=min ch 2:=rfl;have:ch=c.2.1.1:=rfl;dsimp only[sh];split_ifs<;>[(change lo+0=_;omega);
   (change lo+2=_;omega);(change lo+1=_;omega)]
 change ∃ _:(if rev then kR (c,k)else k9 (c,k)).2≤kp M,_
 simp only[show WT c k hk=w from rfl,er,v]
 refine⟨d0,?_,Prod.ext cp.1 rfl,by dsimp only[lo]at t;omega,
  by have:lo=min ch 2:=rfl;have:hi=min (S-ch) 2:=rfl;have:ch=c.2.1.1:=rfl;omega,
  by have:lo=min c.2.1.1 2:=rfl;omega,Prod.ext rfl (Prod.ext rfl (funext fun o=>?_)),
  fun j _=>eo j (by omega) (by omega),?_⟩
 · unfold zD;dsimp only;have:lo≤2:=min_le_right _ _;have:hi≤2:=min_le_right _ _
   have e1:((sm.1,if g:lo+sh.1-1<lo+hi+1 then⟨lo+sh.1-1,g⟩else⟨lo,by omega⟩,
     fun i:Fin (lo+hi+1)=>if _:2≤2-lo+i.1+lo∧2-lo+i.1≤2+hi
      then sm.2.2 ⟨2-lo+i.1+lo-2,by omega⟩else w.2.2.2 ⟨2-lo+i.1,by omega⟩) :
     kq M (lo+hi))=sm :=
    Prod.ext rfl (Prod.ext (by rw[dif_pos (by omega)];exact Fin.ext (by dsimp;omega))
     (funext fun i=>by
      have:=i.2;dsimp only;rw[dif_pos (by omega)]
      exact congrArg sm.2.2 (Fin.ext (by dsimp only;omega))))
   simp only[e1,im,zw,dif_pos (lt_succ_of_le hk)]
   refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun o=>?_)))
   dsimp only;by_cases g:2≤o.1+lo∧o.1≤2+hi
   · rw[dif_pos g];exact congrArg w.2.2.2 (Fin.ext (show 2-lo+(o.1+lo-2)=o.1 by omega))
   · rw[dif_neg g,dif_neg g]
 · dsimp only[WU,w,WT];by_cases g:2≤ch+o.1∧ch+o.1≤S+2
   · rw[dif_pos (by dsimp[lo,hi];omega),dif_pos g];exact cp.2.2 _ _ (by dsimp[lo];omega)
   · rw[dif_neg (by dsimp[lo,hi];omega),dif_neg g,dif_neg g]
 · let d1:=WS M (WT c1 k1 d0);let h1:=c1.2.1.1
   rcases QW c1 c1 (Zs c1 k1 d0) (by omega) (by omega)with⟨f1,t1,_,p1,n1⟩
   have sb {a b d:ℕ}
     (e:(if k2 c1=c1 then(c1,a)else(k2 c1,b))=(c,k)) :
     (if k2 d1=d1 then(d1,a)else(k2 d1,d)).1.2.1.1+h1=ch+min h1 2:=by
    by_cases g:k2 c1=c1
    · rw[if_pos g]at e;rw[if_pos (f1.mpr g),show ch=c1.2.1.1 from(congrArg (·.1.2.1.1) e).symm]
      exact add_comm ..
    · rw[if_neg g]at e
      rw[if_neg (mt f1.mp g),show ch=(k2 c1).2.1.1 from(congrArg (·.1.2.1.1) e).symm]
      exact t1.2.1
   have pb p (hp:(kb c1 p).isSome=true) (e:∀ y,kb c1 p=some y→y.2.1.1=ch) :
     ∃ ym,kb d1 p=some ym∧ym.2.1.1+h1=ch+min h1 2:=by
    obtain ⟨y,hy⟩:=u1q.mp hp;obtain ⟨ym,hym⟩:=u1q.mp ((p1 p).1.trans hp)
    exact⟨ym,hym,e y hy▸((p1 p).2 y ym hy hym).2.1⟩
   have hb:(if rev then k9 (d1,k1)else kR (d1,k1)).1.2.1.1+h1=ch+min h1 2:=by
    cases rev<;>simp only[Bool.false_eq_true,ite_false,ite_true]at ir ⊢
    · unfold kR at ir ⊢;dsimp only at ir ⊢;by_cases z:k1=0
      · subst z;simp only[ite_true]at ir ⊢;exact sb ir
      · obtain ⟨g1,g2⟩:=w1.resolve_left z
        rcases pb ⟨k1-1,g1⟩ g2
         (fun _ h=>by simp only[z,ite_false,dif_pos g1,h]at ir;exact congrArg (·.1.2.1.1) ir)
         with⟨_,hym,eq⟩;simpa[z,g1,hym]using eq
    · unfold k9 at ir ⊢;dsimp only at ir ⊢;rw[(n1 k1).1]
      cases g:kv c1 k1 with
      | some p =>
       rcases pb p ((kB c1).2.2 _ _ g).2.1
        (fun _ h=>by simp only[g,h]at ir;exact congrArg (·.1.2.1.1) ir)with⟨_,hym,eq⟩
       simpa[hym]using eq
      | none=>rw[g]at ir;exact sb ir
   have:=sh.2;dsimp only[lo]at t;unfold zG;dsimp only[d1,h1]at hb ⊢
   set bh:=(if rev then k9 (WS M (WT c1 k1 d0),k1)
    else kR (WS M (WT c1 k1 d0),k1)).1.2.1.1
   rw[Zo];split_ifs<;>dsimp<;>omega
end
private def kA (β : ℕ) {A : ℕ} {S : ℕ} (tp : Fin (S + 1) → Fin A):ℕ→ℕ
 | 0=>0
 | h+1=>kA β tp h*2^β+if hh:h < S+1 then(tp ⟨h,hh⟩).1 else 0
private def kw (β : ℕ) {A : ℕ} {S : ℕ} (tp : Fin (S + 1) → Fin A) (h : ℕ):ℕ :=
 if hh:h < S+1 then kw β tp (h+1)*2^β+(tp ⟨h,hh⟩).1 else 0
termination_by S+1-h
private lemma jM (β : ℕ) {A S : ℕ} (hA : A ≤ 2 ^ β) (tp : Fin (S + 1) → Fin A) :
  ∀ h,kA β tp h<2^(β*h)
 | 0=>by simp[kA]
 | h+1=>by
  have:(if g:h < S+1 then(tp ⟨h,g⟩).1 else 0)<2^β:=by
   split_ifs with g<;>[exact(tp ⟨h,g⟩).2.trans_le hA;positivity]
  have:=mul_le_mul_right (2^β) (jM β hA tp h)
  rw[mul_succ,pow_add,kA];linarith
private lemma J1 (β : ℕ) {A S : ℕ} (hA : A ≤ 2 ^ β) (tp : Fin (S + 1) → Fin A) (h : ℕ) :
  kw β tp h<2^(β*(S+1-h)):=by
 rw[kw];split_ifs with g
 · have:=mul_le_mul_right (2^β) (J1 β hA tp (h+1));have:=(tp ⟨h,g⟩).2.trans_le hA
   rw[show S+1-h=S+1-(h+1)+1 by omega,mul_succ,pow_add];linarith
 · positivity
termination_by S+1-h
private lemma ZE {β A S V k : ℕ} (hA : A ≤ 2 ^ β) (tp : Fin (S + 1) → Fin A)
  (hV : 2 ^ (β * (S + 1)) ≤ V) (hk : k ≤ S + 1):kA β tp k ≤ V :=
 (jM β hA tp k).le.trans ((pow_le_pow_right (by omega) (mul_le_mul_left β hk)).trans hV)
private lemma ZC {β A S V : ℕ} (hA : A ≤ 2 ^ β) (tp : Fin (S + 1) → Fin A)
  (hV : 2 ^ (β * (S + 1)) ≤ V) (k : ℕ):kw β tp k ≤ V :=
 (J1 β hA tp k).le.trans
  ((pow_le_pow_right (by omega) (mul_le_mul_left β (Nat.sub_le _ _))).trans hV)
private lemma jV {β A S h : ℕ} (hA : 0 < A) (tp : Fin (S + 1) → Fin A) (k : ℕ) (o : Fin 5)
  (hk : k ≤ S) (e1 : 1 ≤ k ↔ 2 ≤ h + o.1) (e2 : 1 ≤ k → k - 1 = h + o.1 - 2) :
  kA β tp k=kA β tp (k-1)*2^β+(WU hA tp h o).1:=by
 cases k<;>dsimp[kA,WU]
 · rw[dif_neg (by omega)];simp
 · rw[dif_pos (by omega),dif_pos (by omega)]
   exact congrArg (fun i=>_+(tp i).1) (Fin.ext (e2 (by omega)))
private lemma ZD {β A S h : ℕ} (hA : 0 < A) (tp : Fin (S + 1) → Fin A) (k : ℕ) (o : Fin 5)
  (e : h + o.1 = k + 2):kw β tp k=kw β tp (k+1)*2^β+(WU hA tp h o).1:=by
 rw[kw];dsimp[WU];by_cases g:k < S+1
 · rw[dif_pos g,dif_pos (by omega)]
   exact congrArg (fun i=>_+(tp i).1) (Fin.ext (by dsimp;omega))
 · rw[dif_neg g,dif_neg (by omega),kw,dif_neg (by omega)];simp
private lemma QA {a b q : ℕ} (h : b < q):(a*q+b)%q=b∧(a*q+b)/q=a :=
 ⟨by rw[mul_comm,mul_add_mod,mod_eq_of_lt h],
  by rw[mul_comm,mul_add_div (by omega),div_eq_zero_iff.mpr (Or.inr h),add_zero]⟩
private def kX (β : ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>kX β ((n+1)/2)*2^β+(if(n+1)%2=1 then 2 else 1)
termination_by n=>n
private lemma wy (β n : ℕ) (hn : 1 ≤ n) :
  kX β n=kX β (n/2)*2^β+(if n%2=1 then 2 else 1):=by
 obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩;rw[kX]
private lemma KR (M : TuringMachine) (β S n : ℕ) (hn : n < 2 ^ S) :
  kw β (fun i:Fin (S+1)=>tmInitTape M n i.1) 0=kX β n*2^β+3:=by
 have f d p (hd:d=S-p) (hp:p ≤ S) (hl:n/2^p<2^d) :
   kw β (fun i:Fin (S+1)=>tmInitTape M n i.1) (p+1)=kX β (n/2^p):=by
  induction d generalizing p with
  | zero =>
   simp only[pow_zero,Nat.lt_one_iff]at hl;rw[kw,dif_neg (by omega),hl,kX]
  | succ d ih =>
   rw[kw,dif_pos (by omega),ih (p+1) (by omega) (by omega)
    (by rw[pow_succ,←div_div_eq_div_mul];rw[pow_succ]at hl;omega),
    pow_succ,←div_div_eq_div_mul,
    show (tmInitTape M n (p+1)).1=if n<2^p then 0 else if n.testBit p then 2 else 1 by
     dsimp[tmInitTape];split_ifs<;>rfl]
   by_cases h0:n<2^p
   · simp[h0,div_eq_zero_iff.mpr (Or.inr h0),kX]
   · rw[if_neg h0,wy β _ (div_pos (Nat.le_of_not_lt h0) (by positivity)),
      testBit_eq_decide_div_mod_eq];split_ifs<;>simp_all
 rw[kw,dif_pos (zero_lt_succ S),f S 0 rfl zero_le (by simpa using hn)];simp[tmInitTape]
private abbrev tW (p : ℕ):Fin (10+p):=⟨1,by omega⟩
private abbrev tJ (p : ℕ):Fin (10+p):=⟨2,by omega⟩
private abbrev tB (p : ℕ):Fin (10+p):=⟨3,by omega⟩
private abbrev Kz (p : ℕ):Fin (10+p):=⟨4,by omega⟩
private abbrev KM (p : ℕ):Fin (10+p):=⟨5,by omega⟩
private abbrev tL (p : ℕ):Fin (10+p):=⟨6,by omega⟩
private abbrev tR (p : ℕ):Fin (10+p):=⟨7,by omega⟩
private abbrev tN (p : ℕ):Fin (10+p):=⟨8,by omega⟩
private abbrev KW (p : ℕ):Fin (10+p):=⟨9,by omega⟩
private abbrev za (p : ℕ) (i : Fin p):Fin (10+p):=⟨10+i.1,by omega⟩
private lemma Ki {a b : ℕ} (h : Nat.ble a b = true := by rfl) : a ≤ b:=Nat.le_of_ble_eq_true h
private lemma w4 {a b : ℕ} (h : (a == b) = false := by rfl) : a ≠ b:=ne_of_beq_false h
private lemma Q9 {p : ℕ} {a b c : Fin (10 + p)} (h1 : Nat.ble 2 a.1 = true := by rfl)
  (h2 : Nat.ble 2 b.1 = true := by rfl) (h3 : Nat.ble 2 c.1 = true := by rfl)
  (e1 : (a.1 == b.1) = false := by rfl) (e2 : (a.1 == c.1) = false := by rfl)
  (e3 : (b.1 == c.1) = false := by rfl) :
  2 ≤ a.1 ∧ 2 ≤ b.1 ∧ 2 ≤ c.1 ∧ a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 :=
 ⟨Ki h1,Ki h2,Ki h3,w4 e1,w4 e2,w4 e3⟩
private lemma uN {p : ℕ} (i j : ℕ) (h : (i == j) = false := by rfl) {g : i < 10 + p}
  {k : j < 10 + p} {u : Fin (10 + p) → ℕ} {v : ℕ} : update u ⟨j, k⟩ v ⟨i, g⟩ = u ⟨i, g⟩ :=
 update_of_ne (Fin.ne_of_val_ne (w4 h)) v u
private def kF {p : ℕ} (u : Fin (10 + p) → ℕ) (a b c d : ℕ):Fin (10+p)→ℕ :=
 update (update (update (update u (Kz p) a) (KM p) b) (tL p) c) (tR p) d
private def wL (p β : ℕ) {M : TuringMachine} {S : ℕ} (c : kq M S)
  (u : Fin (10 + p) → ℕ):Prop :=
 u (Kz p)=c.2.1.1∧u (KM p)=S-c.2.1.1∧u (tL p)=kA β c.2.2 c.2.1.1 ∧
  u (tR p)=kw β c.2.2 c.2.1.1∧u (KW p)=0
section
variable {p β S V W a b d e h l r k : ℕ} {M : TuringMachine}
  {c : Fin (M.numStates + 2) × Fin (S + 1) × (Fin (S + 1) → Fin (M.numSyms + 4))}
  {u : Fin (10 + p) → ℕ}
private def zv (M : u1z) (β S V W : ℕ):Prop :=
 M.numSyms+4≤2^β∧V ≤ W∧S ≤ W∧2^(β*(S+1))≤V
private lemma zz {P : Fin (10 + p) → Prop} (h4 : P (Kz p)) (h5 : P (KM p)) (h6 : P (tL p))
  (h7 : P (tR p)) (ho : ∀ j, j ≠ Kz p → j ≠ KM p → j ≠ tL p → j ≠ tR p → P j)
  (j : Fin (10 + p)):P j:=by
 by_cases x:j=Kz p;· exact x▸h4
 by_cases y:j=KM p;· exact y▸h5
 by_cases z:j=tL p;· exact z▸h6
 by_cases w:j=tR p;· exact w▸h7
 exact ho j x y z w
private lemma qX (a b d e : ℕ) (u : Fin (10 + p) → ℕ) :
  kF u a b d e (Kz p)=a∧kF u a b d e (KM p)=b ∧
  kF u a b d e (tL p)=d∧kF u a b d e (tR p)=e ∧
  kF u a b d e (KW p)=u (KW p) :=
 ⟨by simp only[kF,uN 4 7,uN 4 6,uN 4 5,update_self],
  by simp only[kF,uN 5 7,uN 5 6,update_self],
  by simp only[kF,uN 6 7,update_self],update_self ..,
  by simp only[kF,uN 9 7,uN 9 6,uN 9 5,uN 9 4]⟩
private lemma ZA (hu : wL p β c u) :
  kF u c.2.1.1 (S-c.2.1.1) (kA β c.2.2 c.2.1.1) (kw β c.2.2 c.2.1.1)=u :=
 funext (by
  rcases qX c.2.1.1 (S-c.2.1.1) (kA β c.2.2 c.2.1.1) (kw β c.2.2 c.2.1.1) u with
   ⟨x,y,z,w,_⟩
  exact zz (x.trans hu.1.symm) (y.trans hu.2.1.symm) (z.trans hu.2.2.1.symm)
   (w.trans hu.2.2.2.1.symm) fun _ a b d e=>by
   simp only[kF,update_of_ne a,update_of_ne b,update_of_ne d,update_of_ne e])
private lemma J2 (c : kq M S) (hs : u (KW p) = 0) :
  wL p β c (kF u c.2.1.1 (S-c.2.1.1) (kA β c.2.2 c.2.1.1) (kw β c.2.2 c.2.1.1)) :=
 let ⟨x,y,z,w,q⟩:=qX c.2.1.1 (S-c.2.1.1) (kA β c.2.2 c.2.1.1)
  (kw β c.2.2 c.2.1.1) u;⟨x,y,z,w,q.trans hs⟩
private lemma jS (hu : wL p β c u):wL p β c (update u (tN p) k) :=
 ⟨(uN 4 8).trans hu.1,(uN 5 8).trans hu.2.1,(uN 6 8).trans hu.2.2.1,
  (uN 7 8).trans hu.2.2.2.1,(uN 9 8).trans hu.2.2.2.2⟩
private lemma u0x {x y z w : ℕ} (u : Fin (10 + p) → ℕ) :
  kF (update (kF u a b d e) (tN p) k) x y z w=update (kF u x y z w) (tN p) k :=
 funext (by
  rcases qX x y z w (update (kF u a b d e) (tN p) k) with ⟨a1,a2,a3,a4,_⟩
  rcases qX x y z w u with ⟨b1,b2,b3,b4,_⟩
  exact zz (a1.trans (b1.symm.trans (uN 4 8).symm)) (a2.trans (b2.symm.trans (uN 5 8).symm))
   (a3.trans (b3.symm.trans (uN 6 8).symm)) (a4.trans (b4.symm.trans (uN 7 8).symm))
   fun j f g q s=>by
    simp only[kF,update_of_ne f,update_of_ne g,update_of_ne q,update_of_ne s]
    by_cases m:j=tN p;· simp only[m,update_self]
    simp only[update_of_ne m,update_of_ne f,update_of_ne g,update_of_ne q,update_of_ne s])
private def zJ (β A : ℕ) (hA : 0 < A) (x : Fin (2 ^ (2 * β)) × Fin (2 ^ (3 * β))) :
  Fin 5→Fin A :=
 let q:=2^β;let f n:Fin A:=if h:n%q < A then⟨n%q,h⟩else⟨0,hA⟩
 fun i=>if i.1=0 then f (x.1.1/q)else if i.1=1 then f x.1.1 else
  if i.1=2 then f x.2.1 else if i.1=3 then f (x.2.1/q)else f (x.2.1/q/q)
private def qq (β A : ℕ) (c : Fin 5 → Fin A):Fin (2^(2*β))×Fin (2^(3*β)) :=
 (⟨((c 0).1*2^β+(c 1).1)%2^(2*β),mod_lt _ (by positivity)⟩,
  ⟨(((c 4).1*2^β+(c 3).1)*2^β+(c 2).1)%2^(3*β),mod_lt _ (by positivity)⟩)
private lemma Zt (hA : M.numSyms + 4 ≤ 2 ^ β) (g : Fin 5 → Fin (M.numSyms + 4)) :
  let z:=qq β (M.numSyms+4) g;let q:=2^β
  z.1.1=(g 0).1*q+(g 1).1∧z.2.1=((g 4).1*q+(g 3).1)*q+(g 2).1 ∧
  zJ β (M.numSyms+4) (by omega) z=g:=by
 have f i:(g i).1<2^β:=(g i).2.trans_le hA;have vm i:(g i).1%2^β=(g i).1:=mod_eq_of_lt (f i)
 have el:(qq β _ g).1.1=(g 0).1*2^β+(g 1).1 :=
  mod_eq_of_lt (by
   have h0:=Nat.mul_le_mul_right (2 ^ β) (f 0)
   rw[Nat.add_one_mul] at h0;rw[two_mul,pow_add];omega)
 have er:(qq β _ g).2.1=((g 4).1*2^β+(g 3).1)*2^β+(g 2).1 :=
  mod_eq_of_lt (by
   rw[show 3*β=β+β+β by omega,pow_add,pow_add]
   have h4:=Nat.mul_le_mul_right (2 ^ β) (f 4);rw[Nat.add_one_mul] at h4
   have h2:=Nat.mul_le_mul_right (2 ^ β) (show (g 4).1 * 2 ^ β + (g 3).1 < 2 ^ β * 2 ^ β by omega)
   rw[Nat.add_one_mul] at h2;omega)
 rcases QA (a:=(g 0).1) (f 1)with⟨m1,d1⟩
 rcases QA (a:=(g 4).1*2^β+(g 3).1) (f 2)with⟨m2,d2⟩
 rcases QA (a:=(g 4).1) (f 3)with⟨m3,d3⟩;refine⟨el,er,funext fun i=>?_⟩
 fin_cases i<;>dsimp[zJ]<;>simp only[el,er,m1,d1,m2,d2,m3,d3,vm] <;>
  exact dif_pos (g _).2
private lemma jO (hA : M.numSyms + 4 ≤ 2 ^ β) (tp : Fin (S + 1) → Fin (M.numSyms + 4))
  (hh : h ≤ S) :
  let z:=qq β (M.numSyms+4) (WU (by omega) tp h)
  kA β tp h=kA β tp (h-2)*2^(2*β)+z.1.1 ∧
  kw β tp h=kw β tp (h+3)*2^(3*β)+z.2.1:=by
 rcases Zt hA (WU (by omega) tp h)with⟨el,er,_⟩
 exact⟨by rw[el,jV (h:=h) (by omega) tp h 1 hh (by dsimp;omega) fun _=>by dsimp;omega,
   jV (h:=h) (by omega) tp (h-1) 0 (by omega) (by dsimp;omega) fun _=>by dsimp;omega,
   Nat.sub_sub,two_mul,pow_add];ring,
  by rw[er,ZD (h:=h) (by omega) tp h 2 rfl,ZD (h:=h) (by omega) tp (h+1) 3 rfl,
   ZD (h:=h) (by omega) tp (h+2) 4 rfl,
   show 3*β=β+β+β by omega,pow_add,pow_add];ring⟩
private def J0 (M : u1z) (β : ℕ) (t : (Fin 3 × Fin 3) × Fin (2 ^ (2 * β)) × Fin (2 ^ (3 * β))) :
  qW M:=(t.1.1,t.1.2,zJ β (M.numSyms+4) (by omega) t.2)
private def jY (M : u1z) (β : ℕ) (w : qW M):=((w.1,w.2.1),qq β (M.numSyms+4) w.2.2)
private def jX (M : u1z) (β : ℕ) (w : qW M) :=
 let z:=qq β (M.numSyms+4) w.2.2;(((w.1,w.2.1),z.1),z.2)
private def jT (M : u1z) (β : ℕ)
  (t : ((Fin 3 × Fin 3) × Fin (2 ^ (2 * β))) × Fin (2 ^ (3 * β))):qW M :=
 (t.1.1.1,t.1.1.2,zJ β (M.numSyms+4) (by omega) (t.1.2,t.2))
private def u1A (p : ℕ) (M : u1z) (β : ℕ):k5 (10+p) Unit (qW M) :=
 k6 (zx (Kz p)) (k6 (wr fun _=>zx (KM p))
  (k6 (wr fun _=>k6 (Kk (2*β) (tL p)) (wr fun _=>Kk (3*β) (tR p)))
   (kM _ (J0 M β) (jY M β))))
private def zC (p : ℕ) (M : u1z) (β : ℕ):k5 (10+p) (qW M) Unit :=
 k6 (kM _ (jX M β) (jT M β))
  (k6 (Kh fun _=>K2 (3*β) (tR p) (KW p)) (k6 (Wo _)
   (k6 (Kh fun _=>K2 (2*β) (tL p) (KW p)) (k6 (Wo _)
    (k6 (Kh fun _=>zF (KM p)) (k6 (Wo _) (zF (Kz p))))))))
private abbrev QT (p : ℕ) (M : u1z) (β : ℕ):k5 (10+p) (kV M) (qV M) :=
 wr fun _=>u1A p M β
private lemma WI {i j : Fin (10 + p)} {x : ℕ} {f : Fin (10 + p) → ℕ} (e : i.1 ≠ j.1) :
  update f j x i=f i:=update_of_ne (qu e) ..
private lemma Zv (hA : M.numSyms + 4 ≤ 2 ^ β) (hu : wL p β c u) (kd : k ≤ kp M) :
  let h:=c.2.1.1;ki (by omega) (QT p M β) W (c.1,⟨k,lt_succ_of_le kd⟩) u (WT c k kd)
   (kF u (h-2) (S-h-2) (kA β c.2.2 (h-2)) (kw β c.2.2 (h+3)))
   0 (220*(β+1)):=by
 have hk:2≤10+p:=by omega
 rcases hu with⟨o0,i0,l0,r0,_⟩;have:=c.2.1.2
 let ch:=c.2.1.1;let g:=WU (by omega) c.2.2 ch;let z:=qq β (M.numSyms+4) g
 let lo:Fin 3:=⟨min ch 2,by omega⟩;let hi:Fin 3:=⟨min (S-ch) 2,by omega⟩
 rcases jO hA c.2.2 (h:=ch) (by omega)with⟨eL,eR⟩;have ce:=(Zt hA g).2.2
 rcases QA z.1.2 with⟨mL,dL⟩;rcases QA z.2.2 with⟨mR,dR⟩
 let u1:=update (update u (Kz p) (ch-2)) (KM p) (S-ch-2)
 have rL:u1 (tL p)=kA β c.2.2 (ch-2)*2^(2*β)+z.1.1:=by
  dsimp only[u1];rw[WI w4,WI w4,l0];exact eL
 have rR:update u1 (tL p) (kA β c.2.2 (ch-2)) (tR p)=kw β c.2.2 (ch+3)*2^(3*β)+z.2.1:=by
  dsimp only[u1];rw[WI w4,WI w4,WI w4,r0];exact eR
 have q:=((wd (W:=W) hk (2*β) (tL p) Ki u1).eq rfl rfl
   (Fin.ext (by dsimp only;rw[rL,mL])) (by rw[rL,dL])).seq
  (KI (fun _=>KY _ _) z.1 ((wd hk (3*β) (tR p) Ki _).eq
   rfl rfl (Fin.ext (by dsimp only;rw[rR,mR])) (by rw[rR,dR])))
 have tl:=(KI (fun _=>ky (KY _ _)) (lo,hi) q).seq
  ((wp (a:=((lo,hi),z.1,z.2)) (J0 M β) (jY M β)
   (Prod.ext rfl (congrArg (qq β _) ce))).eq rfl rfl
   (show _=(lo,hi,g)from Prod.ext rfl (Prod.ext rfl ce)) rfl)
 have hd:=((Zu (hk:=hk) (W:=W) (Kz p) Ki u).eq rfl rfl
   (show _=lo from Fin.ext (by dsimp only[lo];rw[o0])) (by rw[o0])).seq
  ((KI (fun _=>ky (ky (kQ _))) lo ((Zu (KM p) Ki _).eq rfl rfl
   (show _=hi from Fin.ext (by dsimp only[hi];rw[WI w4,i0]))
   (by rw[WI w4,i0]))).seq tl)
 have tb:1+(28+(1+28+(1+(16*(2*β+1)+(1+16*(3*β+1)))+1)))≤220*(β+1):=by omega
 exact(KI (fun _=>ky (ky (ky (kQ _))))
  ((c.1,⟨k,lt_succ_of_le kd⟩):kV M) hd).z tb
private lemma u0D {x y z w : ℕ} (u : Fin (10 + p) → ℕ) :
  update (update (update (update (kF u a b d e) (tR p) w) (tL p) z) (KM p) y) (Kz p) x =
   kF u x y z w :=
 funext (by
  rcases qX x y z w u with ⟨b1,b2,b3,b4,_⟩
  exact zz (by rw[update_self,b1]) (by rw[uN 5 4,update_self,b2])
   (by rw[uN 6 4,uN 6 5,update_self,b3]) (by rw[uN 7 4,uN 7 5,uN 7 6,update_self,b4])
   fun _ f g q s=>by
    simp only[kF,update_of_ne f,update_of_ne g,update_of_ne q,update_of_ne s])
private lemma ZB (hb : zv M β S V W) (hh : h ≤ S) (tp : Fin (S + 1) → Fin (M.numSyms + 4))
  (hs : u (KW p) = 0) (hL : l = kA β tp (h - 2)) (hR : r = kw β tp (h + 3)) :
  ki (by omega) (zC p M β) W
   (⟨min h 2,by omega⟩,⟨min (S-h) 2,by omega⟩,WU (by omega) tp h)
   (kF u (h-2) (S-h-2) l r) ()
   (kF u h (S-h) (kA β tp h) (kw β tp h)) 0 (740*(β+1)*(V+2)):=by
 have hk:2≤10+p:=by omega
 let n:Fin 3:=⟨min h 2,by omega⟩;let w:Fin 3:=⟨min (S-h) 2,by omega⟩
 rcases hb with⟨hA,vw,sw,hv⟩;let g:=WU (by omega) tp h
 let z:=qq β (M.numSyms+4) g;let v:=kF u (h-2) (S-h-2) l r
 rcases qX (h-2) (S-h-2) l r u with⟨o0,i0,l0,r0,t0⟩
 have h0:v (KW p)=0:=t0.trans hs;rcases jO hA tp hh with⟨eL,eR⟩
 have q:v (tR p)*2^(3*β)+z.2.1=kw β tp h:=by dsimp only[v];rw[r0,hR,←eR]
 have pR:=(KJ (W:=W) hk (3*β) (tR p) (KW p) Ki Ki (qu w4) z.2
  v h0 (by rw[q];exact(ZC hA tp hv h).trans vw)).eq rfl rfl rfl (by rw[q])
 let v1:=update v (tR p) (kw β tp h)
 have t:v1 (tL p)*2^(2*β)+z.1.1=kA β tp h:=by dsimp only[v1,v];rw[WI w4,l0,hL,←eL]
 have pL:=(KJ (W:=W) hk (2*β) (tL p) (KW p) Ki Ki (qu w4) z.1
  v1 (by dsimp only[v1];rw[WI w4,h0])
  (by rw[t];exact(ZE hA tp hv (by omega)).trans vw)).eq rfl rfl rfl (by rw[t])
 let v2:=update v1 (tL p) (kA β tp h)
 have tl:=(Ko n (Zx (hk:=hk) (W:=W) (KM p) Ki (S-h) v2
   (by dsimp only[v2,v1,v];rw[WI w4,WI w4,i0]) (by omega))).seq
  (Wi.seq (Zx (Kz p) Ki h _
   (by dsimp only[v2,v1];rw[WI w4,WI w4,WI w4];exact o0)
   (hh.trans sw)))
 have tb:1+(125*(3*β+1)*(kw β tp h+2)+(1+(125*(2*β+1)*(kA β tp h+2) +
   (1+(38+(1+38))))))≤740*(β+1)*(V+2):=by
  have:=ZC (β:=β) hA tp hv h;have:=ZE (β:=β) hA tp hv (k:=h) (by omega)
  have:=mul_le_mul_left (125*(3*β+1)) (show kw β tp h+2≤V+2 by omega)
  have:=mul_le_mul_left (125*(2*β+1)) (show kA β tp h+2≤V+2 by omega)
  have:=mul_le_mul (by omega:490≤115*β+490) (by omega:2≤V+2) (by omega) (by omega)
  rw[show 740*(β+1)=125*(3*β+1)+125*(2*β+1)+(115*β+490)by omega,add_mul,add_mul];omega
 exact(((wp (a:=(n,w,g)) (jX M β) (jT M β)
   (Prod.ext rfl (Prod.ext rfl (Zt hA g).2.2))).seq
  ((Ko ((n,w),z.1) pR).seq (Wi.seq ((Ko (n,w) pL).seq (Wi.seq tl))))).z
  (by rw[q,t];exact tb)).eq rfl rfl rfl (u0D u)
private def QU (p β : ℕ) (sh : Fin 3):k5 (10+p) Unit Unit :=
 if sh.1=0 then k6 (KN (Kz p)) (k6 (ku (.inc (KM p)))
  (k6 (Kk β (tL p)) (K2 β (tR p) (KW p))))
 else if sh.1=1 then ku .nop
 else k6 (ku (.inc (Kz p))) (k6 (KN (KM p))
  (k6 (Kk β (tR p)) (K2 β (tL p) (KW p))))
private lemma u0b (hb : zv M β S V W) (sh : Fin 3) (hh : h ≤ S) (a1 : 1 ≤ h + sh.1)
  (a2 : h + sh.1 ≤ S + 1) (tp : Fin (S + 1) → Fin (M.numSyms + 4)) (hs : u (KW p) = 0) :
  let h1:=h+sh.1-1
  ki (by omega) (QU p β sh) W () (kF u h (S-h) (kA β tp h) (kw β tp h)) ()
   (kF u h1 (S-h1) (kA β tp h1) (kw β tp h1)) 0 (140*(β+1)*(V+2)):=by
 rcases hb with⟨hA,vw,sw,hv⟩;have k:2≤10+p:=by omega
 have:=sh.2;unfold QU
 let w:=kF u h (S-h) (kA β tp h) (kw β tp h)
 rcases (qX h (S-h) (kA β tp h) (kw β tp h) u :
  w _=_∧w _=_∧w _=_∧w _=_∧w _=_)with⟨o0,i0,l0,r0,t0⟩
 have h0:w (KW p)=0:=t0.trans hs
 have st {A B:k5 (10+p) Unit Unit} (z:Bool) (h1:ℕ) (a:Fin (M.numSyms+4))
   (rA:ki k A W () w () (update w (Kz p) h1) 0 5)
   (rB:ki k B W () (update w (Kz p) h1) ()
    (update (update w (Kz p) h1) (KM p) (S-h1)) 0 5)
   (es:(if z then kw β tp h else kA β tp h) =
    (if z then kw β tp h1 else kA β tp h1)*2^β+a.1)
   (ed:(if z then kA β tp h else kw β tp h)*2^β+a.1 =
    if z then kA β tp h1 else kw β tp h1)
   (bd:(if z then kA β tp h1 else kw β tp h1)≤V) :
   ki k (k6 A (k6 B (k6 (Kk β (if z then tR p else tL p))
    (K2 β (if z then tL p else tR p) (KW p))))) W () w ()
    (kF u h1 (S-h1) (kA β tp h1) (kw β tp h1)) 0 (140*(β+1)*(V+2)):=by
  let v:=update (update w (Kz p) h1) (KM p) (S-h1)
  let f:=if z then tR p else tL p;let g:=if z then tL p else tR p
  let q:=if z then kw β tp h1 else kA β tp h1
  let y:=if z then kA β tp h1 else kw β tp h1
  have vs:v f=q*2^β+a.1:=by
   cases z<;>dsimp only[f,q,v,w]at es ⊢<;>simp only[ite_true,ite_false,Bool.false_eq_true]at es ⊢<;>
    [rw[uN 6 5,uN 6 4,l0];rw[uN 7 5,uN 7 4,r0]]<;>exact es
  have n:update v f q g*2^β+a.1=y:=by
   cases z<;>dsimp only[f,g,y,v,w]at ed ⊢<;>
    simp only[ite_true,ite_false,Bool.false_eq_true]at ed ⊢<;>
    [rw[uN 7 6,uN 7 5,uN 7 4,r0];rw[uN 6 7,uN 6 5,uN 6 4,l0]]<;>exact ed
  have ha:=a.2.trans_le hA;rcases vs▸QA ha with⟨em,eq⟩
  exact((rA.seq (rB.seq ((((wd k β f (by cases z<;>exact Ki) v).eq rfl rfl
    (Fin.ext em) (by rw[eq])).seq (KJ k β g (KW p) (by cases z<;>exact Ki)
    Ki (by cases z<;>exact qu w4) ⟨a.1,ha⟩ _
    (by cases z<;>dsimp only[f,v]<;>[(rw[if_neg nofun,uN 9 6,uN 9 5,uN 9 4];exact h0);
      (rw[if_pos rfl,uN 9 7,uN 9 5,uN 9 4];exact h0)])
    (by rw[n];exact bd.trans vw))).eq rfl rfl rfl (by rw[n])))).z (by
   dsimp only;rw[n];have q1:=Nat.mul_le_mul_left (125*(β+1)) (show y+2≤V+2 by omega)
   have q2:=Nat.mul_le_mul_left (β+1) (show 2≤V+2 by omega)
   simp only[Nat.mul_assoc,Nat.mul_comm (β+1) 2] at q1 q2 ⊢;omega)).eq rfl rfl rfl
   (by
    rcases qX h1 (S-h1) (kA β tp h1) (kw β tp h1) u with⟨b4,b5,b6,b7,_⟩
    cases z<;>dsimp only[f,g,q,y,v]<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>
     exact funext (zz
      (by first|(rw[uN 4 7,uN 4 6,uN 4 5,update_self,b4])|(rw[uN 4 6,uN 4 7,uN 4 5,update_self,b4]))
      (by first|(rw[uN 5 7,uN 5 6,update_self,b5])|(rw[uN 5 6,uN 5 7,update_self,b5]))
      (by first|(rw[uN 6 7,update_self,b6])|(rw[update_self,b6]))
      (by first|(rw[update_self,b7])|(rw[uN 7 6,update_self,b7]))
      fun _ a b c d=>by
       simp only[w,kF,update_of_ne a,update_of_ne b,update_of_ne c,update_of_ne d]))
 rcases (by omega:sh.1=0∨sh.1=1∨sh.1=2)with e|e|e
 · rw[if_pos e];simp only[e,add_zero]
   exact st false (h-1) (tp ⟨h-1,by omega⟩)
    ((Kj k _ Ki w (by rw[show w (Kz p)=h from o0];omega)).eq rfl rfl rfl
     (by rw[show w (Kz p)=h from o0]))
    ((K5 k _ Ki _ (by rw[uN 5 4];rw[show w (KM p)=S-h from i0];omega)).eq rfl rfl rfl
     (by rw[uN 5 4,show w (KM p)=S-h from i0,show S-h+1=S-(h-1)by omega]))
    (by simp only[Bool.false_eq_true,ite_false];conv_lhs=>rw[show h=h-1+1 by omega,kA,
      dif_pos (by omega)])
    (by simp only[Bool.false_eq_true,ite_false];conv_rhs=>rw[kw,dif_pos (by omega),
      show h-1+1=h by omega])
    (ZC (β:=β) hA tp hv _)
 · rw[if_neg (by omega),if_pos e];simp only[e,add_tsub_cancel_right]
   exact (KO k w).z (Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)))
 · rw[if_neg (by omega),if_neg (by omega)];simp only[e,show h+2-1=h+1 by omega]
   exact st true (h+1) (tp ⟨h,by omega⟩)
    ((K5 k _ Ki w (by rw[show w (Kz p)=h from o0];omega)).eq rfl rfl rfl
     (by rw[show w (Kz p)=h from o0]))
    ((Kj k _ Ki _ (by rw[uN 5 4];rw[show w (KM p)=S-h from i0];omega)).eq rfl rfl rfl
     (by rw[uN 5 4,show w (KM p)=S-h from i0,show S-h-1=S-(h+1)by omega]))
    (by simp only[ite_true];conv_lhs=>rw[kw,dif_pos (by omega)])
    (by simp only[ite_true];conv_rhs=>rw[kA,dif_pos (by omega)])
    (ZE (β:=β) hA tp hv (by omega))
private def ww (p : ℕ) (M : u1z) (β : ℕ) (rev : Bool):k5 (10+p) (kV M) (kV M) :=
 k6 (QT p M β) (k6 (kM _ (QX M rev) (zD M rev))
  (k6 (Kh fun _=>zC p M β) (k6 (kM _ (fun t=>(t.1.2,t.1.1)) fun t=>((t.2,t.1),()))
   (k6 (wr fun t=>QU p β t.1) (k6 (Wo _) (k6 (Kh fun _=>QT p M β)
    (k6 (kM _ snd fun w=>(zG M rev w,w)) (k6 (Kh fun _=>zC p M β) (Wo _)))))))))
private lemma u0g (hb : zv M β S V W) (rev : Bool) (hv : K9 (c, k)) (kd : k ≤ kp M)
  (ha : if rev then ∃ s, K9 s ∧ ¬(k2 s.1 = s.1 ∧ kv s.1 s.2 = none) ∧
    k9 s = (c, k) else ¬(k2 c = c ∧ kv c k = none)) (hu : wL p β c u) :
  let s:=if rev then kR (c,k)else k9 (c,k)
  ∃ ks:s.2≤kp M,ki (by omega) (ww p M β rev) W
   (c.1,⟨k,lt_succ_of_le kd⟩) u (s.1.1,⟨s.2,lt_succ_of_le ks⟩)
   (kF u s.1.2.1.1 (S-s.1.2.1.1) (kA β s.1.2.2 s.1.2.1.1) (kw β s.1.2.2 s.1.2.1.1))
   0 (3200*(β+1)*(V+2)):=by
 rcases u0P rev c k hv kd ha with⟨ks,ei,q1,a1,a2,eh,ew,eo,ep⟩
 set s:=if rev then kR (c,k)else k9 (c,k);set ch:=c.2.1.1;have:=c.2.1.2
 have pL m (hm:m ≤ ch-2):kA β c.2.2 m=kA β s.1.2.2 m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw[kA,kA,dif_pos (by omega),dif_pos (by omega),ih (by omega),
    eo ⟨m,by omega⟩ (Or.inl (by dsimp;omega))]
 have pR d r (hd:S+1-r ≤ d) (hr:ch+2<r):kw β c.2.2 r=kw β s.1.2.2 r:=by
  induction d generalizing r with
  | zero=>rw[kw,dif_neg (by omega),kw,dif_neg (by omega)]
  | succ d ih =>
   by_cases g:r < S+1
   · rw[kw,dif_pos g,eq_comm,kw,dif_pos g,ih _ (by omega) (by omega),
      eo ⟨r,g⟩ (Or.inr (by dsimp;omega))]
   · rw[kw,dif_neg g,kw,dif_neg g]
 have a0:=J2 (β:=β) s.1 hu.2.2.2.2;have p1:=(Zv (W:=W) hb.1 a0 ks).eq q1.symm rfl rfl rfl
 have p2:=(ZB hb (by have:=s.1.2.1.2;omega) s.1.2.2 a0.2.2.2.2 rfl rfl).eq rfl rfl rfl
  (ZA a0)
 have r2:=(ZB hb (by omega) s.1.2.2 hu.2.2.2.2 (pL _ le_rfl)
  (pR (S+1) _ (by omega) (by omega))).eq ew.symm rfl rfl rfl
 have r3:=(u0b hb _ (by omega) a1 a2 s.1.2.2 hu.2.2.2.2).eq rfl rfl rfl (by rw[←eh])
 have hc (t:Fin 3×kV M):(QU p β t.1).Clean:=by
  unfold QU;split_ifs<;>[exact ky (Kl _);exact kD _;exact ky (kD _)]
 exact⟨ks,(((Zv hb.1 hu kd).seq ((wp (QX M rev) (zD M rev) ei).seq
  ((Ko _ r2).seq ((wp (fun t:(kV M×Fin 3)×Unit=>(t.1.2,t.1.1))
   (fun t=>((t.2,t.1),())) rfl).seq ((KI hc _ r3).seq (Wi.seq
  ((Ko _ p1).seq ((wp snd (fun w=>(zG M rev w,w)) (Prod.ext ep rfl)).seq
  ((Ko _ p2).seq Wi))))))))).z (by
   have:β+1≤(β+1)*(V+2):=Nat.le_mul_of_pos_right _ (by omega)
   rw[mul_assoc 740,mul_assoc 140,mul_assoc 3200];omega))⟩
private def wX (p : ℕ) (M : u1z) (β : ℕ) (un : Bool) :
  k5 (10+p) (match un with | true=>Bool×kV M | false=>kV M)
   (match un with | true=>kV M | false=>Bool×kV M) :=
 let uk:=k6 (Kh fun _=>zC p M β) (Wo _)
 match un with
 | true=>k6 (Kh fun _:Bool=>QT p M β) (k6 (kM _ snd fun w=>(Qa M w,w)) uk)
 | false=>k6 (QT p M β) (k6 (kM _ (fun w=>(Qa M w,w)) snd) (Kh fun _=>uk))
private lemma jZ {P : Prop} [Decidable P] {F : k5 (10 + p) (kV M) (kV M)}
  (hF : F.Clean) {q qT qF : kV M} {u uT uF : Fin (10 + p) → ℕ} {hi : ℕ} (hhi : 1 ≤ hi)
  (hT : P → q = qT ∧ u = uT) (hN : ¬P → ki (by omega) F W q u qF uF 0 hi) :
  ki (by omega) (Kh fun z:Bool=>if z then kM _ id id else F) W (decide P,q) u
   (decide P,if decide P then qT else qF) (if decide P then uT else uF) 0 hi:=by
 by_cases e:P
 · rcases hT e with⟨rfl,rfl⟩;simpa[e]using(Wd hF u0R).z hhi
 · simpa[e]using wW (kN _ _ _) (hN e)
end
private def wT (p : ℕ) (M : TuringMachine) (β : ℕ) (rev : Bool) :
  k5 (10+p) (match rev with | true=>kV M | false=>Unit)
   (match rev with | true=>Unit | false=>kV M) :=
 let q0:kV M:=(⟨0,by omega⟩,⟨0,by omega⟩)
 match rev with
 | true=>Ku (k6 (kM _ (elim (true,·) (false,·))
   fun t=>if t.1 then inl t.2 else inr t.2)
  (k6 (wX p M β true) (k6 (wr fun _=>kY (.isZero (tN p)))
   (k6 (kM _ swap swap) (k6 (Kh fun z:Bool=>if z then kM _ id id else
     k6 (wr fun _=>KN (tN p)) (k6 (Wo _) (ww p M β true)))
    (kM _ (fun t:Bool×kV M=>if t.1 then inr ()else inl t.2)
     (elim (false,·) fun _=>(true,q0))))))))
 | false=>Ku (k6 (kM _ (elim (fun _=>(q0,true)) (·,false))
   fun t=>if t.2 then inl ()else inr t.1)
  (k6 (Kh fun _=>K1 (tN p)) (k6 (Wo _) (k6 (wX p M β false)
   (k6 (Kh fun z:Bool=>if z then kM _ id id else
     k6 (wr fun _=>ku (.inc (tN p))) (k6 (Wo _) (ww p M β false)))
    (kM _ (fun t:Bool×kV M=>if t.1 then inr t.2 else inl t.2) (elim (false,·) (true,·))))))))
private lemma WY (p : ℕ) (M : TuringMachine) (β : ℕ) (hAβ : M.numSyms + 4 ≤ 2 ^ β)
  (rev : Bool) {S V N W : ℕ} (hVW : V ≤ W) (hSW : S ≤ W) (hV : 2 ^ (β * (S + 1)) ≤ V)
  (hN1 : 1 ≤ N) (hNW : N ≤ W) {cI cH : kq M S} {u0 : Fin (10 + p) → ℕ}
  (hreach : ((k9)^[N]) (cI, 0) = (cH, kH cH))
  (hav : ∀ t < N, ¬((((k9)^[t]) (cI, 0)).1.1.1 = 1 ∧
   kv (((k9)^[t]) (cI, 0)).1 (((k9)^[t]) (cI, 0)).2 = none))
  (hI0 : cI.1.1 = 0) (hH1 : cH.1.1 = 1) (hN0 : u0 (tN p) = 0) (hu0 : wL p β cI u0) :
  let qH:kV M:=(cH.1,⟨kH cH,lt_succ_of_le (kB cH).2.1.2⟩)
  let uH:=update (kF u0 cH.2.1.1 (S-cH.2.1.1) (kA β cH.2.2 cH.2.1.1)
   (kw β cH.2.2 cH.2.1.1)) (tN p) N
  ki (by omega) (wT p M β rev) W (match rev with | true=>qH | false=>())
   (if rev then uH else u0) (match rev with | true=>() | false=>qH)
   (if rev then u0 else uH) 0 (4260*(N+1)*(β+1)*(V+2)):=by
 have hk:2≤10+p:=by omega
 have hb:zv M β S V W:=⟨hAβ,hVW,hSW,hV⟩
 let B:=(β+1)*(V+2);have B1:1≤B:=Nat.mul_pos (by omega) (by omega)
 let s m:=((k9)^[m]) (cI,0)
 have l m (hm:m < N):¬(k2 (s m).1=(s m).1∧kv (s m).1 (s m).2=none) :=
  fun ⟨a,b⟩=>hav m hm ⟨by
   have fx d:((k9)^[d]) (s m)=s m:=by
    induction d with | zero=>rfl|succ _ ih=>simp[iterate_succ_apply',ih,k9,a,b]
   have e:s m=(cH,kH cH):=by rw[←fx (N-m),←iterate_add_apply,sub_add_cancel hm.le,hreach]
   rw[congrArg (·.1.1.1) e,hH1],b⟩
 have j m (hm:m ≤ N):K9 (s m):=by
  induction m with
  | zero=>exact Or.inl rfl
  | succ m ih =>
   dsimp only[s];rw[iterate_succ_apply']
   exact(Ke (s m) (ih (by omega)) (l m (by omega))).1
 have h m (hm:m ≤ N):(s m).2≤kp M:=by rcases j m hm with g|⟨g,_⟩<;>omega
 let z0:kV M:=(⟨0,by omega⟩,⟨0,by omega⟩)
 let f m:kV M:=if g:m ≤ N then((s m).1.1,⟨(s m).2,lt_succ_of_le (h m g)⟩)else z0
 let k m:=let c:=(s m).1
  update (kF u0 c.2.1.1 (S-c.2.1.1) (kA β c.2.2 c.2.1.1) (kw β c.2.2 c.2.1.1)) (tN p) m
 have i m:wL p β (s m).1 (k m):=jS (J2 (s m).1 hu0.2.2.2.2)
 have hl (un b:Bool) (m:ℕ) (g:m ≤ N) (eb:decide (m=N)=b) :
   ki hk (wX p M β un) W (match un with | true=>(b,f m) | false=>f m) (k m)
    (match un with | true=>f m | false=>(b,f m)) (k m) 0 (980*B):=by
  have hi:Qa M (WT (s m).1 (s m).2 (h m g))=true ↔
    (s m).1.1.1=1∧kv (s m).1 (s m).2=none:=by
   dsimp only[Qa]
   rw[((QW (s m).1 (s m).1 (Zs (s m).1 (s m).2 (h m g)) (by omega) (by omega)).2.2.2.2 _).1]
   simp
  have he:Qa M (WT (s m).1 (s m).2 (h m g))=b:=eb▸by
   by_cases e:m=N
   · subst e;simpa using hi.mpr (by dsimp[s];rw[hreach];exact⟨hH1,(kB cH).2.1.1⟩)
   · simp only[e,decide_false,Bool.eq_false_iff];exact fun r=>hav m (by omega) (hi.mp r)
  have p1:=Zv (W:=W) hAβ (i m) (h m g)
  have uk:=(Ko (f m) ((ZB hb (by have:=(s m).1.2.1.2;omega) (s m).1.2.2
   (i m).2.2.2.2 rfl rfl).eq rfl rfl rfl (ZA (i m)))).seq Wi
  have:β+1≤B:=Nat.le_mul_of_pos_right _ (by omega);simp only[f,dif_pos g]at uk ⊢;cases un
  · exact((p1.seq ((wp (fun w:qV M=>(Qa M w,w)) snd rfl).seq (Ko _ uk))).z
     (by rw[mul_assoc 740];omega)).eq rfl rfl (Prod.ext he rfl) rfl
  · exact((Ko b p1).seq ((wp snd (fun w=>(Qa M w,w)) (Prod.ext he rfl)).seq uk)).z
     (by rw[mul_assoc 740];omega)
 have e0:f 0=z0:=by simp only[f,zero_le,dif_pos];exact Prod.ext (Fin.ext hI0) rfl
 have eH:f N=(cH.1,⟨kH cH,lt_succ_of_le (kB cH).2.1.2⟩):=by
  simp only[f,dif_pos le_rfl]
  exact Prod.ext (congrArg (·.1.1) hreach) (Fin.ext (congrArg snd hreach))
 have u1:k 0=u0:=by simp[k,s,ZA hu0,WV hN0]
 have bd:N*(4220*B)+4220*B≤4260*(N+1)*(β+1)*(V+2):=by
  rw[mul_assoc (4260*(N+1)),←mul_assoc,←add_mul];exact mul_le_mul_right B (by omega)
 have r1 (rv:Bool) (m m':ℕ) (g:m ≤ N) (g':m' ≤ N)
   (es:(if rv then kR (s m)else k9 (s m))=s m')
   (ac:if rv then ∃ x,K9 x∧¬(k2 x.1=x.1∧kv x.1 x.2=none) ∧
    k9 x=s m else ¬(k2 (s m).1=(s m).1∧kv (s m).1 (s m).2=none)) :
   ki hk (ww p M β rv) W (f m) (update (k m) (tN p) m') (f m') (k m') 0 (3200*B):=by
  obtain ⟨_,st⟩:=u0g hb rv (j m g) (h m g) (by simpa using ac) (jS (i m))
  refine(st.z (by rw[mul_assoc])).eq (by simp only[f,dif_pos g];rfl) rfl ?_
   (by dsimp only[s,k]at es ⊢;simp only[Prod.mk.eta,update_idem,es];exact u0x u0)
  simp only[f,dif_pos g',Prod.mk.eta]
  exact Prod.ext (congrArg (·.1.1) es) (Fin.ext (congrArg snd es))
 have B1:1≤B:=Nat.mul_pos (by omega) (by omega)
 cases rev<;>simp only[wT,Bool.false_eq_true,ite_false,ite_true]
 · let y (t:ℕ):Unit⊕kV M:=if t=0 then inl ()else inr (f t)
   have v' t (v:t ≤ N) :=
    (((wp (hk:=hk) (W:=W) (a:=y t) (u:=k t) (elim (fun _=>(z0,true)) (·,false))
     (fun x=>if x.2 then inl ()else inr x.1) (by cases t<;>rfl)).eq rfl rfl
     (show _=(f t,decide (t=0))by cases t<;>[simp[y,e0];simp[y]]) rfl).seq
    ((Ko (f t) (K7 hk (tN p) _ (k t) (by simp[k]))).seq (Wi.seq
    ((hl false _ t v rfl).seq ((jZ (P:=t=N) (ky WD) (q:=f t) (qT:=f N)
     (qF:=f (t+1)) (u:=k t) (uT:=k N) (uF:=k (t+1)) (hi:=3210*B) (by omega)
     (fun e=>⟨e▸rfl,e▸rfl⟩) fun e=>((KI (fun _=>kD _) (f t)
      ((K5 hk (tN p) Ki (k t) (by simp[k];omega)).eq rfl rfl rfl
       (show _=update (k t) (tN p) (t+1)by simp[k]))).seq (Wi.seq
      (r1 false t (t+1) v (by omega) (iterate_succ_apply' k9 t _).symm
       (l t (by omega))))).z (by linarith only [B1])).seq
    ((wp (a:=(decide (t=N),if decide (t=N)then f N else f (t+1)))
     (fun x:Bool×kV M=>if x.1 then inr x.2 else inl x.2) (elim (false,·) (true,·))
     (by cases decide (t=N)<;>rfl)).eq rfl rfl
     (show _=if decide (t=N)then inr (f N)else inl (f (t+1))by cases decide (t=N)<;>rfl)
     rfl)))))).z (hi':=4220*B) (by linarith only[B1])
   exact((wu (ky (kN _ _ _)) N y k rfl
    (fun t g=>⟨_,if_neg (by omega),by simpa[g.ne]using v' t g.le⟩)
    (by simpa using v' N le_rfl)).z bd).eq rfl u1 eH (by dsimp[k,s];rw[hreach])
 · let n t:=k (N-t)
   let y (t:ℕ):kV M⊕kV M:=if t=0 then inl (f N)else inr (f (N-t))
   have v' t (v:t ≤ N) :=
    (((wp (hk:=hk) (W:=W) (a:=y t) (u:=n t) (elim (true,·) (false,·))
     (fun x=>if x.1 then inl x.2 else inr x.2) (by cases t<;>rfl)).eq rfl rfl
     (show _=(decide (t=0),f (N-t))by cases t<;>simp[y]) rfl).seq
    ((hl true (decide (t=0)) (N-t) (by omega)
     (by by_cases e:t=0<;>[simp[e];(simp[e];omega)])).seq
    ((KI (fun _=>kQ _) (f (N-t)) ((Ks hk (tN p) (n t)).eq rfl rfl
     (show _=decide (t=N)by by_cases e:t=N<;>[simp[n,k,e];(simp[n,k,e];omega)]) rfl)).seq
    (Zy.seq ((jZ (P:=t=N) (ky WD) (q:=f (N-t)) (qT:=f 0) (qF:=f (N-(t+1)))
     (u:=n t) (uT:=n N) (uF:=n (t+1)) (hi:=3210*B) (by omega)
     (fun e=>⟨by simp[e],e▸rfl⟩) fun e=>by
      have ef:k9 (s (N-(t+1)))=s (N-t):=by
       dsimp only[s];rw[←iterate_succ_apply' k9,show (N-(t+1)).succ=N-t by omega]
      exact((KI (fun _=>Kl _) (f (N-t)) ((Kj hk (tN p) Ki (n t)
       (by simp[n,k];omega)).eq rfl rfl rfl
       (congrArg _ (by simp[n,k];omega)))).seq (Wi.seq
       (r1 true (N-t) (N-(t+1)) (by omega) (by omega)
        (ef▸(Ke _ (j _ (by omega)) (l _ (by omega))).2)
        ⟨_,j _ (by omega),l _ (by omega),ef⟩))).z (by linarith only [B1])).seq
    (wp (a:=(decide (t=N),if decide (t=N)then f 0 else f (N-(t+1))))
     (fun x:Bool×kV M=>if x.1 then inr ()else inl x.2) (elim (false,·) fun _=>(true,z0))
     (by cases decide (t=N)<;>[rfl;exact Prod.ext rfl e0.symm]))))))).z
     (hi':=4220*B) (by linarith only[B1])
   exact((wu (ky (kN _ _ _)) N y n rfl
    (fun t g=>⟨_,if_neg (by omega),by simpa[g.ne]using v' t g.le⟩)
    (by simpa using v' N le_rfl)).z bd).eq eH (by dsimp[n,k,s];rw[hreach])
    rfl (by simpa[n]using u1)
end
section
open Function Finset Real
private abbrev W6 (p : ℕ) := Fin (10 + p) → ℕ
private abbrev q7 (p : ℕ) := k5 (10 + p) Unit Unit
private abbrev W4 {n m} := @Nat.mul_le_mul_left n m
private abbrev Wk {n m} := @Nat.mul_le_mul_right n m
private abbrev Q3 {a b c d} := @Nat.mul_le_mul a b c d
private abbrev WN {n m} := Nat.sub_add_cancel (n := n) (m := m)
private abbrev y1b {n} := @Nat.one_le_two_pow n
private abbrev qM {n} := @Nat.le_mul_of_pos_left n
private abbrev QK {m} := @Nat.le_mul_of_pos_right m
private abbrev y1a := @Bool.false_eq_true
private abbrev wz {K α β γ R S} := @ky K α β γ R S
private abbrev y1f {p} := KW p
private abbrev wA {p} := Kz p
private abbrev KF {p} := tB p
private abbrev Kt {p} := tJ p
private abbrev wZ {p} := tR p
private abbrev W5 {p} := tL p
private abbrev qg {p} := KM p
private lemma wi {K W a b : ℕ} {h : 2 ≤ K} {α γ : Type} {R : k5 K α γ} {x : α} {y : γ}
  {u v w : Fin K → ℕ} (r : ki h R W x u y v a b) (e : v = w) : ki h R W x u y w a b:=e ▸ r
private lemma wl {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
private lemma wh {p : ℕ} {i j : Fin (10 + p)} (h : i.1 ≠ j.1) : i ≠ j := Fin.ne_of_val_ne h
private lemma y0d {n : ℕ} {a b : Fin n} : a = b ↔ a.1 = b.1 := Fin.ext_iff
private lemma KK {α : Type} [DecidableEq α] {u : α → ℕ} {i : α} {v : ℕ} (h : u i = v) :
    update u i v = u:=h ▸ update_eq_self i u
private lemma KH {p : ℕ} (i j : ℕ) (h : i ≠ j := by exact w4) {g : i < 10 + p} {k : j < 10 + p}
  {u : W6 p} {a b : ℕ} : update (update u ⟨i,g⟩ a) ⟨j,k⟩ b = update (update u ⟨j,k⟩ b) ⟨i,g⟩ a
 :=update_comm (wh h) a b u
private def Qt {K : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (F : γ → k5 K Unit Unit) : k5 K γ γ :=
  k6 (wr F) (kM K Prod.fst (fun x=>(x,())))
private lemma Qq {K : ℕ} {hk : 2 ≤ K} {γ : Type} [Fintype γ] [DecidableEq γ]
    {F : γ → k5 K Unit Unit} (hc : ∀ g, (F g).Clean) {W lo hi : ℕ} (g : γ) {u v : Fin K → ℕ}
    (r : ki hk (F g) W () u () v lo hi) : ki hk (Qt F) W g u g v lo (hi + 2) :=
  ((KI hc g r).seq (kZ hk Prod.fst (fun x=>(x,())) (g,()) v rfl)).mono (by omega)
    (by omega)
private def zh (K : ℕ) : k5 K (Unit ⊕ Unit) Bool :=
  kM K (Sum.elim (fun _=>true) (fun _=>false)) (fun b=>if b then .inl () else .inr ())
private lemma Z6 {K W : ℕ} (hk : 2 ≤ K) (t : ℕ) (v : Fin K → ℕ) :
    ki hk (zh K) W (if t = 0 then .inl () else .inr ()) v (decide (t = 0)) v 0 1 :=
  (kZ hk _ _ _ v (by by_cases c : t = 0<;>simp[c])).eq rfl rfl
    (by by_cases c : t = 0<;>simp[c]) rfl
private def jd {K : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (R : k5 K Unit Unit) : k5 K
  γ γ:=k6 (kM K (fun x => (x, ())) Prod.fst) (k6 (Kh fun _ => R) (kM K Prod.fst (fun x
 =>(x,()))))
private lemma y0I {K : ℕ} {hk : 2 ≤ K} {γ : Type} [Fintype γ] [DecidableEq γ] {R : k5 K Unit
  Unit} {W hi : ℕ} (g : γ) {u v : Fin K → ℕ} (h : ki hk R W () u () v 0 hi) : ki hk (jd R) W
  g u g v 0 (hi + 2):=((kZ hk (fun x => (x, ())) Prod.fst g u rfl).seq ((Ko g h).seq
  (kZ hk Prod.fst (fun x=>(x,())) (g,()) v rfl))).z (by omega)
private lemma je {p W hi : ℕ} (s sc : Fin (10 + p)) (g : 2 ≤ s.1 ∧ 2 ≤ sc.1 ∧ s.1 ≠ sc.1) {B :
  q7 p} (N : ℕ) (hN : N ≤ W) (us : ℕ → W6 p) (hv : ∀ t ≤ N, us t s = N - t ∧
  us t sc = t) (hB : ∀ t < N, ki (by omega) B W () (update (update (us t) s (N - (t + 1))) sc (t +
  1)) () (us (t + 1)) 0 hi) : ki (by omega) (KP s sc B) W () (us 0) () (us N) 0 ((N + 1) * (hi
  + 18)):=(wH s (wz (Kl s)) N us (fun t ht => K7 (by omega) sc _ (us t) (by rw
  [(hv t ht).2])) (fun t ht=>by rw[(hv t ht.le).1];omega) (by simp[(hv N le_rfl).1]) fun t ht
 =>(Kj (by omega) s g.1 (us t) (by rw[(hv t ht.le).1];omega)).seq ((K5 (by omega) sc
  g.2.1 _ (by rw[update_of_ne (wh g.2.2).symm,(hv t ht.le).2];omega)).seq ((hB t ht).eq rfl
  (by rw[update_of_ne (wh g.2.2).symm,(hv t ht.le).1,(hv t ht.le).2,show N - t - 1 = N - (t +
  1) by omega]) rfl rfl))).z (W4 _ (by omega))
private lemma j6 {p W : ℕ} (sub : Bool) (c : ℕ) (s d sc : Fin (10 + p)) (g : 2 ≤ s.1 ∧ 2 ≤ d.1 ∧
  2 ≤ sc.1 ∧ s.1 ≠ d.1 ∧ s.1 ≠ sc.1 ∧ d.1 ≠ sc.1) (u : W6 p) (h0 : u sc = 0) (hs : u s ≤
  W) (hb : if sub then c * u s ≤ u d else u d + c * u s ≤ W) : ki (by omega) (wU sub c s d
  sc) W () u () (update u d (if sub then u d - c * u s else u d + c * u s)) 0 ((u s + 1) * (5 * c +
  42)):=WZ (by omega) sub c s d sc g.1 g.2.1 g.2.2.1 (wh g.2.2.2.1)
  (wh g.2.2.2.2.1) (wh g.2.2.2.2.2) u h0 hs hb
private def wm (Z : ℕ) : List Bool → ℕ
  | [] => 0 | b :: bs => wm Z bs * 2 ^ Z + if b then 2 else 1
private def wQ : List Bool → ℕ
  | [] => 0 | b :: bs => 2 * wQ bs + if b then 1 else 0
private def wf : ℕ → List Bool
  | 0 => [] | n + 1 => decide ((n + 1) % 2 = 1) :: wf ((n + 1) / 2)
private lemma Z5 (Z : ℕ) (hZ : 2 ≤ Z) : ∀ l, wm Z l < 2 ^ (Z * l.length)
  | [] => by simp [wm]
  | b :: bs => by
    have:4 ≤ 2 ^ Z:=(by have:=wl hZ; omega)
    have h1:=Wk (2 ^ Z) (Nat.succ_le_of_lt (Z5 Z hZ bs))
    rw[Nat.succ_mul] at h1
    rw[wm,List.length_cons,Nat.mul_succ,pow_add];cases b<;>dsimp<;>omega
private lemma y0g (a b : List Bool) : wQ b ≤ wQ (a ++ b) := by
  induction a with | nil=>rfl | cons x _ ih=>cases x<;>simp[wQ]<;>omega
private lemma Wx (Z n : ℕ) : wm Z (wf n) = kX Z n ∧ wQ (wf n) = n ∧ (∀ k, n <
  2 ^ k → (wf n).length ≤ k) ∧ ∀ t < (wf n).length, 1 ≤ wQ ((wf n).drop t):=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m;· simp[wf,wm,wQ,kX]
    rcases ih ((m + 1) / 2) (Nat.div_lt_self (by omega) (by omega)) with ⟨e1,e2,e3,e4⟩
    have hv:wQ (wf (m + 1)) = m + 1:=by
      rw[wf,wQ,e2];rcases Nat.mod_two_eq_zero_or_one (m + 1) with g | g <;>
        [simp only[g,Nat.zero_ne_one,decide_false,y1a,ite_false];
         simp only[g,decide_true,ite_true]]<;>omega
    refine ⟨by rw [wf,wm,e1,wy Z (m + 1) (by omega)]
               rcases Nat.mod_two_eq_zero_or_one (m + 1) with g | g<;>simp[g],hv,
      fun k hk => by rcases k with _ | k; · simp at hk
                     rw[wf,List.length_cons]
                     exact Nat.succ_le_succ (e3 k (by rw[pow_succ'] at hk;omega)),
      fun t ht => by rcases t with _ | t; · rw [List.drop_zero,hv]; omega
                     rw[wf,List.drop_succ_cons]
                     exact e4 t (by rw[wf,List.length_cons] at ht;omega)⟩
private lemma zg (l : List Bool) {t : ℕ} (ht : t < l.length) : l.drop t = l[t] :: l.drop (t + 1)
  ∧ (l.take (t + 1)).reverse = l[t] :: (l.take t).reverse:=⟨List.drop_eq_getElem_cons ht, by
    rw[List.take_add_one,List.getElem?_eq_getElem ht,Option.toList_some,List.reverse_append]
    rfl⟩
private lemma j7 (Z : ℕ) (l : List Bool) {t : ℕ} (h0 : t ≠ 0) (ht : t ≤ l.length) : 0 < wm Z
  (l.take t).reverse:=by
  have e:=(zg l (t:=t - 1) (by omega)).2
  rw[WN (by omega)] at e;rw[e,wm];split_ifs<;>omega
private lemma j5 {Z V : ℕ} (hZ : 2 ≤ Z) (l : List Bool) (t : ℕ) (hV : 2 ^ (Z * l.length) ≤ V) :
  wm Z (l.take t).reverse ≤ V:=(Z5 Z hZ _).le.trans ((wl (W4 Z (by
  simp))).trans hV)
private def qh (Z : ℕ) (b : Bool) : Fin (2 ^ Z) :=
  ⟨(if b then 2 else 1) % 2 ^ Z,Nat.mod_lt _ y1b⟩
private lemma j8 {Z : ℕ} (hZ : 2 ≤ Z) (b : Bool) : (qh Z b).1 = (if b then 2 else 1) ∧ decide
  ((qh Z b).1 = 2) = b:=by
  have:4 ≤ 2 ^ Z:=(by have:=wl hZ;omega)
  have e:(qh Z b).1 = if b then 2 else 1:=Nat.mod_eq_of_lt (by cases b<;>dsimp<;>omega)
  exact ⟨e,by rw[e];cases b<;>rfl⟩
private lemma jg {p Z W q : ℕ} (s : Fin (10 + p)) (hs : 2 ≤ s.1) (a : Fin (2 ^ Z))
  (u : W6 p) (hu : u s = q * 2 ^ Z + a.1) : ki (by omega) (Kk Z s) W () u a (update u s q)
  0 (16 * (Z + 1)):=(wd (by omega) Z s hs u).eq rfl rfl (Fin.ext (by simp [hu, mul_comm q,
  Nat.mod_eq_of_lt a.2])) (by rw[hu,mul_comm q,Nat.mul_add_div (Nat.pow_pos (by omega)),
  Nat.div_eq_zero_iff.mpr (.inr a.2),add_zero])
private lemma Z2 {p Z V W : ℕ} (vW : V ≤ W) (s : Fin (10 + p)) (hs : 2 ≤ s.1) (hn : s ≠ y1f)
  (a : Fin (2 ^ Z)) (u : W6 p) (hc : u y1f = 0) (hV : u s * 2 ^ Z + a.1 ≤ V) : ki
  (by omega) (K2 Z s y1f) W a u () (update u s (u s * 2 ^ Z + a.1)) 0 (125 * (Z + 1) *
  (V + 2)):=(KJ (by omega) Z s y1f hs Ki hn a u hc (hV.trans vW)).z
  (W4 _ (by omega))
private def Qs (p Z : ℕ) (sw jb : Bool) (md : Fin 4) : q7 p :=
  let s1:=if sw then W5 else wZ;let s2:=if sw then wZ else W5
  let b:=if jb then Kt else KF
  WX s1 (if md.1 = 3 then K1 b else K1 s2) (k6 (Kk Z s1) (if md.1 = 3 then k6
  (kM _ (fun a : Fin (2 ^ Z)=>decide (a.1 = 2)) (qh Z)) (KQ b y1f) else k6
  (Qt fun a : Fin (2 ^ Z)=>if md.1 = 0 then k6 (kM _ (fun _=>decide (a.1 = 2)) (fun _
 =>())) (KQ b y1f) else if md.1 = 1 then k6 (kY (.div2 b)) (kM _ (fun _ =>
  ()) (fun _=>decide (a.1 = 2))) else ku .nop) (K2 Z s2 y1f)))
private lemma QL (p Z : ℕ) (hZ : 2 ≤ Z) (sw jb : Bool) (md : Fin 4) {V W : ℕ} (vW : V ≤ W) (n :
  ℕ) (l : List Bool) (hV : 2 ^ (Z * l.length) ≤ V) (mD : (md.1 % 3 = 0 → l = (wf n).reverse ∧ n
  ≤ V) ∧ (md.1 = 1 → l = wf n ∧ n ≤ V)) (u : W6 p) (u1 : u (if sw then W5 else wZ) = wm
  Z l) (u2 : u (if sw then wZ else W5) = 0) (uC : u y1f = 0) (uB : (md.1 % 3 = 0 → u (if
  jb then Kt else KF) = 0) ∧ (md.1 = 1 → u (if jb then Kt else KF) = n)) : ki (by omega)
  (Qs p Z sw jb md) W () u () (update (update (update u (if sw then W5 else wZ) 0) (if sw
  then wZ else W5) (if md.1 = 3 then 0 else wm Z l.reverse)) (if jb then Kt else KF) (if
  md.1 % 3 = 0 then n else if md.1 = 1 then 0 else u (if jb then Kt else KF))) 0 (180 *
  ((l.length + 2) * ((Z + 2) * (V + 2)))):=by
  have hk:2 ≤ 10 + p:=by omega
  set s1:=if sw then W5 else wZ;set s2:=if sw then wZ else W5
  set f:=if jb then Kt else KF
  have ⟨h1,h2,hb,g7,g8,g9,h4,h5,h6⟩:2 ≤ s1.1 ∧ 2 ≤ s2.1 ∧ 2 ≤ f.1 ∧ s1 ≠ s2 ∧
      s1 ≠ f ∧ s2 ≠ f ∧ s1 ≠ y1f ∧ s2 ≠ y1f ∧ f ≠ y1f:=by
    cases sw<;>cases jb <;>
      exact ⟨Ki,Ki,Ki,wh w4,wh w4,wh w4,wh w4,wh w4,wh w4⟩
  set N:=l.length;set P:=(Z + 2) * (V + 2);have:0 < P:=by positivity
  let d t:=if md.1 % 3 = 0 then wQ (l.take t).reverse
    else if md.1 = 1 then wQ (l.drop t) else u f
  let h t:=if md.1 = 3 then 0 else wm Z (l.take t).reverse
  have r:∀ t,md.1 % 3 = 0 → wQ (l.take t).reverse ≤ n:=fun t m0=>(y0g (l.drop
    t).reverse _).trans (by rw[← List.reverse_append,List.take_append_drop,(mD.1 m0).1,
    List.reverse_reverse,(Wx Z n).2.1])
  let us t:=update (update (update u s1 (wm Z (l.drop t))) s2 (h t)) f (d t)
  refine ((wH s1 (wz (KY _ _)) N us (he:=2) (hb:=168 * P) (fun t ht=>by
      by_cases m3 : md.1 = 3<;>simp only[m3,ite_true,ite_false]
      · rcases mD.1 (by omega) with ⟨el,_⟩;refine K7 hk f _ (us t) ?_
        by_cases e : t = 0;· simp[e,us,d,show md.1 % 3 = 0 by omega,wQ]
        have:=(Wx Z n).2.2.2 ((wf n).length - t) (by simp[N,el] at ht;omega)
        simp only[us,update_self,d,show md.1 % 3 = 0 by omega,ite_true,List.reverse_take,
          el,List.length_reverse,List.reverse_reverse]
        exact decide_eq_decide.mpr (by omega)
      · exact K7 hk s2 _ (us t) (by by_cases e : t = 0<;>[simp[e,us,h,m3,g9,wm];
          simp[e,us,h,m3,g9,(j7 Z l e ht).ne']]))
    (fun t ht => by simp only [us, update_of_ne g8, update_of_ne g7, update_self, (zg l ht).1,
                      wm];split_ifs<;>omega)
    (by simp[us,g8,g7,N,wm]) fun t ht=>?_).z (by
     have:=Nat.le_mul_of_pos_right N (show 0 < P by positivity)
     have:(N + 1) * (2 + 168 * P + 6) = 168 * (N * P) + 168 * P + 8 * N + 8:=(by
       simp only[Nat.add_mul,Nat.mul_add,Nat.mul_left_comm];omega)
     have:180 * ((N + 2) * P) = 180 * (N * P) + 360 * P:=(by
       simp only[Nat.add_mul,Nat.mul_add];omega)
     dsimp only[N,P] at *;omega)).eq rfl
    (by simp only [us, h, d, List.take_zero, List.reverse_nil, wm, wQ, ite_self,
          List.drop_zero,KK u1,KK u2];apply KK
        split_ifs with m0 m1<;>[exact uB.1 m0;
          rw[uB.2 m1,(mD.2 m1).1,(Wx Z n).2.1];rfl]) rfl
    (by simp only[us,h,d,N,List.drop_length,wm,List.take_length,wQ];congr 1
        split_ifs with m0 <;>
          [rw[(mD.1 m0).1,List.reverse_reverse,(Wx Z n).2.1];rfl;rfl])
  rcases zg l ht with ⟨dR,tK⟩;set b:=l[t];rcases j8 hZ b with ⟨eY,eD⟩
  let c:=update (us t) s1 (wm Z (l.drop (t + 1)));let g:=update c f (d (t + 1))
  have hc':c y1f = 0:=by simp[c,us,h4.symm,h5.symm,h6.symm,uC]
  have k:md.1 % 3 = 0 → ki hk (KQ f y1f) W b c () g 0 (126 * (V + 2)) :=
    fun m0=>by
      have eb:d (t + 1) = 2 * c f + b.toNat:=by
        simp only[c,update_of_ne g8.symm,us,update_self,d,if_pos m0,tK,wQ]
        cases b<;>rfl
      have:=r t m0;have:=(mD.1 m0).2
      exact wi ((wM hk f y1f hb Ki h6 b c hc'
        (by rw[← eb];simp only[d,if_pos m0];exact (r _ m0).trans (by omega))).z
        (by simp only[c,update_of_ne g8.symm,us,update_self,d,if_pos m0];omega))
          (by rw[← eb])
  have j:=jg (W:=W) (q:=wm Z (l.drop (t + 1))) s1 h1 (qh Z b) (us t)
    (by simp only[us,update_of_ne g8,update_of_ne g7,update_self,dR,wm,eY])
  have o:∀ w,update g s2 w =
      update (update (update u s1 (wm Z (l.drop (t + 1)))) s2 w) f (d (t + 1)):=fun _=>by
    simp only[g,c,us,update_comm g9.symm,update_comm g8.symm,update_comm g7.symm,
      update_idem]
  by_cases m3 : md.1 = 3<;>simp only[m3,ite_true,ite_false]
  · have s:g s2 = 0:=by simp[g,c,us,h,m3,g9,g7.symm]
    exact wi ((j.seq (((kZ hk (fun a : Fin (2 ^ Z)=>decide (a.1 = 2)) (qh Z) _ c
      (by rw[eD])).eq rfl rfl eD rfl).seq (k (by omega)))).z (by
      dsimp[P];have:=Nat.le_mul_of_pos_right (Z + 1) (show 0 < V + 2 by omega)
      have:168 * ((Z + 2) * (V + 2)) = 168 * ((Z + 1) * (V + 2)) + 168 * (V + 2):=by rw[show Z +
        2 = (Z + 1) + 1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega))
        (by simpa only [us,h,m3,ite_true,KK s] using o 0)
  have m:g s2 * 2 ^ Z + (qh Z b).1 = wm Z (l.take (t + 1)).reverse:=by
    simp[g,c,us,h,m3,g7.symm,g9,tK,wm,eY]
  refine wi ((j.seq ((Qq ?_ (qh Z b) (u:=c) (v:=g) (lo:=0) (hi:=127 * (V + 2))
    ?_).seq (Z2 vW s2 h2 h5 _ g (by simp[g,h6.symm,hc'])
      (m.symm ▸ j5 hZ l (t + 1) hV)))).z
    (by
     dsimp[P];have:=Nat.le_mul_of_pos_right (Z + 1) (show 0 < V + 2 by omega)
     have:168 * ((Z + 2) * (V + 2)) = 168 * ((Z + 1) * (V + 2)) + 168 * (V + 2):=by rw[show Z +
       2 = (Z + 1) + 1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_add]
     rw[Nat.mul_assoc 125];omega))
     (by rw[m,o];simp only[us,h,m3,ite_false])
  · intro
    if c0 : md.1 = 0 then rw[if_pos c0];exact wz (kN _ _ _)
    else rw[if_neg c0];if c1 : md.1 = 1 then rw[if_pos c1];exact wz (kQ _)
    else rw[if_neg c1];exact kD _
  by_cases m0 : md.1 = 0
  · simp only[m0,ite_true,eD];exact ((kZ hk (fun _ : Unit=>b) (fun _=>()) () c
      rfl).seq (k (by omega))).z (by omega)
  by_cases m1 : md.1 = 1
  · have eb:c f = 2 * wQ (l.drop (t + 1)) + b.toNat:=by
      simp only[c,update_of_ne g8.symm,us,update_self,d,m1,ite_true,dR,wQ]
      cases b<;>rfl
    have i:=(Wx Z n).2.2.2 t (by simpa [N,(mD.2 m1).1] using ht)
    simp only[m1,ite_true,eD]
    exact (wi ((wS hk f hb c (by simpa [c,us,g8.symm,d,m1,(mD.2 m1).1] using
      i)).seq (kZ hk (fun _ : Bool=>()) (fun _=>b) _ _ (by rw[eb];cases b <;>
        [exact (decide_eq_false (by dsimp;omega)).symm;
         exact (decide_eq_true (by dsimp;omega)).symm]))) (by
      congr 1;simp only[d,m1,ite_true]
      rw[eb];cases b<;>dsimp<;>omega)).z (by omega)
  simp only[m0,m1,ite_false];exact wi ((KO hk c).z (by omega))
    (KK (by simp[c,us,g8.symm,d,show md.1 % 3 ≠ 0 by omega,m1])).symm
private def jh (p Z : ℕ) : q7 p := WX Kt (K1 W5) (k6 (kY
  (.div2 Kt)) (k6 (kM _ (qh Z) (fun a=>decide (a.1 = 2))) (K2 Z W5 y1f)))
private lemma y0t (p Z : ℕ) (hZ : 2 ≤ Z) {V W : ℕ} (vW : V ≤ W) (n : ℕ) (hV : 2 ^ (Z * (wf
  n).length) ≤ V) (u : W6 p) (hs : u Kt = n) (hd : u W5 = 0) (hc : u y1f = 0) : ki
  (by omega) (jh p Z) W () u () (update (update u Kt 0) W5 (wm Z (wf n).reverse))
  0 (156 * (((wf n).length + 2) * ((Z + 2) * (V + 2)))):=by
  have hk:2 ≤ 10 + p:=by omega
  set l:=wf n;set N:=l.length;set P:=(Z + 2) * (V + 2)
  have c:tJ p ≠ tL p:=wh w4
  let us t:=update (update u Kt (wQ (l.drop t))) W5 (wm Z (l.take t).reverse)
  refine ((wH Kt (wz (kQ _)) N us (he:=2) (hb:=140 * P)
    (fun t ht=>K7 hk W5 _ (us t) (by
      by_cases e : t = 0<;>[simp[e,us,wm];simp[e,us,(j7 Z l e ht).ne']]))
    (fun t ht=>by have:=(Wx Z n).2.2.2 t ht;simp[us,c,l];omega)
    (by simp[us,c,N,wQ]) fun t ht=>?_).z (by
     have hP:0 < P:=by positivity
     have hNP:=Nat.le_mul_of_pos_right N hP
     have h1:(N + 1) * (2 + 140 * P + 6) = 140 * (N * P) + 140 * P + 8 * N + 8:=(by
       simp only[Nat.add_mul,Nat.mul_add,Nat.mul_left_comm];omega)
     have h2:156 * ((N + 2) * P) = 156 * (N * P) + 312 * P:=(by
       simp only[Nat.add_mul,Nat.mul_add];omega)
     rw[h1,h2];omega)).eq rfl
    (by simp[us,l,(Wx Z n).2.1,wm,KK hs,KK hd]) rfl (by simp[us,N,wQ])
  rcases zg l ht with ⟨dR,tK⟩;set b:=l[t];rcases j8 hZ b with ⟨eY,eD⟩
  have d:us t Kt = 2 * wQ (l.drop (t + 1)) + if b then 1 else 0:=by
    simp only[us,update_of_ne c,update_self,dR,wQ]
  exact (wi (((wS hk Kt Ki (us t) (by
      have:=(Wx Z n).2.2.2 t ht;simp[us,c,l];omega)).eq rfl rfl
      (by rw[d];cases b <;>
        [exact decide_eq_false (by dsimp;omega);exact decide_eq_true (by dsimp;omega)])
      (congrArg (update (us t) Kt)
        (show us t Kt / 2 = wQ (l.drop (t + 1)) by rw[d];cases b<;>dsimp<;>omega))).seq
    ((kZ hk (qh Z) (fun a=>decide (a.1 = 2)) b _ eD).seq (Z2 vW W5 Ki
      (wh w4) _ _ (by dsimp only[us];rw[uN 9 2,uN 9 6,uN 9 2,hc]) (by
        simpa [us,c.symm,eY,tK,wm] using j5 hZ l (t + 1) hV))))
    (by simp[us,c.symm,update_comm c.symm,eY,tK,wm])).z (by
     dsimp[P];rw[Nat.succ_mul (Z + 1),Nat.mul_assoc 125,Nat.mul_add 140];omega)
private def qL (Z : ℕ) : Fin (2 ^ Z) := ⟨3 % 2 ^ Z, Nat.mod_lt _ y1b⟩
private def Z8 (p Z : ℕ) : q7 p :=
  k6 (kM _ (fun _=>qL Z) (fun _=>())) (K2 Z wZ y1f)
private def Z1 (p Z : ℕ) : q7 p :=
  k6 (Kk Z wZ) (kM _ (fun _=>()) (fun _=>qL Z))
private lemma jk (p Z : ℕ) (hZ : 2 ≤ Z) {V W x : ℕ} (vW : V ≤ W) (heb : kX Z x * 2 ^ Z + 3
  ≤ V) (v : W6 p) (hr : v wZ = kX Z x) (hc : v y1f = 0) : ki (by omega) (Z8 p
  Z) W () v () (update v wZ (kX Z x * 2 ^ Z + 3)) 0 (140 * ((Z + 2) * (V + 2))):=by
  have:4 ≤ 2 ^ Z:=(by have:=wl hZ;omega)
  have a:(qL Z).1 = 3:=Nat.mod_eq_of_lt (by omega)
  exact (wi ((kZ (by omega) (fun _ : Unit=>qL Z) (fun _=>())
    () v rfl).seq (Z2 vW wZ Ki (wh w4) (qL Z) v hc (by rwa [hr,a]))) (by
    rw[hr,a])).z (by
     rw[Nat.succ_mul (Z + 1),Nat.mul_assoc 125,Nat.mul_add 140];omega)
private lemma jl (p Z : ℕ) (hZ : 2 ≤ Z) {W x : ℕ} (v : W6 p) (hr : v wZ = x * 2 ^ Z + 3) :
  ki (by omega) (Z1 p Z) W () v () (update v wZ x) 0 (18 * (Z + 2)):=by
  have:4 ≤ 2 ^ Z:=(by have:=wl hZ;omega);exact ((jg wZ Ki (qL Z) v
    (by rwa [show (qL Z).1 = 3 from Nat.mod_eq_of_lt (by omega)])).seq
    (kZ (by omega) (fun _ : Fin (2 ^ Z)=>()) (fun _=>qL Z) _ _ rfl)).z (by omega)
private lemma jj (Z : ℕ) (hZ : 2 ≤ Z) {S V x : ℕ} (hx : x < 2 ^ S) (hV : 2 ^ (Z * (S + 2)) ≤ V)
  : (wf x).length ≤ S ∧ 2 ^ (Z * (wf x).length) ≤ V ∧ kX Z x * 2 ^ Z + 3 ≤ V:=by
  have hl:=(Wx Z x).2.2.1 S hx
  have h1:=Wk (2 ^ Z) (Nat.succ_le_of_lt (Z5 Z hZ (wf x)))
  have h2:2 ^ (Z * (wf x).length) * 2 ^ Z ≤ V:=by
    rw[← pow_add,← Nat.mul_succ];exact (wl (W4 Z (by omega))).trans hV
  have:4 ≤ 2 ^ Z:=(by have:=wl hZ;omega)
  rw[Nat.succ_mul,(Wx Z x).1] at h1
  exact ⟨hl,(wl (W4 Z (by omega))).trans hV,by omega⟩
private lemma ji (p : ℕ) (M : TuringMachine) (c Z : ℕ) (c1 : 1 ≤ c) (hZ : 2 ≤ Z) (AZ :
  M.numSyms + 4 ≤ 2 ^ Z) (n0 : ∀ q a, (M.trans q a).1.1 ≠ 0) (sub : Bool) : ∃ R : q7 p, R.Clean
  ∧ ∀ {j b Tt V Nm W : ℕ}, 1 ≤ j → j < 2 ^ (c * j) → b < 2 ^ (c * j) → ((tmStep M)^[Tt])
  (tmInitConfig M j) = K4 M b → (∀ t ≤ Tt, (((tmStep M)^[t]) (tmInitConfig M j)).head ≤ c *
  j) → 2 * (M.numStates + 2) * (c * j + 1) * (M.numSyms + 4) ^ (c * j + 1) ≤ Nm → 2 ^ (Z * (c * j +
  2)) ≤ V → Nm ≤ W → V ≤ W → ∀ u : W6 p, u Kt = j → u KF = (if sub then b else 0) → (∀ i :
  Fin (10 + p), 4 ≤ i.1 → u i = 0) → ki (by omega) R W () u () (update u KF (if sub then 0
  else b)) 0 (10200 * (Nm + c * j + 3) * (Z + 2) * (V + 2)):=by
  let s (rev : Bool) : k5 (10 + p) (match rev with | true=>kV M | false=>Unit)
      (match rev with | true=>Unit | false=>kV M):=match rev with
    | false=>k6 (wU false c Kt qg y1f) (k6 (jh p Z)
      (k6 (Qs p Z true true 0) (k6 (Z8 p Z) (wT p M Z false))))
    | true=>k6 (wT p M Z true) (k6 (Z1 p Z) (k6 (Qs p Z false true 1)
      (k6 (Qs p Z true true 3) (wU true c Kt qg y1f))))
  let E:=k6 (Z1 p Z) (k6 (Qs p Z false false (if sub then 1 else 2))
    (k6 (Qs p Z true false (if sub then 2 else 0)) (Z8 p Z)))
  refine ⟨k6 (s false) (k6 (jd E) (s true)),wz (wz (wz (we _ _ _))),
    fun {j b Tt V Nm W} a1 hjS hbS rn D0 hNm hV nW vW u0 a6 a7 a8=>?_⟩
  set S:=c * j;set P:=(Z + 2) * (V + 2);set Q:=(Nm + S + 3) * P
  have a9:0 < Q:=by positivity
  have c0:Z + 2 ≤ P:=QK _ (by omega)
  have hSQ:=Wk P (show S + 3 ≤ Nm + S + 3 by omega)
  rcases wc M S j b Tt n0 rn D0 with ⟨N,a2,a3,a4,a5,_⟩
  rcases jj Z hZ hjS hV with ⟨c2,c3,c4⟩;rcases jj Z hZ hbS hV with ⟨c5,c6,c7⟩
  have B:2 ^ (Z * (S + 1)) ≤ V:=(wl (W4 Z (by omega))).trans hV
  have A:2 ^ S ≤ V:=(wl (le_trans (by omega) (qM _ (by omega)))).trans
    B
  have y:S ≤ V:=S.lt_two_pow_self.le.trans A;have hSW:=y.trans vW
  have d2:j ≤ V:=(qM j c1).trans y;have d3 : b ≤ V:=hbS.le.trans A
  let f (w : W6 p):=update (update (update w qg S) wZ (kX Z b * 2 ^ Z + 3))
    (tN p) N
  let cI : kq M S:=(⟨0,by omega⟩,⟨0,by omega⟩,fun i=>tmInitTape M j i.1)
  let cH : kq M S:=(⟨1,by omega⟩,⟨0,by omega⟩,fun i=>tmInitTape M b i.1)
  let qH : kV M:=(cH.1,⟨kH cH,Nat.lt_succ_of_le (kB cH).2.1.2⟩)
  have o:∀ (rev : Bool) (u : W6 p),u Kt = j → (∀ i : Fin (10 + p),4 ≤ i.1 → u i = 0) →
      ki (by omega) (s rev) W (match rev with | true=>qH | false=>())
        (if rev then f u else u) (match rev with | true=>() | false=>qH)
        (if rev then u else f u) 0 (4760 * Q):=by
    intro rev u hJ hz;have hlo:=hz wA Ki;have hhi:=hz qg Ki
    have hL:=hz W5 Ki;have hR:=hz wZ Ki;have hT:=hz y1f Ki
    let d:=update u qg S;let e:=update d wZ (kX Z j * 2 ^ Z + 3)
    have D:update (kF e cH.2.1.1 (S - cH.2.1.1) (kA Z cH.2.2 cH.2.1.1)
        (kw Z cH.2.2 cH.2.1.1)) (tN p) N = f u:=by
      simp only[kF,e,d,f,cH,tsub_zero,kA,KR M Z S b hbS,
        KH 7 4,KH 5 4,KK hlo,KH 7 5,update_idem,KH 5 6,KK hL,KH 7 6]
    have k:=(WY p M Z AZ rev (W:=W) (cI:=cI) (cH:=cH) (u0:=e) vW hSW B a2
      ((a3.trans hNm).trans nW) a4 a5 rfl rfl (by simp only[e,d,uN 8 7,uN 8 5,hz (tN p) Ki])
      ⟨by simp only[e,d,cI,uN 4 7,uN 4 5,hlo],
       by simp only[e,d,cI,uN 5 7,update_self,tsub_zero],
       by simp only[e,d,cI,kA,uN 6 7,uN 6 5,hL],
       by simp only[e,cI,update_self,KR M Z S j hjS],
       by simp only[e,d,uN 9 7,uN 9 5,hT]⟩).z (show _ ≤ 4260 * Q by
        have:=Q3 (show N + 1 ≤ Nm + S + 3 by omega)
          (Wk (V + 2) (show Z + 1 ≤ Z + 2 by omega))
        dsimp only[Q,P] at this ⊢;linarith [show 4260 * (N + 1) * (Z + 1) * (V + 2) =
          4260 * ((N + 1) * ((Z + 1) * (V + 2))) by ring])
    have:(j + 1) * (5 * c + 42) ≤ 21 * ((S + 2) * P):=(Q3
      ((show j + 1 ≤ V + 2 by omega).trans (qM (V + 2) (show 0 < Z + 2 by omega)))
      (by have:=QK c a1;omega : 5 * c + 42 ≤ 21 * (S + 2))).trans_eq (by ring)
    have d5:(S + 3) * P = (S + 2) * P + P:=Nat.succ_mul (S + 2) P
    have:=Wk P (show (wf j).length + 2 ≤ S + 2 by omega)
    have n:d Kt = j:=(uN 2 5).trans hJ
    have m:d W5 = 0:=(uN 6 5).trans hL
    have r:d wZ = 0:=(uN 7 5).trans hR
    have g:d y1f = 0:=(uN 9 5).trans hT
    have c3r : 2 ^ (Z * (wf j).reverse.length) ≤ V:=by rwa [List.length_reverse]
    cases rev<;>simp only[ite_false,ite_true,y1a,D] at k ⊢
    · exact ((wi (j6 false c Kt qg y1f Q9 u hT (hJ ▸ d2.trans vW)
        (by simp only[y1a,ite_false,hhi,hJ,zero_add];exact hSW))
        (by simp only[y1a,ite_false,hhi,hJ,zero_add,d,S])).seq
        ((y0t p Z hZ vW j c3 d n m g).seq ((wi (QL p Z hZ true true 0 vW j
          (wf j).reverse c3r ⟨fun _=>⟨rfl,d2⟩,nofun⟩ _ (update_self ..)
          (by rw[if_pos rfl,if_pos rfl,uN 7 6,uN 7 2,r]) (by rw[if_pos rfl,uN 9 6,uN 9 2,g])
          ⟨fun _=>by rw[if_pos rfl,if_pos rfl,uN 2 6,update_self],nofun⟩)
          (show _ = update d wZ (kX Z j) by
            simp only[ite_true,if_neg (show (0 : Fin 4).1 ≠ 3 from nofun),
              if_pos (show (0 : Fin 4).1 % 3 = 0 from rfl),List.reverse_reverse,(Wx Z j).1,
              update_idem,KH 2 6,KK m,KH 7 2,KK n])).seq
          ((wi (jk p Z hZ vW c4 _ (update_self ..)
          ((uN 9 7).trans g)) (update_idem ..)).seq k)))).z
        (by simp only[List.length_reverse,hJ];dsimp only[Q,P] at *;omega)
    · exact (k.seq ((jl p Z hZ e (update_self ..)).seq ((QL p Z hZ false true 1 vW j
        (wf j) c3 ⟨nofun,fun _=>⟨rfl,d2⟩⟩ _ (by rw[if_neg nofun,update_self,(Wx Z j).1])
        (by simp only[e,ite_false,y1a,uN 6 7,m]) (by simp only[e,uN 9 7,g])
        ⟨nofun,fun _=>by simp only[e,ite_true,uN 2 7,n]⟩).seq
        ((wi (QL p Z hZ true true 3 vW j
          (wf j).reverse c3r ⟨fun _=>⟨rfl,d2⟩,nofun⟩ _
          (by simp only [ite_true,ite_false,y1a,if_neg (show (1 : Fin 4).1 ≠ 3 from nofun),
                uN 6 2,update_self])
          (by simp only[ite_true,ite_false,y1a,uN 7 2,uN 7 6,update_self])
          (by dsimp only[e];simp only[ite_true,ite_false,y1a,uN 9 2,uN 9 6,uN 9 7,g])
          ⟨fun _=>update_self ..,nofun⟩) (show _ = d by
            simp only[e,ite_true,ite_false,y1a,if_pos (show (3 : Fin 4).1 = 3 from rfl),
              if_pos (show (3 : Fin 4).1 % 3 = 0 from rfl),update_idem,
              KH 2 6,KH 2 7,KK r,KK m,KK n])).seq
        (wi (j6 true c Kt qg y1f Q9 d g (n ▸ d2.trans vW)
          (by simp only[d,ite_true,uN 2 5,update_self,hJ,S,le_rfl]))
          (by rw[if_pos rfl,n];dsimp only[d]
              rw[update_self,update_idem,Nat.sub_self,KK hhi])))))).z
        (by simp only[List.length_reverse,n];dsimp only[Q,P] at *;omega)
  set uH:=f u0;let v:=update u0 KF (if sub then 0 else b)
  have m:uH W5 = 0:=by simp only[uH,f,uN 6 8,uN 6 7,uN 6 5,a8 W5 Ki]
  have g:uH y1f = 0:=by simp only[uH,f,uN 9 8,uN 9 7,uN 9 5,a8 y1f Ki]
  have x:uH KF = if sub then b else 0:=by simp only[uH,f,uN 3 8,uN 3 7,uN 3 5,a7]
  have r:uH wZ = kX Z b * 2 ^ Z + 3:=by simp only[uH,f,uN 7 8,update_self]
  have:=Wk P (show (wf b).length + 2 ≤ S + 2 by omega)
  have c6r : 2 ^ (Z * (wf b).reverse.length) ≤ V:=by rwa [List.length_reverse]
  have C:=((jl p Z hZ uH r).seq ((QL p Z hZ false false (if sub then 1 else 2) vW b
    (wf b) c6 ⟨by cases sub<;>nofun,fun _=>⟨rfl,d3⟩⟩ _
    (by rw[if_neg nofun,update_self,(Wx Z b).1])
    ((uN 6 7).trans m) ((uN 9 7).trans g) ⟨by cases sub<;>nofun,fun h=>by
      cases sub<;>[cases h;exact (uN 3 7).trans x]⟩).seq ((QL p Z hZ true false
      (if sub then 2 else 0) vW b (wf b).reverse c6r
      ⟨fun _=>⟨rfl,d3⟩,by cases sub<;>nofun⟩ _
      (by cases sub<;>exact (uN 6 3).trans (update_self ..))
      (by simp only[ite_true,ite_false,y1a,uN 7 3,uN 7 6,update_self])
      (by simp only[ite_false,y1a,uN 9 3,uN 9 6,uN 9 7,g])
      ⟨fun h=>by
        cases sub<;>[(simp only[ite_false,y1a,if_neg (show (2 : Fin 4).1 % 3 ≠ 0 from nofun),
          if_neg (show (2 : Fin 4).1 ≠ 1 from nofun),uN 3 7,x,update_self]);cases h],
       by cases sub<;>nofun⟩).seq
    (wi (jk p Z hZ vW c7 _
      (by cases sub <;> [simp only [ite_false,y1a,ite_true,uN 7 3,update_self,
            if_neg (show (0 : Fin 4).1 ≠ 3 from nofun),List.reverse_reverse,(Wx Z b).1];
          simp only[ite_true,ite_false,y1a,uN 7 3,update_self,
            if_neg (show (2 : Fin 4).1 ≠ 3 from nofun),List.reverse_reverse,(Wx Z b).1]])
      (by simp only[ite_true,ite_false,y1a,uN 9 3,uN 9 7,uN 9 6,g])) (show _ = f v by
        have e1:update uH KF (if sub then 0 else b) = f v:=by
          simp only[uH,f,v,KH 8 3,KH 7 3,KH 5 3]
        rw[← e1];cases sub<;>[
          simp only[ite_false,y1a,ite_true,if_pos (show (0 : Fin 4).1 % 3 = 0 from rfl),
            if_neg (show (0 : Fin 4).1 ≠ 3 from nofun),update_idem,
            KH 3 7,KH 6 7,KH 3 6,KK m,KK r];
          simp only[ite_true,ite_false,y1a,if_neg (show (2 : Fin 4).1 % 3 ≠ 0 from nofun),
            if_neg (show (2 : Fin 4).1 ≠ 1 from nofun),
            if_neg (show (2 : Fin 4).1 ≠ 3 from nofun),
            if_neg (show (1 : Fin 4).1 % 3 ≠ 0 from nofun),
            if_pos (show (1 : Fin 4).1 = 1 from rfl),update_self,update_idem,
            KH 3 7,KH 6 7,KH 3 6,KK m,KK r]]))))).z
    (show _ ≤ 560 * Q by have:(S + 3) * P = (S + 2) * P + P:=Nat.succ_mul (S + 2) P
                         simp only[List.length_reverse];dsimp only[Q,P] at *;omega)
  have:10200 * (Nm + S + 3) * (Z + 2) * (V + 2) = 10200 * Q:=by
    dsimp[Q,P];simp only[Nat.mul_assoc]
  exact ((o false u0 a6 a8).seq ((y0I qH C).seq (o true v ((uN 2 3).trans a6)
    fun i hi=>by dsimp[v];rw[update_of_ne (wh (by dsimp;omega))];exact a8 i hi))).z
    (by linarith)
private def Z7 {K : ℕ} (di lm : Fin K) (B : k5 K Unit Unit) : k5 K Unit Unit :=
  let a:=kM K (fun b=>if b then .inr () else .inl ())
    (Sum.elim (fun _=>false) (fun _=>true))
  k6 (Ku (k6 (zh K) (k6 (K1 di) (k6 B (k6 (ku (.inc di)) (k6 (kY (.cmp
  di lm)) a)))))) (Ku (k6 (zh K) (k6 (KC di lm) (k6 (KN di) (k6 (kY
  (.isZero di)) a)))))
private lemma j9 {K : ℕ} (hk : 2 ≤ K) (di lm : Fin K) (d8 : 2 ≤ di.1) (d9 : di ≠ lm) {B :
  k5 K Unit Unit} {W L lo hi : ℕ} (d6 : 1 ≤ L) (d7 : L ≤ W) (u : Fin K → ℕ) (e5 : u di = 0)
  (hlm : u lm = L) (hB : ∀ t < L, ki hk B W () (update u di t) () (update u di t) lo hi) : ki hk
  (Z7 di lm B) W () u () u (L * lo) (L * (hi + 24)):=by
  have f:∀ {C : k5 K (Unit ⊕ Unit) (Unit ⊕ Unit)} {a b} (vs : ℕ → Fin K → ℕ),C.Clean → (∀ t
    < L,ki hk C W (if t = 0 then .inl () else .inr ()) (vs t) (if t + 1 = L then .inr () else
    .inl ()) (vs (t + 1)) a b) → ki hk (Ku C) W () (vs 0) () (vs L) (L * a) (L * b):=fun vs
    hc hs=>(wu hc (L - 1) _ vs rfl (fun t ht=>⟨(),if_neg t.succ_ne_zero,(hs t (by
    omega)).eq rfl rfl (if_neg (by omega)) rfl⟩) ((hs (L - 1) (by omega)).eq rfl rfl (if_pos (by
    omega)) (by rw[WN d6]))).mono (by rw[← Nat.add_one_mul,WN
    d6]) (by rw[← Nat.add_one_mul,WN d6])
  let d (b : Bool) : Unit ⊕ Unit:=if b then .inr () else .inl ()
  have e:∀ t v,ki hk _ W (decide (t + 1 = L)) v (d (decide (t + 1 = L))) v 0 1:=fun t v =>
    kZ hk d (Sum.elim (fun _=>false) (fun _=>true)) _ v
    (by cases decide (t + 1 = L)<;>rfl)
  have g:∀ t,d (decide (t + 1 = L)) = if t + 1 = L then .inr () else .inl ():=fun t=>by
    by_cases c : t + 1 = L<;>simp[d,c]
  have i:=(f (a:=lo) (b:=hi + 12) (fun t=>update u di t) (wz (kN _ _ _))
    fun t ht=>((Z6 hk t _).seq ((K7 hk di _ _ (by simp)).seq ((hB t ht).seq
      ((wi (K5 hk di d8 _ (by rw[update_self];omega)) (by simp)).seq
        (((Qm hk di lm d9 _ (by simp) (by simp[d9.symm,hlm];omega)).eq rfl rfl
          (by simp[d9.symm,hlm]) rfl).seq (g t ▸ e t _)))))).mono (by omega) (by omega)).eq
    rfl (KK e5) rfl rfl
  have h:=wi (f (a:=0) (b:=12) (fun t=>update u di (L - t)) (wz (kN _ _ _))
    fun t ht=>((Z6 hk t _).seq ((Qk hk di lm _ _
        (decide_eq_decide.mpr (by simp[d9.symm,hlm];omega))
        (by rw[update_self];omega) (by simp[d9.symm,hlm])).seq
      ((wi (Kj hk di d8 _ (by rw[update_self];omega))
        (by rw[update_self,update_idem];exact congrArg (update u di) (by omega))).seq
        (((Ks hk di _).eq rfl rfl (decide_eq_decide.mpr (by simp;omega)) rfl).seq
          (g t ▸ e t _))))).z (by omega))
    (show update u di (L - L) = u by rw[Nat.sub_self,KK e5])
  exact (i.seq h).mono (by omega) (by linarith)
private def Qp {p : ℕ} (s sc d : Fin (10 + p)) (m : Fin 3) : q7 p :=
  KP s sc (if m = 1 then ku (.inc d) else if m = 2 then KN d else ku .nop)
private lemma QM {p W : ℕ} (s sc d : Fin (10 + p)) (m : Fin 3) (g : 2 ≤ s.1 ∧ 2 ≤ sc.1 ∧ 2 ≤ d.1
  ∧ s.1 ≠ sc.1 ∧ s.1 ≠ d.1 ∧ sc.1 ≠ d.1) (u : W6 p) (hs : u s ≤ W) (hc : u sc = 0) (hd : (m = 1 →
  u d + u s ≤ W) ∧ (m = 2 → u s ≤ u d)) : ki (by omega) (Qp s sc d m) W () u () (update (update
  (update u d (if m = 1 then u d + u s else if m = 2 then u d - u s else u d)) s 0) sc (u s)) 0 ((u
  s + 1) * 23):=by
  let a t:=if m = 1 then u d + t else if m = 2 then u d - t else u d
  let us t:=update (update (update u d (a t)) s (u s - t)) sc t
  rcases g with ⟨h1,h2,h3,g7,h7,h8⟩
  have c:∀ v x y z,update (update (update (us v) s x) sc y) d z =
      update (update (update u d z) s x) sc y:=fun _ _ _ _=>by
    simp only[us,update_comm (wh h8),update_comm (wh h7),update_comm (wh g7.symm),
      update_idem]
  exact (je (hi:=5) s sc ⟨h1,h2,g7⟩ (u s) hs us
    (fun _ _=>⟨by simp[us,wh g7],by simp[us]⟩) fun t ht=>by
      have b:update (update (us t) s (u s - (t + 1))) sc (t + 1) d = a t:=by
        simp[us,(wh h8).symm,(wh h7).symm]
      by_cases m1 : m = 1
      · have:=hd.1 m1;simp only[a,m1,ite_true] at b ⊢
        exact wi (K5 (by omega) d h3 _ (by rw[b];omega))
          (by rw[b,c];simp[us,a,m1,add_assoc])
      by_cases m2 : m = 2
      · have:=hd.2 m2;subst m2;dsimp[a] at b ⊢
        exact wi (Kj (by omega) d h3 _ (by rw[b];omega))
          (by rw[b,c];simp[us,a,Nat.sub_sub])
      simp only[m1,m2,ite_false];exact wi ((KO (by omega) _).z (by omega))
        (by have h:=c t (u s - (t + 1)) (t + 1) (u d);simp only[a,m1,m2,ite_false] at b
            rw[KK b] at h;simpa only [us,a,m1,m2,ite_false] using h)).eq
    rfl (by simp[us,a,KK hc]) rfl (by simp[us,a])
private def Z9 (p : ℕ) : k5 (10 + p) Unit Bool :=
  let a:=tJ p;let b:=tB p;let sc:=KW p
  k6 (Ku (k6 (zh _) (k6 (K1 sc) (k6 (kY (.isZero a)) (k6 (wr fun zj=>if
  zj then kM _ (fun _=>false) (fun _=>()) else k6 (kY (.isZero b)) (Qt fun zb=>if
  zb then ku .nop else k6 (KN a) (k6 (KN b) (ku (.inc sc))))) (kM _ (fun t :
  Bool × Bool=>if t.1 then .inr true else if t.2 then .inr false else .inl ()) (Sum.elim (fun _
 =>(false,false)) (fun ok=>(ok,!ok))))))))) (Qt fun ok=>if ok then Qp sc a b 0
    else Qp sc b a 1)
private lemma jm (p : ℕ) {j x W : ℕ} (hj : j ≤ W) (hx : x ≤ W) (u : W6 p) (hJ : u Kt = j)
  (hB : u KF = x) (hT : u y1f = 0) : ki (by omega) (Z9 p) W () u (decide (j ≤ x))
  (update u KF (if j ≤ x then x - j else x)) 0 (50 * (min j x + 1)):=by
  have hk:2 ≤ 10 + p:=by omega
  set M:=min j x;let us t:=update (update (update u Kt (j - t)) KF (x - t)) y1f t
  have pr t (ht:t ≤ M) {R : k5 (10 + p) Bool (Unit ⊕ Bool)} {a y v hi}
    (h : ki hk R W a (us t) y v 0 hi) (ea : a = decide (j = t)) (e : hi ≤ 21) :=
    ((Z6 hk t (us t)).seq ((K7 hk y1f _ (us t) (by simp[us])).seq
      (((Ks hk Kt (us t)).eq (b':=a) rfl rfl (ea.trans (decide_eq_decide.mpr (by
        have:=ht.trans (min_le_left j x)
        rw[show us t Kt = j - t by dsimp only[us];rw[uN 2 9,uN 2 3,update_self]]
        omega)).symm).symm rfl).seq h))).z
      (show _ ≤ 25 by omega)
  let c (t : Bool × Bool) : Unit ⊕ Bool :=
    if t.1 then .inr true else if t.2 then .inr false else .inl ()
  let d : Unit ⊕ Bool → Bool × Bool:=Sum.elim (fun _=>(false,false)) (fun ok=>(ok,!ok))
  have cb:∀ b : Bool,(if b then ku .nop else k6 (KN (tJ p))
      (k6 (KN KF) (ku (.inc y1f)))).Clean:=fun b=>by
    cases b<;>[exact wz (Kl _);exact kD _]
  have f:=(wu (wz (kN _ _ _)) M (fun t=>if t = 0 then .inl () else .inr ()) us
    (b:=decide (j ≤ x)) (uF:=us M) (hi:=25) (hiF:=25) rfl (fun t ht =>
    ⟨(),if_neg t.succ_ne_zero,pr t ht.le ((wq (kN _ _ _) (((Ks hk KF (us t)).eq
    rfl rfl (decide_eq_false (by dsimp only[us];rw[uN 3 9,update_self];omega)) rfl).seq
    (Qq cb false ((Kj hk Kt Ki _
      (by dsimp only[us];rw[uN 2 9,uN 2 3,update_self];omega)).seq ((Kj hk KF Ki _
    (by rw[uN 3 2];dsimp only[us];rw[uN 3 9,update_self];omega)).seq
    (wi (K5 hk y1f Ki _ (by rw[uN 9 3,uN 9 2];dsimp only[us];rw[update_self];omega))
    (show _ = us (t + 1) by simp[us,y0d,show x - t - 1 = x - (t + 1) by omega,
      show j - t - 1 = j - (t + 1) by omega,KH 9 2,KH 9 3,KH 3 2]))))))).seq
    (kZ hk c d (false,false) _ rfl)) (decide_eq_false (by omega)).symm (by omega)⟩) (by
    by_cases g : j ≤ x
    · exact (pr M le_rfl ((wI (wz (kQ _))
        (kZ hk (fun _ : Unit=>false) (fun _=>()) () _ rfl)).seq
        (kZ hk c d (true,false) _ rfl)) (decide_eq_true (by omega)).symm (by omega)).eq
        rfl rfl (by simp[c,g]) rfl
    · exact (pr M le_rfl ((wq (kN _ _ _) (((Ks hk KF _).eq rfl rfl
        (decide_eq_true (by dsimp only[us];rw[uN 3 9,update_self];omega)) rfl).seq
        (Qq cb true (KO hk _)))).seq (kZ hk c d (false,true) _ rfl))
        (decide_eq_false (by omega)).symm (by omega)).eq rfl rfl (by simp[c,g]) rfl)).eq rfl
    (show us 0 = u by simp only[us,Nat.sub_zero,KK hT,KK hB,KK hJ]) rfl rfl
  refine (f.seq (Qq (fun ok=>by cases ok<;>exact we _ _ _) (decide (j ≤ x)) (lo:=0)
    (hi:=(M + 1) * 23) ?_)).z (by omega)
  by_cases g : j ≤ x
  · have a:M = j:=min_eq_left g;simp only[g,decide_true,ite_true]
    exact wi (QM y1f Kt KF 0 Q9 (us M) (by dsimp only[us];rw[update_self,a];exact hj)
      (by dsimp only[us];rw[uN 2 9,uN 2 3,update_self,a,Nat.sub_self]) ⟨nofun,nofun⟩)
      (by simp only[us,a,if_neg (show (0 : Fin 3) ≠ 1 from nofun),
        if_neg (show (0 : Fin 3) ≠ 2 from nofun),Nat.sub_self,uN 9 3,uN 9 2,KH 3 9,KH 2 9,KH 3 2,
        update_idem,update_self,KK hT,KK hJ])
  · have a:M = x:=min_eq_right (by omega)
    simp only[g,decide_false,y1a,ite_false]
    exact wi (QM y1f KF Kt 1 Q9 (us M) (by dsimp only[us];rw[update_self,a];exact hx)
      (by dsimp only[us];rw[uN 3 9,update_self,a,Nat.sub_self])
        ⟨fun _=>by dsimp only[us];rw[update_self,uN 2 9,uN 2 3,update_self,a];omega,nofun⟩)
        (by simp[us,a,WN (show x ≤ j by omega),
        KH 2 9,KH 3 9,KH 3 2,KK hT,KK hJ])
private def Z4 (p : ℕ) : k5 (10 + p) Bool Unit :=
  let a:=tJ p;let b:=tB p;let sc:=KW p
  let c:=k6 (wr fun _=>kY (.isZero a)) (k6 (kM _ Prod.swap Prod.swap) (k6 (Kh
  fun zj=>if zj then kM _ (fun _=>()) (fun _=>true) else K1 b) (k6 (kM _ Prod.fst
  (fun z=>(z,()))) (K1 a))))
  k6 (Qt fun ok=>if ok then Qp a sc b 0 else Qp b sc a 2)
    (k6 (K1 a) (WX sc c (k6 (KN sc) (k6 (ku (.inc a)) (ku (.inc b))))))
private lemma jf (p : ℕ) {j x W : ℕ} (hj : j ≤ W) (hx : x ≤ W) (u : W6 p) (hJ : u Kt = j)
  (hB : u KF = if j ≤ x then x - j else x) (hT : u y1f = 0) : ki (by omega) (Z4 p) W
  (decide (j ≤ x)) u () (update u KF x) 0 (56 * (min j x + 1)):=by
  have hk:2 ≤ 10 + p:=by omega
  set M:=min j x;let um:=update (update (update u KF (x - M)) Kt (j - M)) y1f M
  let a t:=update (update (update u KF (x - M + t)) Kt (j - M + t)) y1f (M - t)
  refine ((Qq (fun b=>by cases b<;>exact we _ _ _) (decide (j ≤ x)) (v:=um)
    (hi:=(M + 1) * 23) ?_).seq ((K7 hk Kt _ um (decide_eq_decide.mpr
      (by dsimp only[um];rw[uN 2 9,update_self];omega))).seq
      (wi (wH y1f (wz (Kl _)) M a (he:=8)
      (hb:=15) (fun t _=>?_) (fun _ _=>by dsimp only[a];rw[update_self];omega)
      (by dsimp only[a];rw[update_self,Nat.sub_self]) fun t _ =>
      (Kj hk y1f Ki _ (by dsimp only[a];rw[update_self];omega)).seq ((K5 hk Kt Ki _
        (by rw[uN 2 9];dsimp only[a];rw[uN 2 9,update_self];omega)).seq
        (wi (K5 hk KF Ki _
        (by rw[uN 3 2,uN 3 9];dsimp only[a];rw[uN 3 9,uN 3 2,update_self];omega))
         (by simp[a,add_assoc,
          show M - t - 1 = M - (t + 1) by omega,KH 2 9,KH 3 9,KH 3 2]))))
            (by simp[a,WN (show M ≤ j by omega),WN (show M ≤ x by omega),
        KH 3 9,KH 2 9,KH 3 2,KK hT,KK hJ])))).z (by omega)
  · by_cases g : j ≤ x
    · have d:M = j:=min_eq_left g;have e:u KF = x - j:=by simp[hB,g]
      simp only[g,decide_true,ite_true]
      exact (wi (QM Kt y1f KF 0 Q9 u (hJ ▸ hj) hT ⟨nofun,nofun⟩)
        (by simp[um,d,hJ,e])).z (by rw[hJ,d])
    · have d:M = x:=min_eq_right (by omega);have e:u KF = x:=by simp[hB,g]
      simp only[g,decide_false,y1a,ite_false]
      exact (wi (QM KF y1f Kt 2 Q9 u (e ▸ hx) hT
        ⟨nofun,fun _=>by omega⟩) (by simp[um,d,hJ,e,KH 2 3])).z (by rw[e,d])
  · set c:=decide (a t Kt = 0)
    refine ((KI (fun _ : Bool=>kQ _) (decide (t = 0)) (Ks hk Kt (a t))).seq
      ((kZ hk Prod.swap Prod.swap _ _ rfl).seq
        ((show ki hk _ W (c,decide (t = 0)) (a t) (c,()) (a t) 0 2 from ?_).seq
          ((kZ hk Prod.fst (fun z=>(z,())) (c,()) _ rfl).seq
            (K7 hk Kt c _ rfl))))).z le_rfl
    by_cases cz : a t Kt = 0
    · have f:t = 0:=by dsimp only[a] at cz;rw[uN 2 9,update_self] at cz;omega
      simp only[c,decide_eq_true cz,f,decide_true];exact Wd (wJ _)
        ((kZ hk (fun _ : Bool=>()) (fun _=>true) true _ rfl).z (show 1 ≤ 2 by omega))
    · simp only[c,decide_eq_false cz];exact wW (kN _ _ _) (K7 hk KF _ _
        (decide_eq_decide.mpr (by
          dsimp only[a] at cz ⊢;rw[uN 2 9,update_self] at cz
          rw[uN 3 9,uN 3 2,update_self];omega)))
private def Zb (p q : ℕ) (rev : Bool) : q7 p := k6 (KP KF y1f (Wc q
  (if rev then k6 (kY (.div2 wA)) (kM _ (fun _=>()) (fun _=>false))
   else ku (.double wA)))) (Qp y1f KF wA 0)
private lemma ja (p q : ℕ) {j m : ℕ} (hm : m < j) (hW : m ≤ 2 ^ (q * j)) (rev : Bool) (u : W6
  p) (hB : u KF = m) (hT : u y1f = 0) (ho : u wA = if rev then 2 ^ (q * m) else 1) :
  ki (by omega) (Zb p q rev) (2 ^ (q * j)) () u () (update u wA (if rev then 1 else 2 ^
  (q * m))) 0 ((m + 1) * (7 * q + 42)):=by
  have hk:2 ≤ 10 + p:=by omega
  let us t:=update (update (update u KF (m - t)) y1f t) wA
    (2 ^ (q * if rev then m - t else t))
  have d1:=(je (W:=2 ^ (q * j)) (hi:=q * 7 + 1) (B:=Wc q (if rev then k6
    (kY (.div2 wA)) (kM _ (fun _=>()) (fun _=>false)) else ku (.double wA)))
    KF y1f ⟨Ki,Ki,w4⟩ m hW us
    (fun _ _=>⟨by dsimp only[us];rw[uN 3 4,uN 3 9,update_self],
        by dsimp only[us];rw[uN 9 4,update_self]⟩) fun t ht=>by
      set um:=update (update (us t) KF (m - (t + 1))) y1f (t + 1)
      have b:∀ x,x = (2 ^ (q * if rev then m - t else t)) → update um wA x = um :=
        fun _ h=>KK (by dsimp only[um,us];rw[uN 4 9,uN 4 3,update_self,h])
      have d:∀ x,update um wA x =
          update (update (update u KF (m - (t + 1))) y1f (t + 1)) wA x:=fun _=>by
        simp only[um,us,KH 9 4,KH 3 4,KH 9 3,update_idem]
      cases rev<;>simp only[y1a,ite_false,ite_true] at b ⊢
      · exact ((WC q (kD _) (fun k=>update um wA (2 ^ (q * t + k))) (fun k _ =>
          wi (Ql hk wA Ki _ (by simp[y1b]) (by
            rw[update_self,← pow_succ']
            exact wl (by
              have:=W4 q (show t + 1 ≤ j by omega);rw[Nat.mul_succ] at this;omega)))
            (by simp[← pow_succ',add_assoc]))).eq rfl (b _ rfl) rfl
          (by rw[d,← Nat.mul_succ];rfl)).z (by omega)
      · exact ((WC (W:=2 ^ (q * j)) q (wz (kQ _))
          (fun k=>update um wA (2 ^ (q * (m - t) - k))) (fun k _=>by
            have:=QK q (show 1 ≤ m - t by omega)
            have c:2 ^ (q * (m - t) - k) = 2 * 2 ^ (q * (m - t) - (k + 1)):=by
              conv_lhs=>rw[show q * (m - t) - k = q * (m - t) - (k + 1) + 1 by omega,pow_succ']
            exact wi ((wS hk wA Ki _ (by simp[y1b])).seq
              (kZ hk (fun _ : Bool=>()) (fun _=>false) _ _ (by simp[c])))
                (by simp[c]))).eq rfl (b _ rfl) rfl
          (by rw [d, show q * (m - t) - q = q * (m - (t + 1)) by
                rw[show m - t = m - (t + 1) + 1 by omega,Nat.mul_succ];omega];simp[us])).z
          (by omega)).eq rfl
    (show us 0 = u by cases rev<;>simp only[y1a,ite_false,ite_true] at ho ⊢ <;>
      simp[us,KK ho,KK hT,KK hB]) rfl rfl
  have a:us m = update (update (update u wA (if rev then 1 else 2 ^ (q * m))) KF 0)
      y1f m:=by cases rev<;>simp only[us,Nat.sub_self,ite_true,ite_false,y1a,KH 3 4,
        KH 9 4,mul_zero,pow_zero]
  exact (d1.seq (wi (QM y1f KF wA 0 Q9 (us m) (by rw[a,update_self];exact hW)
    (by rw[a,uN 3 9,update_self]) ⟨nofun,nofun⟩) (show _ = update u wA _ by
      simp only[a,uN 4 9,
        uN 4 3,update_self,
        KH 9 4,KH 3 4,KH 9 3,update_idem]
      rw[KH 4 3,KK hB,KH 4 9,KK hT];rfl))).z
    (show _ ≤ (m + 1) * (7 * q + 42) by rw[a,update_self];linarith)
private def Q4 (p q : ℕ) : ∀ k, k ≤ p → q7 p
  | 0, _ => k6 (ku (.inc wA)) (k6 (Zb p q false)
  (k6 (Z7 qg wA (ku (.bounce (tW p)))) (k6 (Zb p q true) (KN wA))))
  | k + 1, _ => k6 (Z9 p) (k6 (Qt fun ok =>
      if ok then Z7 (za p ⟨k, by omega⟩) (tW p) (Q4 p q k (by omega))
      else Q4 p q 0 (by omega)) (Z4 p))
private lemma Z3 (p q : ℕ) (hq : 1 ≤ q) {j : ℕ} (hj : j ≤ 2 ^ (q * j)) :
    ∀ k (kP : k ≤ p) {x : ℕ}, x < (k + 1) * j → x ≤ 2 ^ (q * j) → ∀ u : W6 p, u Kt = j →
      u KF = x → (∀ i : Fin (10 + p), 4 ≤ i.1 → i.1 < 10 + k → u i = 0) →
      ki (by omega) (Q4 p q k kP) (2 ^ (q * j)) () u () u (2 * 2 ^ (q * (x + j)))
        (32 ^ (k + 2) * 2 ^ (q * (x + 1)))
  | 0, _, x, hx, xW, u, _, hB, hz => by
    have hk:2 ≤ 10 + p:=by omega
    rw[zero_add,one_mul] at hx;set R:=2 ^ (q * x);let e:=update u wA R
    have h:=hz wA Ki Ki;have hT:=hz y1f Ki Ki
    have o:2 ≤ 2 ^ q:=(by have:=wl hq;omega)
    have hcr:=j9 hk qg wA Ki (wh w4) y1b (wl
      (W4 q hx.le)) e ((uN 5 4).trans (hz qg Ki Ki))
      (update_self ..) fun _ _=>qG hk _
    unfold Q4;refine ((K5 hk wA Ki u (h ▸ y1b)).seq ((wi (ja p q hx xW
      false _ ((uN 3 4).trans hB) ((uN 9 4).trans hT) (by rw[update_self,h];rfl))
      (update_idem ..)).seq (hcr.seq ((ja p q hx xW true e ((uN 3 4).trans hB)
      ((uN 9 4).trans hT) (update_self ..)).seq (wi (Kj hk wA Ki _
        (by rw[update_self];simp only[le_rfl,ite_true]))
        (show _ = u by
          dsimp only[e];simp only[update_self,ite_true,update_idem,Nat.sub_self]
          exact KK h)))))).mono (show 2 * 2 ^ (q * (x + j)) ≤ _ by
          dsimp[R];rw[← mul_left_comm,← pow_add,← Nat.mul_add];omega) ?_
    have:=Q3 (x.lt_two_pow_self.trans_le (wl (qM x hq)))
      (show 7 * q + 42 ≤ 49 * 2 ^ q by have:=q.lt_two_pow_self;omega)
    rw[show 2 ^ (q * (x + 1)) = 2 ^ q * R by rw[Nat.mul_succ,add_comm,pow_add]]
    have:1 ≤ R:=y1b;have eR:R * (49 * 2 ^ q) = 49 * (2 ^ q * R):=by rw[Nat.mul_comm R,
      Nat.mul_assoc]
    have hR:=Wk R o;dsimp only[R,Nat.succ_eq_add_one] at *;omega
  | k + 1,kP,x,hx,xW,u,hJ,hB,hz=>by
    have hk:2 ≤ 10 + p:=by omega
    set W:=2 ^ (q * j);set Y:=2 ^ (q * (x + 1))
    have hT:=hz y1f Ki (by dsimp;omega)
    have n:min j x + 1 ≤ Y:=(Nat.succ_le_succ (min_le_right j x)).trans
      (x.lt_two_pow_self.trans_le (wl (le_trans (by omega) (Nat.le_mul_of_pos_left _ hq))))
    have:1 ≤ Y:=y1b
    have m:32 ^ 2 ≤ 32 ^ (k + 2):=Nat.pow_le_pow_right (by omega) (by omega)
    let c:=update u KF (if j ≤ x then x - j else x)
    have f:∀ i:Fin (10 + p),4 ≤ i.1 → i.1 < 10 + (k + 1) → c i = 0:=fun i a b=>by
      dsimp[c];rw[update_of_ne (wh (by dsimp;omega))];exact hz i a b
    unfold Q4
    refine (((jm p hj xW u hJ hB hT).z (W4 50 n)).seq ((Qq ?_ (decide (j ≤ x)) (u:=c)
      (v:=c) (lo:=2 * 2 ^ (q * (x + j))) (hi:=25 * (32 ^ (k + 2) * Y)) ?_).seq
      ((wi (jf p hj xW c ((uN 2 3).trans hJ) (update_self ..)
        (f _ (by simp) (by dsimp;omega)))
        (show _ = u by simp[c,KK hB])).z (W4 56 n)))).mono
      (show 2 * 2 ^ (q * (x + j)) ≤ _ by omega)
      (show _ ≤ 32 ^ (k + 3) * Y by rw[pow_succ' 32 (k + 2),mul_assoc];linarith [Wk Y m])
    · intro b;cases b;· unfold Q4;exact wz (kD _)
      · exact wz (w5 (wz (kN _ _ _)))
    by_cases g : j ≤ x
    · simp only[g,decide_true,ite_true];let d:=za p ⟨k,kP⟩
      refine ⟨wz (w5 (wz (kN _ _ _))),fun oK =>
        ((j9 hk d (tW p) (by dsimp[d];omega) (wh (by dsimp[d];omega)) oK.1 le_rfl c
          (f d (by dsimp[d];omega) (by dsimp[d];omega)) oK.2.2.1 fun _ _ =>
          Z3 p q hq hj k (by omega) (x:=x - j) (by rw[Nat.add_one_mul] at hx;omega)
            (by omega) _ (by rw[update_of_ne (wh (by dsimp[d];omega))];exact (uN 2 3).trans hJ)
            (by rw[update_of_ne (wh (by dsimp[d];omega))];dsimp only[c]
                rw[update_self,if_pos g]) fun i a b=>by
              rw[update_of_ne (wh (by dsimp[d];omega))];exact f i a (by omega)).mono
          (by rw[WN g,← mul_left_comm,← pow_add,← Nat.mul_add,add_comm j]) ?_).2 oK⟩
      set z:=32 ^ (k + 2) * 2 ^ (q * (x - j + 1));have:0 < z:=by positivity
      refine (W4 W (show z + 24 ≤ 25 * z by omega)).trans_eq ?_
      rw[← show W * 2 ^ (q * (x - j + 1)) = Y by
        dsimp[W,Y];rw[← pow_add,← Nat.mul_add];congr 2;omega];dsimp[z];ring
    · simp only[g,decide_false,y1a,ite_false]
      exact (show c = u by simp[c,g,KK hB]) ▸ (Z3 p q hq hj 0 (by omega) (by omega) xW u
        hJ hB fun i a _=>hz i a (by omega)).mono le_rfl
        (by rw[← mul_assoc];exact Wk Y (by omega))
private lemma y0k (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : ∃ R : q7 p, R.Clean ∧ ∀ {j b}, j + 1 ≤
  b → b < (p + 1) * j → j + 1 ≤ 2 ^ (q * (b - j)) → (p + 1) * j ≤ 2 ^ (q * j) → ∀ u : W6 p,
  u Kt = j → u KF = b → (∀ i : Fin (10 + p), 4 ≤ i.1 → u i = 0) →
  ki (by omega) R (2 ^ (q * j)) () u () u (2 ^ (q * b)) (32 ^ (p + 3) * 2 ^ (q * (b - j + 1)))
 :=by
  refine ⟨k6 (Z9 p) (k6 (kM _ (fun _=>()) (fun _=>true)) (k6 (Q4 p q (p - 1) (by
    omega)) (k6 (kM _ (fun _=>true) (fun _=>())) (Z4 p)))),wz (wz (w5
    (wz (kN _ _ _)))),fun {j b} bJ bP jQ pJ u hJ hB hz=>?_⟩
  have d:j ≤ b:=by omega
  have e:j ≤ 2 ^ (q * j):=le_trans (Nat.le_mul_of_pos_left _ (by omega)) pJ
  have hT:=hz y1f Ki;let c:=update u KF (b - j)
  refine (((jm p e (bP.le.trans pJ) u hJ hB hT).eq rfl rfl (decide_eq_true d)
    (by simp[c,d])).seq ((kZ (by omega) (fun _ : Bool=>()) (fun _=>true) true c
      rfl).seq ((Z3 p q hq e (p - 1) (by omega)
      (by rw[WN hp];rw[Nat.add_one_mul] at bP;omega)
      (by omega) c ((uN 2 3).trans hJ) (update_self ..) fun i a _=>by
        dsimp[c];rw[update_of_ne (wh (by dsimp;omega))];exact hz i a).seq
      ((kZ (by omega) (fun _ : Unit=>true) (fun _=>()) () c rfl).seq
        ((jf p e (bP.le.trans pJ) c ((uN 2 3).trans hJ) (by dsimp only[c];rw[update_self,if_pos d])
          ((uN 9 3).trans hT)).eq (decide_eq_true d) rfl rfl
          (by simp[c,KK hB])))))).mono (by rw[WN d];omega) ?_
  have z1:min j b + 1 ≤ 2 ^ (q * (b - j + 1)) :=
    (min_eq_left d).symm ▸ jQ.trans (wl (W4 q (by omega)))
  have z2:0 < 32 ^ (p + 1):=by positivity
  rw[show p - 1 + 2 = p + 1 by omega,pow_succ 32 (p + 2),pow_succ 32 (p + 1)]
  nlinarith only [z1,z2,(y1b : 1 ≤ 2 ^ (q * (b - j + 1)))]
private lemma Za {M : ℕ} {f : ℕ → ℕ} (h : IsUnitWeightReversibleRealizableGrowthWithWeight M f ∧
  IsRadiusOneReversibleRealizableGrowth f) : IsUnitWeightReversibleRealizableGrowth f ∧
  IsRadiusOneReversibleRealizableGrowth f :=
  ⟨let ⟨A,a,b,c,d,w,o,x,e,g,i,j,k,l⟩:=h.1
  ⟨A,a,b,c,d,w,o,x,e,g,i,j,by simp[k],l⟩,h.2⟩
private lemma y0r {K : ℕ} {Q : Type} (hK : 0 < K) (sp : kO K Q) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (q j0 Cs : ℕ) (q1 : 1 ≤ q) (sF : ℕ → RTState K Q)
    (hst : ∀ j, j0 ≤ j → ∃ T : ℕ, (2 : ℝ) ^ ((q : ℝ) * (j / r - 2)) ≤ T ∧
  (T : ℝ) ≤ Cs * (2 : ℝ) ^ ((q : ℝ) * (j / r + 2)) ∧ 1 ≤ T ∧
  kU sp hK (sF j) (sF (j + 1)) T (2 ^ (q * j)) (2 ^ (q * (j + 1)))) :
    (∀ t, let s := ((kL sp)^[t]) (sF j0)
  s.pos ⟨0,hK⟩ = 0 ∧ 0 ≤ s.sh ∧ s.sh ≤ kG s ∧ (∀ i,0 ≤ s.pos i) ∧ 1 ≤ kG s) ∧
      AsympEquiv (powerGrowth r) (fun t=>kG (((kL sp)^[t]) (sF j0))):=by
  choose Ts hlo hhi e9 rn using fun k=>hst (j0 + k) (by omega)
  let cm k:=∑ i ∈ range k,Ts i;have cs:∀ k,cm (k + 1) = cm k + Ts k:=sum_range_succ Ts
  have p:∀ k,k ≤ cm k ∧ ((kL sp)^[cm k]) (sF j0) = sF (j0 + k):=fun k=>by
    induction k with
    | zero=>exact ⟨le_rfl,rfl⟩
    | succ k ih=>exact ⟨by have:=e9 k;rw[cs];omega,
        by rw[cs,add_comm,iterate_add_apply,ih.2,← add_assoc];exact (rn k).1⟩
  let w t:=((kL sp)^[t]) (sF j0)
  have o:∀ t,∃ k,cm k ≤ t ∧ t < cm (k + 1) ∧
      ((w t).pos ⟨0,hK⟩ = 0 ∧ 0 ≤ (w t).sh ∧ (w t).sh ≤ kG (w t) ∧
        (∀ i,0 ≤ (w t).pos i) ∧ 1 ≤ kG (w t)) ∧
      2 ^ (q * (j0 + k)) ≤ kG (w t) ∧ kG (w t) ≤ 2 ^ (q * (j0 + k + 1)):=fun t=>by
    have ⟨k,ha,hb⟩:∃ k,cm k ≤ t ∧ t < cm (k + 1):=by
      have:∀ m,t < cm m → ∃ k,cm k ≤ t ∧ t < cm (k + 1):=fun m=>by
        induction m with
        | zero=>exact (absurd · t.not_lt_zero)
        | succ m ih=>exact fun h=>if g : cm m ≤ t then ⟨m,g,h⟩ else ih (lt_of_not_ge g)
      exact this (t + 1) (t.lt_succ_self.trans_le (p _).1)
    have s:=(rn k).2 (t - cm k) (by rw[cs] at hb;omega)
    have y:w t = ((kL sp)^[t - cm k]) (sF (j0 + k)):=by
      dsimp[w];rw[← (p k).2,← iterate_add_apply,WN ha]
    exact ⟨k,ha,hb,y ▸ ⟨⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,y1b.trans s.2.2.2.2.1⟩,
      s.2.2.2.2.1,by rw[add_assoc];exact s.2.2.2.2.2⟩⟩
  have b:0 < (2 : ℝ) ^ ((q : ℝ) / r) - 1 :=
    sub_pos.mpr (one_lt_rpow one_lt_two (div_pos (by positivity) hr0))
  let D:ℝ:=Cs * 2 ^ (2 * (q : ℝ)) / (2 ^ ((q : ℝ) / r) - 1) + 1;have z : 0 < D:=by
    positivity
  have B:∀ k,(cm k : ℝ) ≤ D * 2 ^ ((q : ℝ) * (j0 + k : ℕ) / r):=fun k=>by
    induction k with
    | zero=>rw[show cm 0 = 0 from rfl,Nat.cast_zero];positivity
    | succ k ih =>
      have hk:=hhi k
      rw[show (q : ℝ) * ((j0 + k : ℕ) / r + 2) = q * (j0 + k : ℕ) / r + 2 * q by ring,
        rpow_add two_pos] at hk
      have d:D + Cs * 2 ^ (2 * (q:ℝ)) ≤ D * 2 ^ ((q : ℝ) / r):=by
        linarith [show (D - 1) * (2 ^ ((q : ℝ) / r) - 1) = _ by
          simpa [D] using div_mul_cancel₀ _ b.ne']
      rw[cs,Nat.cast_add,show (q : ℝ) * (j0 + (k + 1) : ℕ) / r =
        q * (j0 + k : ℕ) / r + q / r by push_cast;ring,rpow_add two_pos]
      linarith [mul_le_mul_of_nonneg_right d (rpow_nonneg zero_le_two (q * (j0 + k : ℕ) / r))]
  let a:=max 2 ⌈max (2 * D ^ r * 2 ^ q) (2 ^ (q * (j0 + 4)) * 2)⌉₊
  have f:0 < a:=by positivity
  have A:(2 : ℝ) ≤ a:=by exact_mod_cast le_max_left 2 _
  have x:max (2 * D ^ r * 2 ^ q) (2 ^ (q * (j0 + 4)) * 2) ≤ a :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have v:∀ n : ℕ,(n : ℝ) ^ r ≤ powerGrowth r n ∧ (powerGrowth r n : ℝ) ≤ n ^ r + 1:=fun n =>
    by unfold powerGrowth;rw[add_comm (1 : ℝ)];exact
      ⟨by rw[Nat.floor_add_one (rpow_nonneg n.cast_nonneg r)]
          push_cast;exact (Nat.lt_floor_add_one _).le,
       Nat.floor_le (by positivity)⟩
  refine ⟨fun t=>let ⟨_,_,_,g,_⟩:=o t;g,a,a,f,f,fun t=>?_,fun t=>?_⟩
  · rcases o (a * t) with ⟨k,_,hb,_,f0,_⟩
    have h1:=rpow_le_rpow (by positivity) ((Nat.cast_le.mpr hb.le).trans ((B (k + 1)).trans_eq
      (by rw[← rpow_natCast,← rpow_mul zero_le_two];congr 2;push_cast;ring :
        _ = D * ((2 : ℝ) ^ (q * (j0 + k + 1))) ^ (1 / r)))) hr0.le
    rw[Nat.cast_mul,mul_rpow a.cast_nonneg t.cast_nonneg,
      mul_rpow z.le (rpow_nonneg (pow_nonneg zero_le_two _) _),
      ← rpow_mul (pow_nonneg zero_le_two _),one_div_mul_cancel hr0.ne',rpow_one,
      show q * (j0 + k + 1) = q + q * (j0 + k) by rw[Nat.mul_succ];omega,pow_add] at h1
    have e:(0:ℝ) < a ^ r:=rpow_pos_of_pos (Nat.cast_pos.mpr f) r
    have d:=((le_max_left _ _).trans x).trans
      (le_mul_of_one_le_right a.cast_nonneg (one_le_rpow (by linarith only [A]) hr0.le))
    have:(1 : ℝ) ≤ 2 ^ (q * (j0 + k)):=one_le_pow₀ one_le_two
    have h0:(0:ℝ) ≤ 2 ^ (q * (j0 + k)):=pow_nonneg zero_le_two _
    exact Nat.cast_le (α:=ℝ).mp (((v t).2.trans (le_of_mul_le_mul_left
      (show a ^ r * ((t : ℝ) ^ r + 1) ≤ a ^ r * (a * 2 ^ (q * (j0 + k))) by
        linarith [mul_le_mul_of_nonneg_right d h0,mul_le_mul_of_nonneg_left this e.le,
          mul_le_mul_of_nonneg_right A (mul_nonneg e.le h0)]) e)).trans
      (by rw[Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast f0) (by positivity)))
  · rcases o t with ⟨k,ha,_,_,_,f1⟩
    have u:∀ m ≤ q * (j0 + 4),(2:ℝ) ^ m ≤ a:=fun m hm=>(by exact_mod_cast wl hm : (2
      : ℝ) ^ m ≤ 2 ^ (q * (j0 + 4))).trans (by linarith [(le_max_right _ _).trans x,(by
      positivity : (0 : ℝ) ≤ 2 ^ (q * (j0 + 4)))])
    refine Nat.cast_le (α:=ℝ).mp ((Nat.cast_le.mpr f1).trans ?_);rw[Nat.cast_mul]
    rcases k with _ | k
    · have:(0 : ℝ) ≤ (a * t : ℕ) ^ r:=by positivity
      exact (Nat.cast_pow (α:=ℝ) 2 _ ▸ u _ (W4 q (by omega))).trans (le_mul_of_one_le_right
        (by positivity) (by exact_mod_cast Nat.floor_pos.mpr (by linarith)))
    · have ht:=rpow_le_rpow (by positivity)
        ((hlo k).trans (Nat.cast_le.mpr (show Ts k ≤ t by rw[cs] at ha;omega))) hr0.le
      rw[← rpow_mul zero_le_two,show (q : ℝ) * ((j0 + k : ℕ) / r - 2) * r =
        (q * (j0 + k) : ℕ) - 2 * q * r by have:=hr0.ne';push_cast;field_simp,
        rpow_sub two_pos,rpow_natCast] at ht
      have c:=((div_le_iff₀' (rpow_pos_of_pos two_pos _)).mp ht).trans (mul_le_mul_of_nonneg_right
        ((rpow_le_rpow_of_exponent_le one_le_two (by
          push_cast;exact mul_le_of_le_one_right (mul_nonneg zero_le_two q.cast_nonneg)
            hr1)).trans_eq (rpow_natCast 2 (2 * q))) (rpow_nonneg t.cast_nonneg r))
      rw[Nat.cast_pow,Nat.cast_ofNat,show q * (j0 + (k + 1) + 1) = 2 * q + q * (j0 + k) from
        by simp only[Nat.mul_add];omega,pow_add]
      exact ((mul_le_mul_of_nonneg_left c (pow_nonneg zero_le_two _)).trans_eq (by
        rw[← mul_assoc,← pow_add,show 2 * q + 2 * q = 4 * q by omega])).trans
        (mul_le_mul (u _ (by rw[Nat.mul_comm 4,Nat.mul_add];omega))
          ((rpow_le_rpow t.cast_nonneg
          (Nat.cast_le.mpr (qM t f)) hr0.le).trans (v _).1) (rpow_nonneg t.cast_nonneg r)
          a.cast_nonneg)
private lemma y0L {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {p c cl q Ca j0 j b : ℕ} (c1 : 1 ≤ c) (pR
  : 1 / r + 4 ≤ p) (qR : ((6 * cl + 8 : ℕ) : ℝ) / (1 / r - 1) ≤ q) (q2 : 2 ≤ q) (hjr : 6 / (1 / r
  - 1) ≤ j0) (jB : p + c + Ca + 32 ≤ j0) (hj : j0 ≤ j) (bL : (j : ℝ) / r - 2 ≤ b) (bH : (b : ℝ) ≤
  j / r + 2) : j + 1 ≤ b ∧ b < (p + 1) * j ∧ b < 2 ^ (c * j) ∧ j < 2 ^ (c * j) ∧ j + 1 ≤ 2 ^ (q * (b
  - j)) ∧ (3 * cl + 4) * j ≤ q * (b - j) ∧ (p + 2) * j ≤ 2 ^ (q * j):=by
  have e:0 < 1 / r - 1:=sub_pos.mpr ((one_lt_div hr0).mpr hr1)
  have h:(j : ℝ) * (1 / r - 1) = j / r - j:=by ring
  have jG:6 ≤ (j : ℝ) / r - j:=h ▸ (div_le_iff₀ e).mp (hjr.trans (by exact_mod_cast hj))
  have s:j + 1 ≤ b:=by exact_mod_cast (show ((j + 1 : ℕ) : ℝ) ≤ b by push_cast;linarith)
  have:(1 : ℝ) ≤ j:=by exact_mod_cast (show 1 ≤ j by omega)
  have i:b < (p + 1) * j:=by
    have:(j : ℝ) / r ≤ (p - 4) * j:=by
      simpa [div_eq_mul_inv,mul_comm] using
        mul_le_mul_of_nonneg_right (by linarith : 1 / r ≤ p - 4) (by positivity : (0 : ℝ) ≤ j)
    exact_mod_cast (show (b : ℝ) < ((p + 1) * j : ℕ) by push_cast;linarith)
  have o:∀ n,16 ≤ n → n * n < 2 ^ n:=fun n hn=>by
    induction n with
    | zero=>omega
    | succ n ih => rcases eq_or_lt_of_le (show 15 ≤ n by omega) with rfl | g; · norm_num
                   have:=ih g;have:=Nat.mul_le_mul_right n (show 3 ≤ n by omega)
                   rw[pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
  have f:∀ k m,k ≤ j → j ≤ m → k * j < 2 ^ m:=fun k m hk hm =>
    (Wk j hk).trans_lt ((o j (by omega)).trans_le (wl hm))
  have a:=mul_le_mul_of_nonneg_right ((div_le_iff₀ e).mp qR) (by positivity:(0 : ℝ) ≤ j)
  rw[mul_assoc,mul_comm (1 / r - 1),h] at a
  have d:(3 * cl + 4) * j ≤ q * (b - j):=Nat.cast_le (α:=ℝ).mp (by
    rw[Nat.cast_mul q,Nat.cast_sub (by omega : j ≤ b)];push_cast at a ⊢
    nlinarith [show (0 : ℝ) ≤ q from q.cast_nonneg])
  exact ⟨s,i,i.trans (f _ _ (by omega) (qM j c1)),
    j.lt_two_pow_self.trans_le (wl (qM j c1)),j.lt_two_pow_self.trans_le
    (wl (le_trans (Nat.le_mul_of_pos_left j (by omega)) d)),d,
    (f (p + 2) (q * j) (by omega) (Nat.le_mul_of_pos_left j (by omega))).le⟩
private lemma y02 (p q : ℕ) {j : ℕ} (a1 : j + 1 ≤ 2 ^ (q * j)) : ∃ T ≤ 7 * q * 2 ^ (q * (j + 1))
    + 1, RRuns (Wc q (ku (.double (tW p)))) (by omega) ()
      (fun i => if i.1 = 1 then ((2 ^ (q * j) : ℕ) : ℤ) else if i.1 = 2 then (j + 1 : ℕ) else 0) ()
      (fun i => if i.1 = 1 then ((2 ^ (q * (j + 1)) : ℕ) : ℤ) else if i.1 = 2 then (j + 1 : ℕ)
        else 0) T (2 ^ (q * j)) (2 ^ (q * (j + 1))):=by
  let b (u : ℕ) (i : Fin (10 + p)) : ℤ :=
    if i.1 = 1 then (2 ^ (q * j + u) : ℕ) else if i.1 = 2 then (j + 1 : ℕ) else 0
  have c:∀ u ≤ q,kk (by omega) (b u) (2 ^ (q * j)) (2 ^ (q * (j + 1))):=fun u _ =>
    have hl:2 ^ (q * j) ≤ 2 ^ (q * j + u):=wl (by omega)
    have hh:2 ^ (q * j + u) ≤ 2 ^ (q * (j + 1)):=wl (by rw[Nat.mul_succ];omega)
    ⟨rfl,fun _=>by dsimp[b];split_ifs<;>positivity,
      ⟨tW p,by dsimp[b];exact_mod_cast hl⟩,
      fun _ => by dsimp [b]; split_ifs; · exact_mod_cast hh
                  · exact_mod_cast a1.trans (hl.trans hh)
                  · positivity⟩
  suffices ∀ m ≤ q,∃ T ≤ 7 * m * 2 ^ (q * (j + 1)) + 1,RRuns (Wc m (ku (.double (tW p))))
      (by omega) () (b (q - m)) () (b q) T (2 ^ (q * j)) (2 ^ (q * (j + 1))) by
    simpa only [q.sub_self,b,add_zero,← Nat.mul_succ] using this q le_rfl
  intro m;induction m with
  | zero=>exact fun _=>⟨1,by simp,⟨fun M E=>by
      have r:=KD M (E.h_op ()) (K3 E () false () _ rfl rfl) (c q le_rfl)
      rw[E.h_next () false] at r;exact q.sub_zero ▸ r⟩⟩
  | succ m ih =>
    intro hm;rcases ih (Nat.le_of_succ_le hm) with ⟨Tm,f4,rm⟩;set u:=q - (m + 1)
    have h2:2 * 2 ^ (q * j + u) ≤ 2 ^ (q * (j + 1)) :=
      pow_succ' 2 _ ▸ wl (by rw[Nat.mul_succ];omega)
    refine ⟨1 + 6 * 2 ^ (q * j + u) + Tm,by
      have:=@y1b (q * (j + 1))
      rw[Nat.mul_add,Nat.add_mul];omega,
      Ky (WL m (kD _)) ⟨fun M E=>?_⟩ rm⟩
    have r:=w8 M (wh w4) (E.h_op ()) y1b rfl h2
      (K3 E () false () _ rfl rfl) (c u (by omega))
    have hn:=E.h_next () false;dsimp[ku] at hn r
    rwa [hn,show update (b u) (tW p) (2 * (2 : ℤ) ^ (q * j + u)) = b (q - m) from funext fun i =>
      by rw[show q - m = u + 1 by omega];by_cases a : i.1 = 1
         · simp[b,show i = tW p from Fin.ext a,← add_assoc,pow_succ']
         · simp[b,a,show i ≠ tW p from mt (congrArg Fin.val) a]] at r
private lemma y0K {r : ℝ} {p c cl Z q Ca j b T1 T2 T3 T4 T5 : ℕ} (hj : p + c + Ca + 32 ≤ j)
  (cL : c + 16 ≤ cl) (cA : 61200 * (Z + 2) ≤ Ca) (bJ : j + 1 ≤ b)
  (qE : (3 * cl + 4) * j ≤ q * (b - j)) (bL : (j : ℝ) / r - 2 ≤ b) (bH : (b : ℝ) ≤ j / r + 2)
  (mT : max T1 T3 ≤ 10200 * (2 ^ (cl * j) + c * j + 3) * (Z + 2) * (2 ^ (cl * j) + 2) * 2 ^ (q * j))
  (f5 : 2 ^ (q * b) ≤ T2) (f6 : T2 ≤ 32 ^ (p + 3) * 2 ^ (q * (b - j + 1)) * 2 ^ (q * j))
  (t4 : T4 ≤ 5 * 2 ^ (q * j)) (t5 : T5 ≤ 7 * q * 2 ^ (q * (j + 1)) + 1) :
  let T := T1 + (T2 + (T3 + (T4 + T5))); (2 : ℝ) ^ ((q : ℝ) * (j / r - 2)) ≤ T ∧
    (T : ℝ) ≤ (((32 ^ (p + 3) + 40) * 2 ^ q : ℕ) : ℝ) * 2 ^ ((q : ℝ) * (j / r + 2)) ∧ 1 ≤ T:=by
  intro T;set W:=2 ^ (q * j);set a:=2 ^ (cl * j);set B:=2 ^ (q * b)
  have:c * j + 3 ≤ a:=Nat.lt_two_pow_self.le.trans (wl (by
   have:=Nat.mul_le_mul_right j (show c + 3 ≤ cl by omega)
   rw[Nat.add_mul] at this;have:=Nat.le_mul_of_pos_right 3 (by omega : 0 < j);omega))
  have:1 ≤ a:=y1b;have : 1 ≤ B:=y1b
  have h1:max T1 T3 ≤ B:=mT.trans ((Wk W ((Q3 (Wk _ (W4 _ (show _ ≤ 2 * a by omega)))
    (show _ ≤ 3 * a by omega)).trans (show _ ≤ 2 ^ (q * (b - j)) by
      have:=Wk (a * a) cA
      have:Ca * (a * a) ≤ 2 ^ (q * (b - j)):=(Wk (a * a)
        ((show Ca ≤ 4 * j by omega).trans Nat.lt_two_pow_self.le)).trans (by
          dsimp[a];rw[← pow_add,← pow_add]
          exact wl ((by rw[Nat.add_mul,Nat.mul_assoc];omega : _ ≤ (3 * cl + 4) * j).trans qE))
      linarith [show 10200 * (2 * a) * (Z + 2) * (3 * a) = 61200 * (Z + 2) * (a * a) by
        ring]))).trans_eq (by dsimp[W,B];rw[← pow_add,← Nat.mul_add,WN (by omega)]))
  rw[mul_assoc,show 2 ^ (q * (b - j + 1)) * W = 2 ^ q * B by
    dsimp[W,B];rw[← pow_add,← pow_add,Nat.mul_succ];congr 1
    rw[add_right_comm,← Nat.mul_add,WN (by omega),add_comm]] at f6
  have:T4 ≤ 5 * B:=t4.trans (W4 5 (wl (W4 q (by omega))))
  have:=Q3 (le_of_lt q.lt_two_pow_self) (wl (W4 q bJ))
  have:B ≤ 2 ^ q * B:=qM _ (by positivity)
  have hhi:T ≤ (32 ^ (p + 3) + 40) * 2 ^ q * B:=by
    have:=(le_max_left T1 T3).trans h1;have:=(le_max_right T1 T3).trans h1
    rw[mul_assoc 7] at t5;rw[mul_assoc,Nat.add_mul];dsimp only[B] at *;omega
  have d {x y:ℝ} (g : x ≤ y) : (2 : ℝ) ^ ((q : ℝ) * x) ≤ 2 ^ ((q : ℝ) * y) :=
    rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left g (by positivity))
  have e:(B : ℝ) = 2 ^ ((q : ℝ) * b):=by
    dsimp[B];rw[Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast];push_cast;rfl
  exact ⟨(d bL).trans (e ▸ Nat.cast_le.mpr (by omega)),((Nat.cast_le.mpr hhi).trans_eq
    (Nat.cast_mul ..)).trans (mul_le_mul_of_nonneg_left (e.trans_le (d bH)) (by positivity)),
    by omega⟩
private lemma y0o (mn : Monotone (powerGrowth 0)) : IsUnitWeightReversibleRealizableExponent 0
  ∧ IsRadiusOneReversibleRealizableExponent 0:=by
  let f : kj 2 Unit:=⟨fun _=>.nop,fun _ _=>(),fun _ _=>((),false),fun _=>none⟩
  let S:=f.compile (by omega);let s0:=ka () fun i : Fin 2=>if i.1 = 0 then 0 else 1
  have h1:kU S (by omega) s0 s0 1 1 1:=KD f rfl rfl ⟨rfl,
    fun _=>by dsimp;split_ifs<;>omega,⟨1,le_rfl⟩,fun _=>by dsimp;split_ifs<;>omega⟩
  have hr t:kU S (by omega) s0 s0 t 1 1 :=
    Nat.rec (Kd _ _ (h1.2 0 (by omega))) (fun _ g=>k7 g h1) t
  have hw t:=let s:=(hr t).2 t le_rfl;le_antisymm s.2.2.2.2.2 s.2.2.2.2.1
  have hp n:powerGrowth 0 n = 2:=by simp[powerGrowth,show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) from
    one_add_one_eq_two]
  exact Za (S.realizes (by omega) s0 _ mn (fun t=>let ⟨a,b,c,d,e,_⟩:=(hr t).2 t le_rfl
    ⟨a,b,c,d,e⟩) ⟨2,1,by omega,by omega,fun _=>by simp[hw,hp],
      fun _=>by simp[hw,hp]⟩)
private lemma k8 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : IsExpSpaceReal r) :
    IsUnitWeightReversibleRealizableExponent r ∧ IsRadiusOneReversibleRealizableExponent r:=by
  have H:Monotone (powerGrowth r):=fun _ _ g=>Nat.floor_mono
    (add_le_add_right (Real.rpow_le_rpow (by positivity) (by exact_mod_cast g) hr0) 1)
  rcases eq_or_lt_of_le hr0 with rfl | hr0';· exact y0o H
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · exact Za (by simpa using Km 2 (by omega))
  rcases KE hr0' hr1' hr with ⟨M,c,c1,n0,hM⟩
  rcases (⟨⌈1 / r⌉₊ + 4,by omega,by have:=Nat.le_ceil (1 / r);push_cast;linarith⟩ :
    ∃ p : ℕ,1 ≤ p ∧ 1 / r + 4 ≤ p) with ⟨p,hp1,pR⟩
  let Z:=(M.numSyms + 4).size + 2;have Q:2 ≤ Z:=by omega
  have B:M.numSyms + 4 ≤ 2 ^ Z:=((M.numSyms + 4).lt_size_self.trans
    (Nat.pow_lt_pow_right (by omega) (by dsimp[Z];omega))).le
  let u:=(M.numStates + 2).size;let k:=u + 4 + (Z + 4) * (3 * c + 4)
  have cL:c + 16 ≤ k:=by
    dsimp[k];rw[Nat.add_mul,Nat.mul_add 4];omega
  have G:∀ j,1 ≤ j → 2 * (M.numStates + 2) * (c * j + 1) * (M.numSyms + 4) ^ (c * j + 1) ≤ 2 ^
    (k * j):=fun j g=>(Q3 (Q3 (show _ ≤ 2 ^ (u + 2) by
        have:=(M.numStates + 2).lt_size_self;dsimp[u];rw[pow_succ',pow_succ'];omega)
      Nat.lt_two_pow_self.le) ((Nat.pow_le_pow_left B _).trans_eq (pow_mul ..).symm)).trans (by
      rw[← pow_add,← pow_add]
      exact wl (by
        have:=QK (u + 4) g;have:=QK Z g
        rw[show k * j = (u + 4) * j + 3 * (Z * (c * j)) + 4 * (Z * j) + 12 * (c * j) + 16 * j by
          dsimp[k];ring,show Z * (c * j + 1) = Z * (c * j) + Z from Nat.mul_succ Z (c * j)];
            omega))
  have F:∀ j,1 ≤ j → 2 ^ (Z * (c * j + 2)) ≤ 2 ^ (k * j):=fun j _=>wl
    ((W4 Z (show c * j + 2 ≤ (3 * c + 4) * j by rw[Nat.add_mul,Nat.mul_assoc];omega)).trans
    (by rw[← mul_assoc];exact Wk j (show Z * (3 * c + 4) ≤ k by
      dsimp only[k];rw[Nat.add_mul Z 4];omega)))
  let q:=⌈((6 * k + 8:ℕ) : ℝ) / (1 / r - 1)⌉₊ + 4 * k + 8;have q1 : 1 ≤ q:=by omega
  let Caux : ℕ:=64000 * (Z + 2)
  have X:61200 * (Z + 2) ≤ Caux:=Wk _ (by omega);clear_value Caux
  let m:=⌈(6:ℝ) / (1 / r - 1)⌉₊ + p + c + Caux + 32;have hk : 2 ≤ 10 + p:=by omega
  have n:0 < 10 + p:=by omega
  rcases ji p M c Z c1 Q B n0 false with ⟨L0,g0,f8⟩
  rcases ji p M c Z c1 Q B n0 true with ⟨L1,g4,d6⟩
  rcases y0k p q hp1 q1 with ⟨RD,cD,f9⟩
  let s:=k6 L0 (k6 RD (k6 L1 (k6 (ku (.inc Kt)) (Wc q (ku (.double (tW p)))))))
  let v (j : ℕ) : Fin (10 + p) → ℤ:=fun i =>
    if i.1 = 1 then ((2 ^ (q * j) : ℕ) : ℤ) else if i.1 = 2 then j else 0
  have S:((6 * k + 8 : ℕ) : ℝ) / (1 / r - 1) ≤ q :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp[q];omega : _ ≤ q))
  have U:2 ≤ q:=by omega
  have A:(6 : ℝ) / (1 / r - 1) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp[m];omega : _ ≤ m))
  have qC:4 * k + 8 ≤ q:=by omega
  have J:p + c + Caux + 32 ≤ m:=by omega
  clear_value Z k q m
  let z:=(32 ^ (p + 3) + 40) * 2 ^ q;have V:z = (32 ^ (p + 3) + 40) * 2 ^ q:=rfl
  clear_value z;suffices ∀ j,m ≤ j → ∃ T : ℕ,(2 : ℝ) ^ ((q : ℝ) * (j / r - 2)) ≤ T ∧
    (T : ℝ) ≤ z * (2 : ℝ) ^ ((q : ℝ) * (j / r + 2)) ∧ 1 ≤ T ∧ kU (s.close.compile n) n
    (ka (s.entry ()) (v j)) (ka (s.entry ()) (v (j + 1))) T (2 ^ (q * j))
    (2 ^ (q * (j + 1))) by
    have ⟨a,b⟩:=y0r n _ r hr0' hr1 q m z q1 (fun j=>ka (s.entry ()) (v j)) this
    exact Za ((s.close.compile n).realizes n _ _ H a b)
  intro j hj;rcases hM j (by omega) with ⟨b,Tt,rn,D0,er⟩;rw[abs_le] at er
  have L:(j : ℝ) / r - 2 ≤ b:=by linarith
  have N:(b : ℝ) ≤ j / r + 2:=by linarith
  rcases y0L hr0' hr1' c1 pR S U A J hj L N with ⟨bJ,bP,hbS,hjS,qJ,qE,q0⟩
  set W:=2 ^ (q * j);have w:2 ^ (k * j) ≤ W:=wl (Wk j (by omega))
  let u0 : W6 p:=fun i=>if i.1 = 1 then W else if i.1 = 2 then j else 0
  have a1:j + 1 ≤ W:=(show j + 1 ≤ (p + 2) * j by rw[add_mul];omega).trans q0
  have D:qA hk W u0:=⟨y1b,rfl,rfl,fun _=>by dsimp[u0];split_ifs<;>omega⟩
  have P:∀ i : Fin (10 + p),4 ≤ i.1 → u0 i = 0:=fun _ _=>by dsimp[u0];split_ifs<;>omega
  have o:1 ≤ j:=by omega
  rcases (f8 o hjS hbS rn D0 (G j o) (F j o) w w u0 rfl rfl P).2 D with ⟨wB,T1,_,t1,r1⟩
  simp only[y1a,ite_false] at wB r1
  have C:∀ i : Fin (10 + p),4 ≤ i.1 → update u0 KF b i = 0:=fun i g=>by
    rw[update_of_ne (wh (by dsimp;omega))];exact P i g
  have K:update u0 KF b Kt = j:=update_of_ne (wh w4) ..
  rcases (f9 bJ bP qJ (le_trans (Nat.mul_le_mul_right _ (by omega)) q0)
   _ K (update_self ..) C).2 wB with
    ⟨_,T2,f5,f6,r2⟩
  rcases (d6 o hjS hbS rn D0 (G j o) (F j o) w w _ K (update_self ..) C).2 wB with
    ⟨_,T3,_,t3,r3⟩
  rw[if_pos rfl,update_idem,show update u0 KF 0 = u0 from KK rfl] at r3
  rcases (K5 hk Kt le_rfl u0 a1).2 D with ⟨_,T4,_,t4,r4⟩
  rcases y02 p q a1 with ⟨T5,t5,r5⟩
  rw[show (fun i : Fin (10 + p)=>if i.1 = 1 then (W : ℤ) else if i.1 = 2 then ((j + 1 : ℕ) : ℤ)
    else 0) = Kv (update u0 Kt (u0 Kt + 1)) from funext fun i=>by
      by_cases a : i.1 = 2<;>[simp[Kv,u0,show i = Kt from Fin.ext a];
        simp[Kv,u0,a,show i ≠ Kt from mt (congrArg Fin.val) a]]] at r5
  rw[show Kv u0 = v j from funext fun _=>by dsimp[Kv,u0,v,W];split_ifs<;>rfl] at r1
  have wk {R:q7 p} {x y T} (h : RRuns R n () x () y T W W) : RRuns R n () x () y T W
    (2 ^ (q * (j + 1))):=⟨fun M E=>⟨(h.run M E).1,fun t g =>
      let ⟨a,b,c,d,e,f⟩:=(h.run M E).2 t g
      ⟨a,b,c,d,e,f.trans (wl (W4 q (by omega)))⟩⟩⟩
  rcases y0K (J.trans hj) cL X bJ qE L N (max_le t1 t3) f5 f6 t4 t5 with ⟨g1,g2,g3⟩
  exact ⟨_,g1,V ▸ g2,g3,s.close_run (wz g0) (Ky (wz cD) (wk r1) (Ky
    (wz g4) (wk r2) (Ky (wz (kD _)) (wk r3)
      (Ky (WL q (kD _)) (wk r4) r5))))⟩
end
/-- Sharp weight-`M` threshold `1 / (M - 1)`, achieved by a unit-weight reversible 1D CA. -/
theorem sharp_weight_threshold (M : ℕ) (hM : 2 ≤ M) :
    IsUnitWeightReversibleRealizableGrowthWithWeight M
      (powerGrowth ((1 : ℝ) / ((M - 1 : ℕ) : ℝ))) ∧
    ∀ r : ℝ, 0 < r → IsRealizableGrowthWithWeight M (powerGrowth r) →
      (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ r ∧ r ≤ 1 :=
  ⟨(Km M hM).1,fun _ hr h=>(weight_exponent_bounds hr h).2⟩
/-- The sharp weight-`M` threshold `1 / (M - 1)` is realized by a radius-`1` reversible CA. -/
theorem sharp_weight_threshold_radiusOne (M : ℕ) (hM : 2 ≤ M) :
    IsRadiusOneReversibleRealizableExponent ((1 : ℝ) / ((M - 1 : ℕ) : ℝ)) :=
  (Km M hM).2
private lemma Wr {f : ℕ → ℕ} :
    IsUnitWeightReversibleRealizableGrowth f → IsReversibleRealizableGrowth f
  | ⟨A, a, b, c, d, w, φ, x, hw, f1, f2, f3, f4, f5⟩ =>
    ⟨A, a, b, c, d, w, φ, x, ⟨hw.1, fun u hu => hw.2 u hu ▸ Nat.one_pos⟩, f1, f2, f3, f4, f5⟩
private lemma qf {f : ℕ → ℕ} : IsReversibleRealizableGrowth f → IsRealizableGrowth f
  | ⟨A, a, b, c, d, w, φ, x, hw, f1, f2, _, f4, f5⟩ => ⟨A, a, b, c, d, w, φ, x, hw, f1, f2, f4, f5⟩
private lemma zc {f : ℕ → ℕ} :
    IsRadiusOneReversibleRealizableGrowth f → IsReversibleRealizableGrowth f
  | ⟨A, a, b, c, d, w, φ, x, hw, f1, _, f2, f3, f4, f5⟩ =>
    ⟨A, a, b, c, d, w, φ, x, hw, f1, f2, f3, f4, f5⟩
/-- For `r ≥ 0`, `IsRealizableExponent r` holds iff `r ∈ [0, 1]` and `IsExpSpaceReal r`. -/
theorem realizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r :=
  ⟨fun h =>
    have hr1 : r ≤ 1 := not_lt.mp fun hgt => Kf hgt h
    ⟨⟨hr,hr1⟩,K6 r ⟨hr,hr1⟩ h⟩,
   fun ⟨⟨h0,h1⟩,he⟩ =>
    qf
      (Wr (k8 r h0 h1 he).1)⟩
/-- Exact `EXPSPACE` characterization of reversible conservative 1D CA exponents. -/
theorem reversibleRealizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsReversibleRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r :=
  ⟨fun h=>(realizableExponent_iff_expSpace hr).mp (qf h),
   fun ⟨⟨h0,h1⟩,he⟩ =>
    Wr (k8 r h0 h1 he).1⟩
/-- Exact `EXPSPACE` characterization of unit-weight reversible 1D CA exponents. -/
theorem unitWeightReversibleRealizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsUnitWeightReversibleRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r :=
  ⟨fun h=>(reversibleRealizableExponent_iff_expSpace hr).mp (Wr h),
   fun ⟨⟨h0,h1⟩,he⟩=>(k8 r h0 h1 he).1⟩
/-- Exact `EXPSPACE` characterization of radius-`1` reversible conservative 1D CA exponents. -/
theorem radiusOneReversibleRealizableExponent_iff_expSpace {r : ℝ} (hr : 0 ≤ r) :
    IsRadiusOneReversibleRealizableExponent r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r :=
  ⟨fun h=>(reversibleRealizableExponent_iff_expSpace hr).mp (zc h),
   fun ⟨⟨h0,h1⟩,he⟩=>(k8 r h0 h1 he).2⟩
/-- Conservative, reversible, unit-weight reversible, and radius-`1` exponents all coincide. -/
theorem realizableExponent_iff_reversible (r : ℝ) :
    (IsRealizableExponent r ↔ IsReversibleRealizableExponent r) ∧
    (IsRealizableExponent r ↔ IsUnitWeightReversibleRealizableExponent r) ∧
    (IsRealizableExponent r ↔ IsRadiusOneReversibleRealizableExponent r) := by
  by_cases hr : 0 ≤ r
  · rw[realizableExponent_iff_expSpace hr,reversibleRealizableExponent_iff_expSpace hr,
      unitWeightReversibleRealizableExponent_iff_expSpace hr,
      radiusOneReversibleRealizableExponent_iff_expSpace hr]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  · have hpg : ∀ n,1 ≤ powerGrowth r n ∧ powerGrowth r n ≤ 2 := fun n=>by
      unfold powerGrowth;rcases n with _ | _ | n
      · rw[Nat.cast_zero,Real.zero_rpow (by linarith)];norm_num
      · norm_num
      · have hlt : ((n + 2 : ℕ) : ℝ) ^ r < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n + 2 by omega))
            (by linarith)
        have hpos : 0 < ((n + 2 : ℕ) : ℝ) ^ r := Real.rpow_pos_of_pos (by positivity) r
        have he : ⌊1 + ((n + 2 : ℕ) : ℝ) ^ r⌋₊ = 1 :=
          (Nat.floor_eq_iff (by linarith)).mpr ⟨by rw[Nat.cast_one];linarith,
            by rw[Nat.cast_one];linarith⟩
        change 1 ≤ ⌊1 + ((n + 2 : ℕ) : ℝ) ^ r⌋₊ ∧ ⌊1 + ((n + 2 : ℕ) : ℝ) ^ r⌋₊ ≤ 2
        rw[he];exact ⟨le_rfl,by omega⟩
    have hae0 : ∀ g,AsympEquiv (powerGrowth 0) g → AsympEquiv (powerGrowth r) g:=by
      intro g ⟨a,b,ha,hb,h1,h2⟩
      have hp0 : ∀ n,powerGrowth 0 n = 2 := fun n=>by simp[powerGrowth,show (1 : ℝ) + 1 = ((2
        : ℕ) : ℝ) from one_add_one_eq_two]
      exact ⟨a,2 * b,ha,by omega,fun n=>((hpg n).2.trans_eq (hp0 _).symm).trans (h1 n),
        fun n=>(h2 n).trans (by
          rw[hp0,Nat.mul_comm];exact Nat.le_mul_of_pos_right _ (hpg (2 * b * n)).1)⟩
    rcases k8 0 le_rfl zero_le_one
      (by simpa using kx 0 1 Nat.one_pos (Nat.zero_le 1)) with
      ⟨⟨A1,f1,z1,t1,d1,w1,φ1,x1,hw1,hca1,hc1,hrev1,hwt1,ha1⟩,
       ⟨A2,f2,z2,t2,d2,w2,φ2,x2,hw2,hca2,hrad2,hc2,hrev2,hwt2,ha2⟩⟩
    have hu : IsUnitWeightReversibleRealizableExponent r :=
      ⟨A1,f1,z1,t1,d1,w1,φ1,x1,hw1,hca1,hc1,hrev1,hwt1,hae0 _ ha1⟩
    have hd : IsRadiusOneReversibleRealizableExponent r :=
      ⟨A2,f2,z2,t2,d2,w2,φ2,x2,hw2,hca2,hrad2,hc2,hrev2,hwt2,hae0 _ ha2⟩
    have hrv : IsReversibleRealizableExponent r:=Wr hu
    have hrl : IsRealizableExponent r:=qf hrv
    exact ⟨⟨fun _=>hrv,fun _=>hrl⟩,⟨fun _=>hu,fun _=>hrl⟩,⟨fun _=>hd,fun _=>hrl⟩⟩
/-- Every rational `q ∈ [0, 1]` is both unit-weight and radius-`1` reversibly realizable. -/
theorem rational_subset_reversibleRealizable (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsUnitWeightReversibleRealizableExponent (q : ℝ) ∧
    IsRadiusOneReversibleRealizableExponent (q : ℝ) :=
  have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have heq : ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) = (q : ℝ):=by
    rw[Rat.cast_def];congr 1;exact_mod_cast Int.toNat_of_nonneg hnn
  have hle : q.num.toNat ≤ q.den:=by
    have h':=mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) q.den)
    rw[Rat.mul_den_eq_num,one_mul] at h'
    have : q.num ≤ q.den:=by exact_mod_cast h'
    omega
  k8 (q : ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (heq ▸ kx q.num.toNat q.den q.den_pos hle)
/-- Every algebraic `r ∈ [0, 1]` is both unit-weight and radius-`1` reversibly realizable. -/
theorem algebraic_subset_reversibleRealizable {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (halg : IsAlgebraic ℚ r) :
    IsUnitWeightReversibleRealizableExponent r ∧ IsRadiusOneReversibleRealizableExponent r :=
  k8 r h0 h1 (Kr r ⟨h0,h1⟩ halg)
/-- The irrational exponent `1 / √2` is unit-weight and radius-`1` reversibly realizable. -/
theorem inv_sqrt_two_reversibleRealizable :
    Irrational ((1 : ℝ) / Real.sqrt 2) ∧
    (1 : ℝ) / Real.sqrt 2 ∈ Set.Icc (0 : ℝ) 1 ∧
    IsUnitWeightReversibleRealizableExponent ((1 : ℝ) / Real.sqrt 2) ∧
    IsRadiusOneReversibleRealizableExponent ((1 : ℝ) / Real.sqrt 2) := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2:=by
    rw[← Real.sqrt_one];exact Real.sqrt_le_sqrt one_le_two
  have h0 : 0 ≤ (1 : ℝ) / Real.sqrt 2:=by positivity
  have h1 : (1 : ℝ) / Real.sqrt 2 ≤ 1:=div_le_one_of_le₀ h2 (by positivity)
  have hirr : Irrational ((1 : ℝ) / Real.sqrt 2):=by
    simpa [one_div] using irrational_sqrt_two.inv
  have halg : IsAlgebraic ℚ ((1 : ℝ) / Real.sqrt 2):=by
    refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 - 1,fun h=>?_,?_⟩
    · have:=congrArg (Polynomial.eval (0 : ℚ)) h;norm_num at this
    · simp[Polynomial.aeval_def,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
        Polynomial.eval₂_pow,Real.sq_sqrt (zero_le_two)]
  exact ⟨hirr,⟨h0,h1⟩,algebraic_subset_reversibleRealizable h0 h1 halg⟩
/-- Some transcendental `r ∈ (0, 1)` is unit-weight and radius-`1` reversibly realizable. -/
theorem exists_transcendental_reversibleRealizable :
    ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ Transcendental ℚ r ∧
      IsUnitWeightReversibleRealizableExponent r ∧ IsRadiusOneReversibleRealizableExponent r := by
  rcases Ka with ⟨⟨h0,h1⟩,htr,hexp⟩
  have h0' : 0 < liouvilleNumber 4:=lt_of_le_of_ne h0 fun e=>htr (e ▸ isAlgebraic_zero)
  have h1' : liouvilleNumber 4 < 1:=lt_of_le_of_ne h1 fun e=>htr (e.symm ▸ isAlgebraic_one)
  exact ⟨liouvilleNumber 4,⟨h0',h1'⟩,htr,
    k8 _ h0 h1 hexp⟩
/-- Space-hierarchy separation: some computable `r ∈ (0, 1)` is not a realizable exponent. -/
theorem exists_computable_not_realizableExponent :
    ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ IsComputableReal r ∧ ¬ IsRealizableExponent r := by
  rcases K8 with ⟨r,⟨h0,h1⟩,hcomp,hne⟩
  have h0' : 0 < r:=lt_of_le_of_ne h0 fun e =>
    hne (e ▸ by simpa using kx 0 1 Nat.one_pos (Nat.zero_le 1))
  have h1' : r < 1:=lt_of_le_of_ne h1 fun e =>
    hne (e.symm ▸ by simpa using kx 1 1 Nat.one_pos le_rfl)
  exact ⟨r,⟨h0',h1'⟩,hcomp,fun h=>hne ((realizableExponent_iff_expSpace h0).mp h).2⟩
/-- Reversible conservative 1D CA exponents in `[0, 1]` do not equal `ℚ ∩ [0, 1]`. -/
theorem not_reversibleRealizableExponent_eq_rational :
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsReversibleRealizableExponent r} ≠
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = r} := by
  intro heq
  rcases inv_sqrt_two_reversibleRealizable with ⟨hirr,hmem,hu,_⟩
  have h : (1 : ℝ) / Real.sqrt 2 ∈ {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ,(q : ℝ) = r}:=by
    rw[← heq];exact ⟨hmem,Wr hu⟩
  rcases h.2 with ⟨q,hq⟩
  exact hirr ⟨q,hq⟩
/-- Resolution of MathOverflow 283819: all four exponent sets equal `EXPSPACE ∩ [0, 1]`. -/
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
  have mk {P : ℝ → Prop} (e : ∀ {r},0 ≤ r → (P r ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r)) :
      {r | r ∈ Set.Icc (0 : ℝ) 1 ∧ P r} = {r | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpSpaceReal r} :=
    Set.ext fun _=>and_congr_right fun h=>(e h.1).trans (and_iff_right h)
  refine ⟨?_,mk realizableExponent_iff_expSpace,mk reversibleRealizableExponent_iff_expSpace,
    mk unitWeightReversibleRealizableExponent_iff_expSpace,
    mk radiusOneReversibleRealizableExponent_iff_expSpace⟩
  rw[mk realizableExponent_iff_expSpace,← mk reversibleRealizableExponent_iff_expSpace]
  exact not_reversibleRealizableExponent_eq_rational

end Mathoverflow283819

end
