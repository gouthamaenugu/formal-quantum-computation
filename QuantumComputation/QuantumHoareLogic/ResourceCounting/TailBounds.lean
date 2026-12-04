/-
Copyright 2026 Goutham Reddy Aenugu

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.Loops

import QuantumComputation.Maths.Tsum

/-!
# Distributional Cost Semantics, Classical-Control Costing, and Tail-Risk Bounds

Extends `ResourceCounting` in two directions on top of `QProg Var d` and `CQState`:

1. **`ControlCostModel d`** extends `CostModel d` with explicit natural-number weights for
   classical control-flow overhead (`branchCost` for `qIf` and `loopGuardCost` for `qWhile`).
2. **Exact cost-tracked distributional semantics (`costInterp`)** lifts `QProg` execution to
   `CostState Var d := CQState (Store Var × ℕ) d`, preserving correlations between classical
   memory, quantum state, and accumulated execution cost across `qSeq`, `qIf`, and unbounded
   `qWhile` loops.

From `costInterp`, we define (over unnormalized terminating-output subprobability states `Δ`,
retaining surviving trace mass without renormalizing for abort or divergence):
* `costProb Δ k` — unnormalized terminating-output trace mass with accumulated cost `k`
* `exceedProb Δ B` — unnormalized terminating-output over-budget trace mass `Pr(C > B)`
* `stateExpectedCost Δ` — unnormalized terminating-output first moment `E[C]` in `ℝ≥0∞`
* `stateMGF t Δ` — unnormalized terminating-output exponential moment `E[exp(t · C)]` in `ℝ≥0∞`

We prove:
* **Exact Backward Compatibility (`expectedControlCost_toControl`)**: zero control overhead
  recovers upstream `expectedCost` identically on all programs including `qWhile`.
* **Exact Continuous State Erasure (`eraseCost_costInterp`)**: marginalizing out the cost counter
  recovers upstream `interp` semantics identically on **every** program, including unbounded
  `qWhile` loops.
* **Unconditional First-Moment Inequality (`stateExpectedCost_costInterp_le`)** and
  **Exact Single-State Trace-Preserving First-Moment Equality
  (`stateExpectedCost_costInterp_of_trace_eq`, `stateExpectedCost_costInterp_of_lossless`)**:
  `stateExpectedCost` is always bounded above by initial cost plus `expectedControlCost`, and
  achieves exact equality in `ℝ≥0∞` (including infinite-moment `⊤` cases) whenever `interp prog`
  preserves trace on `eraseCost Δ` (without requiring global `Lossless`).
* **Quantum Markov Inequality (`exceedProb_le_markov`)**:
  `(B + 1) · Pr(C > B) ≤ E[C]`.
* **Quantum Chernoff–Cramér Tail Inequality (`exceedProb_le_chernoff`)**:
  `Pr(C > B) ≤ exp(-t · (B + 1)) · stateMGF t Δ` for all `t : ℝ≥0`.
* **Compositional `MGFBound` Hoare Calculus**: modular rules for `skip`, `abort`, `assign`,
  `qAssign`, `qSet`, `qMeasure`, `qSeq`, `qIf`, and **unbounded `qWhile` loops**
  (`MGFBound.qWhile_geometric`), enabling closed-form symbolic exponential tail proofs on
  parameterized `n`-qubit algorithms without `4^n` state-space enumeration.
-/

@[expose] public section

open Operator QProg QMonad QMonad.Q
open scoped NNReal ENNReal
open Store (Expr)

namespace ResourceCounting

/-! ## Classical-control cost model -/

/-- Extension of `CostModel d` adding explicit natural-number weights for classical branching
(`qIf`) and loop-guard evaluation (`qWhile`). -/
structure ControlCostModel (d : ℕ) extends CostModel d where
  /-- Classical control cost of evaluating a `qIf` branch condition. -/
  branchCost : ℕ := 0
  /-- Classical control cost of evaluating a `qWhile` guard upon entering an iteration. -/
  loopGuardCost : ℕ := 0

/-- Embed a standard `CostModel` into `ControlCostModel` with zero control-flow overhead. -/
def CostModel.toControl {d : ℕ} (model : CostModel d) : ControlCostModel d where
  toCostModel := model
  branchCost := 0
  loopGuardCost := 0

@[simp] theorem CostModel.toControl_assignmentCost {d : ℕ} (m : CostModel d) :
    m.toControl.assignmentCost = m.assignmentCost := rfl
@[simp] theorem CostModel.toControl_measurementCost {d outcomes : ℕ} (m : CostModel d)
    (ℳ : Measurement d outcomes) :
    m.toControl.measurementCost ℳ = m.measurementCost ℳ := rfl
@[simp] theorem CostModel.toControl_resetCost {d : ℕ} (m : CostModel d) :
    m.toControl.resetCost = m.resetCost := rfl
@[simp] theorem CostModel.toControl_unitaryCost {d : ℕ} (m : CostModel d) (U : Unitary d) :
    m.toControl.unitaryCost U = m.unitaryCost U := rfl
@[simp] theorem CostModel.toControl_branchCost {d : ℕ} (m : CostModel d) :
    m.toControl.branchCost = 0 := rfl
@[simp] theorem CostModel.toControl_loopGuardCost {d : ℕ} (m : CostModel d) :
    m.toControl.loopGuardCost = 0 := rfl

section ExpectedControlCost
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Branch-weighted expected cost including classical `qIf` and `qWhile` control overhead. -/
noncomputable def expectedControlCost (model : ControlCostModel d) :
    QProg Var d → CQState (Store Var) d → ℝ≥0∞
  | .skip, _ => 0
  | .abort, _ => 0
  | .assign _ _, state => state.trace * model.assignmentCost
  | .qMeasure _ measurement, state => state.trace * model.measurementCost measurement
  | .qSet, state => state.trace * model.resetCost
  | .qAssign unitary, state => state.trace * model.unitaryCost unitary
  | .qSeq first second, state =>
      expectedControlCost model first state +
        expectedControlCost model second ((interp first).toStateFun state)
  | @QProg.qIf _ _ condition _ yes no, state =>
      state.trace * model.branchCost +
        expectedControlCost model yes (state.restrict condition) +
        expectedControlCost model no (state.restrict (¬ condition ·))
  | @QProg.qWhile _ _ condition _ body, state =>
      ⨆ n, whileRecCost
        (fun s ↦ s.trace * model.loopGuardCost + expectedControlCost model body s)
        ((interp body).toStateFun) condition n state

/-- With zero classical control overhead, `expectedControlCost` agrees identically with upstream
`expectedCost` on every program (including `qWhile`) and every input state. -/
theorem expectedControlCost_toControl (model : CostModel d) (program : QProg Var d)
    (state : CQState (Store Var) d) :
    expectedControlCost model.toControl program state = expectedCost model program state := by
  induction program generalizing state with
  | skip => rfl
  | abort => rfl
  | assign _ _ => rfl
  | qMeasure _ _ => rfl
  | qSet => rfl
  | qAssign _ => rfl
  | qSeq first second ih₁ ih₂ =>
      simp only [expectedControlCost, expectedCost, ih₁, ih₂]
  | qIf cond yes no ihy ihn =>
      simp only [expectedControlCost, expectedCost, CostModel.toControl_branchCost,
        Nat.cast_zero, mul_zero, zero_add, ihy, ihn]
  | qWhile cond body ih =>
      simp only [expectedControlCost, expectedCost, CostModel.toControl_loopGuardCost,
        Nat.cast_zero, mul_zero, zero_add]
      congr 1
      ext n
      induction n generalizing state with
      | zero => rfl
      | succ n ih_rec =>
          rw [whileRecCost_succ, whileRecCost_succ, ih, ih_rec]

end ExpectedControlCost

/-! ## Cost-tracked classical-quantum states -/

/-- Classical-quantum state augmented with an exact natural-number cost accumulator. -/
abbrev CostState (Var : Type) (d : ℕ) : Type :=
  CQState (Store Var × ℕ) d

section BasicCostOps
variable {Var : Type} {d : ℕ}

/-- Embed an input `CQState` at accumulated cost `0`. -/
noncomputable def liftCost (Δ : CQState (Store Var) d) : CostState Var d :=
  Δ.map (·, 0)

/-- Marginalize out the cost accumulator, recovering an ordinary `CQState (Store Var) d`. -/
noncomputable def eraseCost (Δ : CostState Var d) : CQState (Store Var) d :=
  Δ.map Prod.fst

@[simp] theorem trace_liftCost (Δ : CQState (Store Var) d) :
    (liftCost Δ).trace = Δ.trace :=
  CQState.trace_map _ _

@[simp] theorem trace_eraseCost (Δ : CostState Var d) :
    (eraseCost Δ).trace = Δ.trace :=
  CQState.trace_map _ _

@[simp] theorem eraseCost_liftCost (Δ : CQState (Store Var) d) :
    eraseCost (liftCost Δ) = Δ := by
  unfold eraseCost liftCost
  rw [CQState.map_map]
  exact CQState.map_id Δ

@[simp] theorem eraseCost_zero :
    eraseCost (0 : CostState Var d) = 0 :=
  CQState.map_zero Prod.fst

/-- Add a constant nonnegative weight `w` to the cost accumulator of every branch. -/
noncomputable def charge (w : ℕ) : Q (Store Var × ℕ) d Unit :=
  ⟨modify (CQState.map fun p ↦ (p.1, p.2 + w)),
    fun Δ ↦ (CQState.trace_map _ Δ).le⟩

@[simp] theorem toStateFun_charge (w : ℕ) (Δ : CostState Var d) :
    (charge w : Q (Store Var × ℕ) d Unit).toStateFun Δ =
      Δ.map (fun p ↦ (p.1, p.2 + w)) := rfl

theorem eraseCost_charge (w : ℕ) (Δ : CostState Var d) :
    eraseCost ((charge w).toStateFun Δ) = eraseCost Δ := by
  unfold eraseCost
  rw [toStateFun_charge, CQState.map_map]
  rfl

/-- Classical assignment on the `Store Var` component, leaving the cost counter untouched. -/
noncomputable def costAssign [DecidableEq Var] (x : Var) (e : Expr Var) :
    Q (Store Var × ℕ) d Unit :=
  ⟨modify (CQState.map fun p ↦ (p.1.subst x e, p.2)),
    fun Δ ↦ (CQState.trace_map _ Δ).le⟩

@[simp] theorem toStateFun_costAssign [DecidableEq Var] (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    (costAssign x e : Q (Store Var × ℕ) d Unit).toStateFun Δ =
      Δ.map (fun p ↦ (p.1.subst x e, p.2)) := rfl

theorem eraseCost_costAssign [DecidableEq Var] (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    eraseCost ((costAssign x e).toStateFun Δ) = (eraseCost Δ).assign x e := by
  unfold eraseCost CQState.assign
  rw [toStateFun_costAssign, CQState.map_map, CQState.map_map]
  rfl

/-- Post-measurement `CostState` updating `x` while preserving each branch's cost counter. -/
noncomputable def cqCostMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) : CostState Var d :=
  CQState.sum (fun o : Fin i ↦
    (Δ.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x (↑o.1), p.2))) <| by
    simpa only [CQState.trace_map] using (CQState.sum_trace_conj_le ℳ Δ).trans Δ.trace_le_one

lemma trace_cqCostMeasure_le [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) :
    (cqCostMeasure x ℳ Δ).trace ≤ Δ.trace := by
  simpa only [cqCostMeasure, CQState.trace_sum, CQState.trace_map] using
    CQState.sum_trace_conj_le ℳ Δ

/-- Quantum measurement recording outcome `o` in `x` while preserving each branch's cost counter. -/
noncomputable def costMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i) :
    Q (Store Var × ℕ) d Unit :=
  ⟨modify (cqCostMeasure x ℳ), trace_cqCostMeasure_le x ℳ⟩

@[simp] theorem toStateFun_costMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) :
    (costMeasure x ℳ : Q (Store Var × ℕ) d Unit).toStateFun Δ =
      cqCostMeasure x ℳ Δ := rfl

lemma trace_map_apply {State State' : Type*} (f : State → State') (Δ : CQState State d)
    (σ' : State') :
    ((Δ.map f) σ').trace = ∑' σ : f ⁻¹' {σ'}, (Δ σ.1).trace := by
  have hsum : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ σ.1).1) := Δ.summable.subtype _
  apply NNReal.coe_injective
  rw [PartialDensityOperator.coe_trace, NNReal.coe_tsum]
  have htr : ((Δ.map f) σ').1.trace = ∑' σ : {σ // f σ = σ'}, (Δ σ.1).1.trace :=
    HermitianMat.trace_tsum hsum
  exact htr

lemma coe_trace_map_apply {State State' : Type*} (f : State → State') (Δ : CQState State d)
    (σ' : State') :
    (((Δ.map f) σ').trace : ℝ≥0∞) = ∑' σ : f ⁻¹' {σ'}, ((Δ σ.1).trace : ℝ≥0∞) := by
  rw [trace_map_apply]
  exact ENNReal.coe_tsum
    (NNReal.summable_comp_injective Δ.summable_trace Subtype.val_injective)

lemma map_add {State State' : Type*} (f : State → State') (Δ₁ Δ₂ : CQState State d)
    (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (Δ₁.add Δ₂ h).map f = (Δ₁.map f).add (Δ₂.map f) (by simpa using h) := by
  refine Subtype.ext <| funext fun σ' ↦ Subtype.ext <| Subtype.ext ?_
  change (∑' σ : {σ // f σ = σ'}, ((Δ₁ σ.1).1 + (Δ₂ σ.1).1)).mat =
    (∑' σ : {σ // f σ = σ'}, (Δ₁ σ.1).1).mat + (∑' σ : {σ // f σ = σ'}, (Δ₂ σ.1).1).mat
  have h₁ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₁ σ.1).1) := Δ₁.summable.subtype _
  have h₂ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₂ σ.1).1) := Δ₂.summable.subtype _
  rw [h₁.tsum_add h₂]
  rfl

lemma map_sum {State State' ι : Type*} [Fintype ι] (f : State → State')
    (Δ : ι → CQState State d) (h : ∑ i, (Δ i).trace ≤ 1) :
    (CQState.sum Δ h).map f = CQState.sum (fun i ↦ (Δ i).map f) (by simpa using h) := by
  refine Subtype.ext <| funext fun σ' ↦ Subtype.ext <| Subtype.ext ?_
  have htsum :
      (∑' σ : {σ // f σ = σ'}, ∑ i : ι, (Δ i σ.1).1) =
        ∑ i : ι, ∑' σ : {σ // f σ = σ'}, (Δ i σ.1).1 :=
    Summable.tsum_finsetSum (s := Finset.univ) (f := fun i (σ : {σ // f σ = σ'}) ↦ (Δ i σ.1).1)
      fun i _ ↦ (Δ i).summable.subtype _
  simpa [CQState.map, CQState.sum] using congrArg HermitianMat.mat htsum

lemma eraseCost_qAssign (U : Unitary d) (Δ : CostState Var d) :
    eraseCost (Δ.qAssign U) = (eraseCost Δ).qAssign U := by
  simpa [eraseCost, CQState.qAssign] using (CQState.conj_map Δ Prod.fst U.1 _).symm

lemma eraseCost_qSet [NeZero d] (Δ : CostState Var d) :
    eraseCost Δ.qSet = (eraseCost Δ).qSet := by
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
  have hsumΔ : Summable (fun p : {p : Store Var × ℕ // p.1 = σ} ↦ (Δ p.1).1) :=
    Δ.summable.subtype _
  have htrR : (∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ p.1).1).trace =
      ∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ p.1).1.trace :=
    HermitianMat.trace_tsum hsumΔ
  have htrSum : Summable (fun p : {p : Store Var × ℕ // p.1 = σ} ↦ (Δ p.1).1.trace) :=
    NNReal.summable_coe.mpr
      (NNReal.summable_comp_injective Δ.summable_trace Subtype.val_injective)
  have hsingle_smul (r : ℝ) :
      HermitianMat.single (0 : Fin d) r = r • HermitianMat.single (0 : Fin d) (1 : ℝ) := by
    apply Subtype.ext
    ext i j
    change (HermitianMat.single (0 : Fin d) r).mat i j =
      r • (HermitianMat.single (0 : Fin d) (1 : ℝ)).mat i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [HermitianMat.single, Matrix.single_apply, hi, hj, Complex.real_smul]
  have hhas : HasSum
      (fun p : {p : Store Var × ℕ // p.1 = σ} ↦ (Δ.qSet p.1).1)
      ((∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ p.1).1.trace) •
        HermitianMat.single (0 : Fin d) (1 : ℝ)) := by
    have hsm := htrSum.hasSum.smul_const (HermitianMat.single (0 : Fin d) (1 : ℝ))
    refine hsm.congr_fun fun p ↦ ?_
    simpa [CQState.qSet_val, PartialDensityOperator.single] using hsingle_smul (Δ p.1).1.trace
  change (∑' p : {p : Store Var × ℕ // p.1 = σ}, (Δ.qSet p.1).1) =
    HermitianMat.single (0 : Fin d) (((eraseCost Δ) σ).trace : ℝ)
  rw [hhas.tsum_eq, ← hsingle_smul, ← htrR]
  rfl

lemma eraseCost_costMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) :
    eraseCost ((costMeasure x ℳ).toStateFun Δ) =
      (eraseCost Δ).qMeasurement x ℳ := by
  simp only [toStateFun_costMeasure, cqCostMeasure, eraseCost, map_sum, CQState.qMeasurement]
  congr 1
  ext o : 1
  rw [CQState.map_map, CQState.conj_map, CQState.assign, CQState.map_map]
  rfl

lemma eraseCost_restrict (cond : Store Var → Prop) [DecidablePred cond] (Δ : CostState Var d) :
    eraseCost (Δ.restrict fun p ↦ cond p.1) = (eraseCost Δ).restrict cond :=
  (CQState.restrict_map cond Prod.fst Δ).symm

@[gcongr]
theorem map_mono {State State' : Type*} (f : State → State') {Δ₁ Δ₂ : CQState State d}
    (h : Δ₁ ≤ Δ₂) :
    Δ₁.map f ≤ Δ₂.map f := fun σ' ↦ by
  change (∑' σ : {σ // f σ = σ'}, (Δ₁ σ.1).1) ≤ ∑' σ : {σ // f σ = σ'}, (Δ₂ σ.1).1
  have h₁ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₁ σ.1).1) := Δ₁.summable.subtype _
  have h₂ : Summable (fun σ : {σ // f σ = σ'} ↦ (Δ₂ σ.1).1) := Δ₂.summable.subtype _
  rw [← sub_nonneg, ← h₂.tsum_sub h₁]
  exact tsum_nonneg fun σ ↦ sub_nonneg.mpr (h σ.1)

/-- `CQState.map f` bundled as an order homomorphism. -/
noncomputable def mapOrderHom {State State' : Type*} (f : State → State') :
    CQState State d →o CQState State' d where
  toFun := CQState.map f
  monotone' _ _ h := map_mono f h

private lemma hermitianMat_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → HermitianMat (Fin d) ℂ} {a b : HermitianMat (Fin d) ℂ}
    (htu : Filter.Tendsto u l (nhds a)) (hle : ∀ᶠ i in l, u i ≤ b) : a ≤ b :=
  sub_nonneg.mp <|
    HermitianMat.isClosed_nonneg.mem_of_tendsto (tendsto_const_nhds.sub htu)
      (hle.mono fun _ hi ↦ sub_nonneg.mpr hi)

theorem map_ωSup {State State' : Type*} (f : State → State')
    (ch : OmegaCompletePartialOrder.Chain (CQState State d)) :
    (OmegaCompletePartialOrder.ωSup ch).map f =
      OmegaCompletePartialOrder.ωSup (ch.map (mapOrderHom f)) := by
  refine le_antisymm ?_
    (OmegaCompletePartialOrder.ωSup_le _ _ fun i ↦
      map_mono f (OmegaCompletePartialOrder.le_ωSup ch i))
  intro σ'
  let supMap : HermitianMat (Fin d) ℂ :=
    ((OmegaCompletePartialOrder.ωSup (ch.map (mapOrderHom f))) σ').1
  have hfin : ∀ s : Finset {σ : State // f σ = σ'},
      ∑ σ ∈ s, ((OmegaCompletePartialOrder.ωSup ch) σ.1).1 ≤ supMap := by
    intro s
    have hpt : ∀ σ : {σ : State // f σ = σ'},
        Filter.Tendsto (fun i ↦ (ch i σ.1).1) Filter.atTop
          (nhds ((OmegaCompletePartialOrder.ωSup ch) σ.1).1) := fun σ ↦
      (continuous_subtype_val.tendsto _).comp
        (OmegaCompletePartialOrder.tendsto_ωSup
          ((ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ.1)))
    refine hermitianMat_le_of_tendsto (tendsto_finsetSum s fun σ _ ↦ hpt σ)
      (Filter.Eventually.of_forall fun i ↦ ?_)
    have hsum_le_tsum : ∑ σ ∈ s, (ch i σ.1).1 ≤ ((ch i).map f σ').1 := by
      have hhas : Filter.Tendsto
          (fun t : Finset {σ : State // f σ = σ'} ↦ ∑ σ ∈ t, (ch i σ.1).1)
          Filter.atTop (nhds (((ch i).map f σ').1)) :=
        ((ch i).summable.subtype {σ | f σ = σ'}).hasSum
      exact sub_nonneg.mp <|
        HermitianMat.isClosed_nonneg.mem_of_tendsto (hhas.sub tendsto_const_nhds)
          ((Filter.eventually_ge_atTop s).mono fun t hst ↦
            sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg hst fun σ _ _ ↦ (ch i σ.1).2.1))
    exact hsum_le_tsum.trans (OmegaCompletePartialOrder.le_ωSup (ch.map (mapOrderHom f)) i σ')
  have hhasSup : Filter.Tendsto
      (fun s : Finset {σ : State // f σ = σ'} ↦
        ∑ σ ∈ s, ((OmegaCompletePartialOrder.ωSup ch) σ.1).1)
      Filter.atTop (nhds (((OmegaCompletePartialOrder.ωSup ch).map f) σ').1) :=
    ((OmegaCompletePartialOrder.ωSup ch).summable.subtype {σ | f σ = σ'}).hasSum
  exact hermitianMat_le_of_tendsto hhasSup (Filter.Eventually.of_forall hfin)

/-- `eraseCost` bundled as an order homomorphism. -/
noncomputable def eraseCostOrderHom : CostState Var d →o CQState (Store Var) d :=
  mapOrderHom Prod.fst

theorem eraseCost_ωSup (ch : OmegaCompletePartialOrder.Chain (CostState Var d)) :
    eraseCost (OmegaCompletePartialOrder.ωSup ch) =
      OmegaCompletePartialOrder.ωSup (ch.map eraseCostOrderHom) :=
  map_ωSup Prod.fst ch

theorem eraseCost_whileRec
    (step : Q (Store Var × ℕ) d Unit) (body : Q (Store Var) d Unit)
    (hstep : ∀ Δ : CostState Var d, eraseCost (step.toStateFun Δ) = body.toStateFun (eraseCost Δ))
    (b : Store Var → Prop) [DecidablePred b]
    (n : ℕ) (Δ : CostState Var d) :
    eraseCost ((whileRec step (fun p ↦ b p.1) n).toStateFun Δ) =
      (whileRec body b n).toStateFun (eraseCost Δ) := by
  induction n generalizing Δ with
  | zero => exact eraseCost_zero
  | succ n ih =>
      simp only [whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure]
      unfold eraseCost
      rw [map_add]
      congr 1
      · change eraseCost ((whileRec step (fun p ↦ b p.1) n).toStateFun _) = _
        rw [ih, hstep, eraseCost_restrict]
        rfl
      · exact eraseCost_restrict (fun s ↦ ¬ b s) Δ

end BasicCostOps

section CostInterpSection
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Exact cost-tracked distributional semantics for the full `QProg` language
(including unbounded `qWhile` loops). -/
noncomputable def costInterp (model : ControlCostModel d) :
    QProg Var d → Q (Store Var × ℕ) d Unit
  | .skip => pure ()
  | .abort => QMonad.Q.abort d
  | .assign x e => do charge model.assignmentCost; costAssign x e
  | .qMeasure x ℳ => do charge (model.measurementCost ℳ); costMeasure x ℳ
  | .qSet => do charge model.resetCost; qSet
  | .qAssign U => do charge (model.unitaryCost U); qAssign U
  | .qSeq c₁ c₂ => do costInterp model c₁; costInterp model c₂
  | @QProg.qIf _ _ b _ c₁ c₂ =>
      letI : DecidablePred (fun p : Store Var × ℕ ↦ b p.1) :=
        fun p ↦ inferInstanceAs (Decidable (b p.1))
      do
        charge model.branchCost
        cqIf (fun p ↦ b p.1) (costInterp model c₁) (costInterp model c₂)
  | @QProg.qWhile _ _ b _ c =>
      letI : DecidablePred (fun p : Store Var × ℕ ↦ b p.1) :=
        fun p ↦ inferInstanceAs (Decidable (b p.1))
      OmegaCompletePartialOrder.ωSup
        ⟨whileRec (do charge model.loopGuardCost; costInterp model c) (fun p ↦ b p.1),
          whileRec_monotone _ _⟩

/-- **Theorem (Exact State Erasure):** For every program (including unbounded `qWhile` loops),
marginalizing out the cost counter from `costInterp` produces the exact same classical-quantum
state as upstream `interp`. -/
theorem eraseCost_costInterp (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) :
    eraseCost ((costInterp model prog).toStateFun Δ) =
      (interp prog).toStateFun (eraseCost Δ) := by
  induction prog generalizing Δ with
  | skip => rfl
  | abort =>
      rw [costInterp, interp, Q.toStateFun_abort, Q.toStateFun_abort]
      exact eraseCost_zero
  | assign x e =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_assign,
        eraseCost_costAssign, eraseCost_charge]
  | qMeasure x ℳ =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_qMeasurement,
        eraseCost_costMeasure, eraseCost_charge]
  | qSet =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_qSet, Q.toStateFun_qSet,
        eraseCost_qSet, eraseCost_charge]
  | qAssign U =>
      rw [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_qAssign, Q.toStateFun_qAssign,
        eraseCost_qAssign, eraseCost_charge]
  | qSeq c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, interp, Q.toStateFun_bind, ih₂, ih₁]
  | qIf b c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, interp, Q.toStateFun_bind, Q.toStateFun_cqIf]
      unfold eraseCost
      rw [map_add]
      congr 1
      · change eraseCost ((costInterp model c₁).toStateFun _) = _
        rw [ih₁, eraseCost_restrict, eraseCost_charge]
        rfl
      · change eraseCost ((costInterp model c₂).toStateFun _) = _
        rw [ih₂, eraseCost_restrict (fun s ↦ ¬ b s), eraseCost_charge]
        rfl
  | qWhile b body ih =>
      simp only [costInterp, interp, Q.toStateFun_ωSup]
      let loopStep : Q (Store Var × ℕ) d Unit :=
        do charge model.loopGuardCost; costInterp model body
      let chCost : OmegaCompletePartialOrder.Chain (CostState Var d) :=
        (OmegaCompletePartialOrder.Chain.map
          ⟨whileRec loopStep (fun p ↦ b p.1), whileRec_monotone _ _⟩ Q.toStateFunEmb.toOrderHom).map
          (Pi.evalOrderHom Δ)
      let chInterp : OmegaCompletePartialOrder.Chain (CQState (Store Var) d) :=
        (OmegaCompletePartialOrder.Chain.map
          ⟨whileRec (interp body) b, whileRec_monotone _ _⟩ Q.toStateFunEmb.toOrderHom).map
          (Pi.evalOrderHom (eraseCost Δ))
      change eraseCost (OmegaCompletePartialOrder.ωSup chCost) =
        OmegaCompletePartialOrder.ωSup chInterp
      rw [eraseCost_ωSup]
      congr 1
      exact DFunLike.ext _ _ fun n ↦ eraseCost_whileRec loopStep (interp body)
        (fun s ↦ by rw [Q.toStateFun_bind, ih, eraseCost_charge]) b n Δ

end CostInterpSection

/-! ## Exact cost distribution, exceedance probability, and MGF -/

section TailQuantities
variable {Var : Type} {d : ℕ}

/-- Unnormalized terminating-output trace mass with exact accumulated cost `k`
(retaining subprobability mass without renormalizing for abort or divergence). -/
noncomputable def costProb (Δ : CostState Var d) (k : ℕ) : ℝ≥0 :=
  (Δ.restrict fun p ↦ p.2 = k).trace

/-- Unnormalized terminating-output over-budget trace mass `Pr(C > B)` for strict threshold
`B : ℕ` (retaining subprobability mass without renormalizing for abort or divergence). -/
noncomputable def exceedProb (Δ : CostState Var d) (B : ℕ) : ℝ≥0 :=
  (Δ.restrict fun p ↦ B < p.2).trace

/-- Unnormalized terminating-output first cost moment `E[C]` of a cost-tracked subprobability
state `Δ` in `ℝ≥0∞` (integrating over surviving output traces without renormalizing). -/
noncomputable def stateExpectedCost (Δ : CostState Var d) : ℝ≥0∞ :=
  ∑' p : Store Var × ℕ, (p.2 : ℝ≥0∞) * ↑(Δ p).trace

/-- Unnormalized terminating-output exponential moment `E[exp(t · C)]` of a cost-tracked
subprobability state `Δ` in `ℝ≥0∞` for tilt parameter `t : ℝ≥0`. -/
noncomputable def stateMGF (t : ℝ≥0) (Δ : CostState Var d) : ℝ≥0∞ :=
  ∑' p : Store Var × ℕ, ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(Δ p).trace

lemma coe_exceedProb_eq_tsum (Δ : CostState Var d) (B : ℕ) :
    (exceedProb Δ B : ℝ≥0∞) =
      ∑' p : Store Var × ℕ, if B < p.2 then (↑(Δ p).trace : ℝ≥0∞) else 0 := by
  unfold exceedProb
  rw [CQState.trace_eq_tsum, ENNReal.coe_tsum (Δ.restrict _).summable_trace]
  refine tsum_congr fun p ↦ ?_
  by_cases h : B < p.2 <;> simp [h]

/-- **Theorem (Quantum Markov Tail Bound):** For any cost-tracked state `Δ` and budget `B`,
`(B + 1) · Pr(C > B) ≤ E[C]`. -/
theorem exceedProb_le_markov (Δ : CostState Var d) (B : ℕ) :
    ((B + 1 : ℕ) : ℝ≥0∞) * ↑(exceedProb Δ B) ≤ stateExpectedCost Δ := by
  rw [coe_exceedProb_eq_tsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  by_cases h : B < p.2
  · simp only [h, ↓reduceIte]
    gcongr
    exact Nat.succ_le_of_lt h
  · simp [h]

/-- **Theorem (Quantum Chernoff–Cramér Tail Bound, Multiplicative Form):**
For any cost-tracked state `Δ`, tilt `t : ℝ≥0`, and integer budget `B : ℕ`,
`exp(t · (B + 1)) · Pr(C > B) ≤ stateMGF t Δ`. -/
theorem mul_exceedProb_le_stateMGF (t : ℝ≥0) (Δ : CostState Var d) (B : ℕ) :
    ENNReal.ofReal (Real.exp ((t : ℝ) * ((B + 1 : ℕ) : ℝ))) * ↑(exceedProb Δ B) ≤
      stateMGF t Δ := by
  rw [coe_exceedProb_eq_tsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  by_cases h : B < p.2
  · simp only [h, ↓reduceIte]
    gcongr
    exact Nat.succ_le_of_lt h
  · simp [h]

/-- **Theorem (Quantum Chernoff–Cramér Tail Bound, Explicit Form):**
`Pr(C > B) ≤ exp(-t · (B + 1)) · stateMGF t Δ` for all `t : ℝ≥0` and `B : ℕ`. -/
theorem exceedProb_le_chernoff (t : ℝ≥0) (Δ : CostState Var d) (B : ℕ) :
    (exceedProb Δ B : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * stateMGF t Δ := by
  have hmul := mul_exceedProb_le_stateMGF t Δ B
  have hinv : ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
      ENNReal.ofReal (Real.exp ((t : ℝ) * ((B + 1 : ℕ) : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc (exceedProb Δ B : ℝ≥0∞)
      = 1 * ↑(exceedProb Δ B) := (one_mul _).symm
    _ = ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
          (ENNReal.ofReal (Real.exp ((t : ℝ) * ((B + 1 : ℕ) : ℝ))) * ↑(exceedProb Δ B)) := by
        rw [← mul_assoc, hinv]
    _ ≤ ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * stateMGF t Δ := by
        gcongr

/-! ## Algebraic properties of `stateMGF` -/

@[simp] theorem stateMGF_zero (t : ℝ≥0) :
    stateMGF t (0 : CostState Var d) = 0 := by
  simp [stateMGF]

@[gcongr] theorem stateMGF_mono (t : ℝ≥0) {Δ₁ Δ₂ : CostState Var d} (h : Δ₁ ≤ Δ₂) :
    stateMGF t Δ₁ ≤ stateMGF t Δ₂ := by
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  gcongr
  exact h p

lemma stateMGF_map_cost_preserved (t : ℝ≥0) (Δ : CostState Var d)
    (f : Store Var × ℕ → Store Var × ℕ) (hf : ∀ p, (f p).2 = p.2) :
    stateMGF t (Δ.map f) = stateMGF t Δ := by
  unfold stateMGF
  have hstep : ∀ q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map f) q).trace =
        ∑' p : f ⁻¹' {q},
          ENNReal.ofReal (Real.exp ((t : ℝ) * (p.1.2 : ℝ))) * ↑(Δ p.1).trace := by
    intro q
    rw [coe_trace_map_apply f Δ q, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hq : f p.1 = q := p.2
    rw [← hf p.1, hq]
  simp_rw [hstep]
  exact ENNReal.tsum_fiberwise
    (fun p ↦ ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(Δ p).trace) f

@[simp] theorem stateMGF_liftCost (t : ℝ≥0) (Δ : CQState (Store Var) d) :
    stateMGF t (liftCost Δ) = ↑Δ.trace := by
  unfold stateMGF liftCost
  let emb : Store Var → Store Var × ℕ := (·, 0)
  have hstep : ∀ q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map emb) q).trace =
        ∑' σ : emb ⁻¹' {q}, (↑(Δ σ.1).trace : ℝ≥0∞) := by
    intro q
    rw [coe_trace_map_apply emb Δ q, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun σ ↦ ?_
    have hq2 : q.2 = 0 := (congrArg Prod.snd (show emb σ.1 = q from σ.2)).symm
    simp [hq2]
  change ∑' q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map emb) q).trace = ↑Δ.trace
  simp_rw [hstep]
  rw [ENNReal.tsum_fiberwise (fun σ ↦ (↑(Δ σ).trace : ℝ≥0∞)) emb,
    CQState.trace_eq_tsum, ENNReal.coe_tsum Δ.summable_trace]

theorem stateMGF_charge (t : ℝ≥0) (w : ℕ) (Δ : CostState Var d) :
    stateMGF t ((charge w).toStateFun Δ) =
      ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ))) * stateMGF t Δ := by
  unfold stateMGF
  rw [← ENNReal.tsum_mul_left]
  let f : Store Var × ℕ → Store Var × ℕ := fun p ↦ (p.1, p.2 + w)
  have hstep : ∀ q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map f) q).trace =
        ∑' p : f ⁻¹' {q},
          ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ))) *
            (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.1.2 : ℝ))) * ↑(Δ p.1).trace) := by
    intro q
    rw [coe_trace_map_apply f Δ q, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hq2 : q.2 = p.1.2 + w := (congrArg Prod.snd (show f p.1 = q from p.2)).symm
    rw [hq2, Nat.cast_add, mul_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_comm (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.1.2 : ℝ)))), mul_assoc]
  change ∑' q : Store Var × ℕ,
      ENNReal.ofReal (Real.exp ((t : ℝ) * (q.2 : ℝ))) * ↑((Δ.map f) q).trace = _
  simp_rw [hstep]
  exact ENNReal.tsum_fiberwise
    (fun p ↦ ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ))) *
      (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(Δ p).trace)) f

theorem stateMGF_costAssign [DecidableEq Var] (t : ℝ≥0) (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    stateMGF t ((costAssign x e).toStateFun Δ) = stateMGF t Δ :=
  stateMGF_map_cost_preserved t Δ (fun p ↦ (p.1.subst x e, p.2)) (fun _ ↦ rfl)

@[simp] theorem stateMGF_qAssign (t : ℝ≥0) (U : Unitary d) (Δ : CostState Var d) :
    stateMGF t (Δ.qAssign U) = stateMGF t Δ := by
  unfold stateMGF
  refine tsum_congr fun p ↦ ?_
  have htr : ((Δ.qAssign U) p).trace = (Δ p).trace := by
    apply NNReal.coe_injective
    simp [CQState.qAssign_val]
  rw [htr]

@[simp] theorem stateMGF_qSet [NeZero d] (t : ℝ≥0) (Δ : CostState Var d) :
    stateMGF t Δ.qSet = stateMGF t Δ := by
  unfold stateMGF
  refine tsum_congr fun p ↦ ?_
  have htr : (Δ.qSet p).trace = (Δ p).trace := by
    apply NNReal.coe_injective
    simp [CQState.qSet_val]
  rw [htr]

theorem stateMGF_add (t : ℝ≥0) (Δ₁ Δ₂ : CostState Var d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    stateMGF t (Δ₁.add Δ₂ h) = stateMGF t Δ₁ + stateMGF t Δ₂ := by
  unfold stateMGF
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun p ↦ ?_
  simp only [CQState.add_coe, PartialDensityOperator.trace_add, ENNReal.coe_add, mul_add]

theorem stateMGF_sum {ι : Type*} [Fintype ι] (t : ℝ≥0) (Δ : ι → CostState Var d)
    (h : ∑ i, (Δ i).trace ≤ 1) :
    stateMGF t (CQState.sum Δ h) = ∑ i, stateMGF t (Δ i) := by
  unfold stateMGF
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ ENNReal.summable]
  refine tsum_congr fun p ↦ ?_
  simp only [CQState.sum_coe, PartialDensityOperator.trace_sum, ENNReal.ofNNReal_finsetSum,
    Finset.mul_sum]

theorem stateMGF_costMeasure_le [DecidableEq Var] {i : ℕ} (t : ℝ≥0) (x : Var)
    (ℳ : Measurement d i) (Δ : CostState Var d) :
    stateMGF t ((costMeasure x ℳ).toStateFun Δ) ≤ stateMGF t Δ := by
  rw [toStateFun_costMeasure, cqCostMeasure, stateMGF_sum]
  have hmap : ∀ o : Fin i,
      stateMGF t ((Δ.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x ↑o.1, p.2))) =
        stateMGF t (Δ.conj (ℳ.1 o) (ℳ.le_one o)) :=
    fun o ↦ stateMGF_map_cost_preserved t _ _ (fun _ ↦ rfl)
  simp_rw [hmap, stateMGF]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  rw [← Finset.mul_sum]
  gcongr
  have hsum : ∑ o : Fin i, ((Δ p).conj (ℳ.1 o) (ℳ.le_one o)).trace ≤ (Δ p).trace := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simpa [PartialDensityOperator.coe_trace] using ℳ.sum_trace_conj_le (Δ p).2.1
  exact_mod_cast hsum

theorem stateMGF_restrict_add_not (t : ℝ≥0) (cond : Store Var × ℕ → Prop) [DecidablePred cond]
    (Δ : CostState Var d) :
    stateMGF t (Δ.restrict cond) + stateMGF t (Δ.restrict (¬ cond ·)) = stateMGF t Δ := by
  unfold stateMGF
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun p ↦ ?_
  by_cases h : cond p <;> simp [h]

theorem stateMGF_ωSup (t : ℝ≥0) (ch : OmegaCompletePartialOrder.Chain (CostState Var d)) :
    stateMGF t (OmegaCompletePartialOrder.ωSup ch) = ⨆ i, stateMGF t (ch i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ stateMGF_mono t (OmegaCompletePartialOrder.le_ωSup ch i))
  rw [stateMGF, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hpt : ∀ p : Store Var × ℕ,
      Filter.Tendsto
        (fun i ↦ ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) * ↑(ch i p).trace)
        Filter.atTop
        (nhds (ENNReal.ofReal (Real.exp ((t : ℝ) * (p.2 : ℝ))) *
          ↑((OmegaCompletePartialOrder.ωSup ch) p).trace)) := by
    intro p
    let cp : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
      (ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom p)
    have htr : Filter.Tendsto (fun i ↦ ((cp i).trace : ℝ≥0∞)) Filter.atTop
        (nhds (((OmegaCompletePartialOrder.ωSup cp).trace : ℝ≥0∞))) :=
      (ENNReal.continuous_coe.tendsto _).comp (PartialDensityOperator.tendsto_trace_ωSup cp)
    exact ENNReal.Tendsto.const_mul htr (Or.inr ENNReal.ofReal_ne_top)
  have htend := tendsto_finsetSum s fun p _ ↦ hpt p
  exact le_of_tendsto' htend fun i ↦
    (ENNReal.sum_le_tsum s).trans (le_iSup (fun j ↦ stateMGF t (ch j)) i)

/-! ## Algebraic properties of `stateExpectedCost` -/

@[simp] theorem stateExpectedCost_zero :
    stateExpectedCost (0 : CostState Var d) = 0 := by
  simp [stateExpectedCost]

@[gcongr] theorem stateExpectedCost_mono {Δ₁ Δ₂ : CostState Var d} (h : Δ₁ ≤ Δ₂) :
    stateExpectedCost Δ₁ ≤ stateExpectedCost Δ₂ :=
  ENNReal.tsum_le_tsum fun p ↦ by gcongr; exact h p

lemma stateExpectedCost_eq_zero_of_trace_eq_zero {Δ : CostState Var d} (h : Δ.trace = 0) :
    stateExpectedCost Δ = 0 := by
  unfold stateExpectedCost
  refine ENNReal.tsum_eq_zero.mpr fun p ↦ ?_
  have hp : (Δ p).trace = 0 := nonpos_iff_eq_zero.mp ((Δ.trace_apply_le_trace p).trans_eq h)
  simp [hp]

lemma stateExpectedCost_map_cost_preserved (Δ : CostState Var d)
    (f : Store Var × ℕ → Store Var × ℕ) (hf : ∀ p, (f p).2 = p.2) :
    stateExpectedCost (Δ.map f) = stateExpectedCost Δ := by
  unfold stateExpectedCost
  have hstep : ∀ q : Store Var × ℕ,
      (q.2 : ℝ≥0∞) * ↑((Δ.map f) q).trace =
        ∑' p : f ⁻¹' {q}, (p.1.2 : ℝ≥0∞) * ↑(Δ p.1).trace := fun q ↦ by
    rw [coe_trace_map_apply f Δ q, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p ↦ by rw [← hf p.1, show f p.1 = q from p.2]
  simp_rw [hstep]
  exact ENNReal.tsum_fiberwise (fun p ↦ (p.2 : ℝ≥0∞) * ↑(Δ p).trace) f

@[simp] theorem stateExpectedCost_liftCost (Δ : CQState (Store Var) d) :
    stateExpectedCost (liftCost Δ) = 0 := by
  unfold stateExpectedCost liftCost
  refine ENNReal.tsum_eq_zero.mpr fun q ↦ ?_
  rw [coe_trace_map_apply (·, 0) Δ q, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_eq_zero.mpr fun σ ↦ ?_
  have hq2 : q.2 = 0 := (congrArg Prod.snd (show (σ.1, 0) = q from σ.2)).symm
  simp [hq2]

theorem stateExpectedCost_charge (w : ℕ) (Δ : CostState Var d) :
    stateExpectedCost ((charge w).toStateFun Δ) =
      stateExpectedCost Δ + ↑Δ.trace * (w : ℝ≥0∞) := by
  unfold stateExpectedCost
  let f : Store Var × ℕ → Store Var × ℕ := fun p ↦ (p.1, p.2 + w)
  have hstep : ∀ q : Store Var × ℕ,
      (q.2 : ℝ≥0∞) * ↑((Δ.map f) q).trace =
        ∑' p : f ⁻¹' {q}, ((p.1.2 : ℝ≥0∞) * ↑(Δ p.1).trace + ↑(Δ p.1).trace * (w : ℝ≥0∞)) :=
    fun q ↦ by
      rw [coe_trace_map_apply f Δ q, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      have hq2 : q.2 = p.1.2 + w := (congrArg Prod.snd (show f p.1 = q from p.2)).symm
      rw [hq2, Nat.cast_add, add_mul, mul_comm (w : ℝ≥0∞)]
  change ∑' q : Store Var × ℕ, (q.2 : ℝ≥0∞) * ↑((Δ.map f) q).trace = _
  simp_rw [hstep]
  rw [ENNReal.tsum_fiberwise
      (fun p ↦ (p.2 : ℝ≥0∞) * ↑(Δ p).trace + ↑(Δ p).trace * (w : ℝ≥0∞)) f,
    ENNReal.tsum_add, ENNReal.tsum_mul_right, CQState.trace_eq_tsum,
    ENNReal.coe_tsum Δ.summable_trace]

theorem stateExpectedCost_costAssign [DecidableEq Var] (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    stateExpectedCost ((costAssign x e).toStateFun Δ) = stateExpectedCost Δ :=
  stateExpectedCost_map_cost_preserved Δ (fun p ↦ (p.1.subst x e, p.2)) (fun _ ↦ rfl)

@[simp] theorem stateExpectedCost_qAssign (U : Unitary d) (Δ : CostState Var d) :
    stateExpectedCost (Δ.qAssign U) = stateExpectedCost Δ := by
  refine tsum_congr fun p ↦ ?_
  have htr : ((Δ.qAssign U) p).trace = (Δ p).trace :=
    NNReal.coe_injective (by simp [CQState.qAssign_val])
  rw [htr]

@[simp] theorem stateExpectedCost_qSet [NeZero d] (Δ : CostState Var d) :
    stateExpectedCost Δ.qSet = stateExpectedCost Δ := by
  refine tsum_congr fun p ↦ ?_
  have htr : (Δ.qSet p).trace = (Δ p).trace :=
    NNReal.coe_injective (by simp [CQState.qSet_val])
  rw [htr]

theorem stateExpectedCost_add (Δ₁ Δ₂ : CostState Var d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    stateExpectedCost (Δ₁.add Δ₂ h) = stateExpectedCost Δ₁ + stateExpectedCost Δ₂ := by
  unfold stateExpectedCost
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun p ↦ by
    simp only [CQState.add_coe, PartialDensityOperator.trace_add, ENNReal.coe_add, mul_add]

theorem stateExpectedCost_sum {ι : Type*} [Fintype ι] (Δ : ι → CostState Var d)
    (h : ∑ i, (Δ i).trace ≤ 1) :
    stateExpectedCost (CQState.sum Δ h) = ∑ i, stateExpectedCost (Δ i) := by
  unfold stateExpectedCost
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ ENNReal.summable]
  exact tsum_congr fun p ↦ by
    simp only [CQState.sum_coe, PartialDensityOperator.trace_sum, ENNReal.ofNNReal_finsetSum,
      Finset.mul_sum]

theorem stateExpectedCost_costMeasure_le [DecidableEq Var] {i : ℕ} (x : Var)
    (ℳ : Measurement d i) (Δ : CostState Var d) :
    stateExpectedCost ((costMeasure x ℳ).toStateFun Δ) ≤ stateExpectedCost Δ := by
  rw [toStateFun_costMeasure, cqCostMeasure, stateExpectedCost_sum]
  have hmap : ∀ o : Fin i,
      stateExpectedCost ((Δ.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x ↑o.1, p.2))) =
        stateExpectedCost (Δ.conj (ℳ.1 o) (ℳ.le_one o)) :=
    fun o ↦ stateExpectedCost_map_cost_preserved _ _ (fun _ ↦ rfl)
  simp_rw [hmap, stateExpectedCost]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  rw [← Finset.mul_sum]
  gcongr
  have hsum : ∑ o : Fin i, ((Δ p).conj (ℳ.1 o) (ℳ.le_one o)).trace ≤ (Δ p).trace := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simpa [PartialDensityOperator.coe_trace] using ℳ.sum_trace_conj_le (Δ p).2.1
  exact_mod_cast hsum

theorem stateExpectedCost_restrict_add_not (cond : Store Var × ℕ → Prop) [DecidablePred cond]
    (Δ : CostState Var d) :
    stateExpectedCost (Δ.restrict cond) + stateExpectedCost (Δ.restrict (¬ cond ·)) =
      stateExpectedCost Δ := by
  unfold stateExpectedCost
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun p ↦ by by_cases h : cond p <;> simp [h]

theorem stateExpectedCost_ωSup (ch : OmegaCompletePartialOrder.Chain (CostState Var d)) :
    stateExpectedCost (OmegaCompletePartialOrder.ωSup ch) = ⨆ i, stateExpectedCost (ch i) := by
  refine le_antisymm ?_
    (iSup_le fun i ↦ stateExpectedCost_mono (OmegaCompletePartialOrder.le_ωSup ch i))
  rw [stateExpectedCost, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hpt : ∀ p : Store Var × ℕ,
      Filter.Tendsto (fun i ↦ (p.2 : ℝ≥0∞) * ↑(ch i p).trace) Filter.atTop
        (nhds ((p.2 : ℝ≥0∞) * ↑((OmegaCompletePartialOrder.ωSup ch) p).trace)) := fun p ↦ by
    let cp : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
      (ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom p)
    have htr : Filter.Tendsto (fun i ↦ ((cp i).trace : ℝ≥0∞)) Filter.atTop
        (nhds (((OmegaCompletePartialOrder.ωSup cp).trace : ℝ≥0∞))) :=
      (ENNReal.continuous_coe.tendsto _).comp (PartialDensityOperator.tendsto_trace_ωSup cp)
    exact ENNReal.Tendsto.const_mul htr (Or.inr (ENNReal.natCast_ne_top p.2))
  exact le_of_tendsto' (tendsto_finsetSum s fun p _ ↦ hpt p) fun i ↦
    (ENNReal.sum_le_tsum s).trans (le_iSup (fun j ↦ stateExpectedCost (ch j)) i)

end TailQuantities

/-! ## Compositional `MGFBound` Hoare Calculus -/

section MGFCalculus
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- A compositional exponential moment bound: executing `program` under `model` multiplies
`stateMGF t` by at most `M` for every cost-tracked input state `Δ`. -/
def MGFBound (t : ℝ≥0) (model : ControlCostModel d) (program : QProg Var d) (M : ℝ≥0∞) : Prop :=
  ∀ Δ : CostState Var d,
    stateMGF t ((costInterp model program).toStateFun Δ) ≤ M * stateMGF t Δ

namespace MGFBound

/-- Exponential weight `exp(t · w)` in `ℝ≥0∞`. -/
noncomputable abbrev expWeight (t : ℝ≥0) (w : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((t : ℝ) * (w : ℝ)))

theorem mono {t : ℝ≥0} {model : ControlCostModel d} {prog : QProg Var d} {M₁ M₂ : ℝ≥0∞}
    (h : MGFBound t model prog M₁) (hM : M₁ ≤ M₂) : MGFBound t model prog M₂ :=
  fun Δ ↦ (h Δ).trans (by gcongr)

theorem skip (t : ℝ≥0) (model : ControlCostModel d) :
    MGFBound t model (.skip : QProg Var d) 1 := fun Δ ↦ by
  simp [costInterp]

theorem abort (t : ℝ≥0) (model : ControlCostModel d) :
    MGFBound t model (.abort : QProg Var d) 0 := fun Δ ↦ by
  simp [costInterp]

theorem assign (t : ℝ≥0) (model : ControlCostModel d) (x : Var) (e : Expr Var) :
    MGFBound t model (.assign x e) (expWeight t model.assignmentCost) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind, stateMGF_costAssign, stateMGF_charge]

theorem qAssign (t : ℝ≥0) (model : ControlCostModel d) (U : Unitary d) :
    MGFBound t model (.qAssign U : QProg Var d) (expWeight t (model.unitaryCost U)) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind, Q.toStateFun_qAssign, stateMGF_qAssign, stateMGF_charge]

theorem qSet (t : ℝ≥0) (model : ControlCostModel d) :
    MGFBound t model (.qSet : QProg Var d) (expWeight t model.resetCost) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind, Q.toStateFun_qSet, stateMGF_qSet, stateMGF_charge]

theorem qMeasure {i : ℕ} (t : ℝ≥0) (model : ControlCostModel d)
    (x : Var) (ℳ : Measurement d i) :
    MGFBound t model (.qMeasure x ℳ) (expWeight t (model.measurementCost ℳ)) := fun Δ ↦ by
  rw [costInterp, Q.toStateFun_bind]
  exact (stateMGF_costMeasure_le t x ℳ _).trans_eq (stateMGF_charge t _ Δ)

theorem seq {t : ℝ≥0} {model : ControlCostModel d} {c₁ c₂ : QProg Var d} {M₁ M₂ : ℝ≥0∞}
    (h₁ : MGFBound t model c₁ M₁) (h₂ : MGFBound t model c₂ M₂) :
    MGFBound t model (.qSeq c₁ c₂) (M₁ * M₂) := fun Δ ↦ by
  simp only [costInterp, Q.toStateFun_bind]
  calc stateMGF t ((costInterp model c₂).toStateFun ((costInterp model c₁).toStateFun Δ))
      ≤ M₂ * stateMGF t ((costInterp model c₁).toStateFun Δ) := h₂ _
    _ ≤ M₂ * (M₁ * stateMGF t Δ) := by gcongr; exact h₁ Δ
    _ = M₁ * M₂ * stateMGF t Δ := by rw [← mul_assoc, mul_comm M₂ M₁]

theorem qIf {t : ℝ≥0} {model : ControlCostModel d}
    (cond : Store Var → Prop) [DecidablePred cond]
    {yes no : QProg Var d} {M₁ M₂ : ℝ≥0∞}
    (hyes : MGFBound t model yes M₁) (hno : MGFBound t model no M₂) :
    MGFBound t model (.qIf cond yes no) (expWeight t model.branchCost * max M₁ M₂) := fun Δ ↦ by
  simp only [costInterp, Q.toStateFun_bind, Q.toStateFun_cqIf]
  rw [stateMGF_add]
  set Δ' := (charge model.branchCost).toStateFun Δ
  calc stateMGF t ((costInterp model yes).toStateFun (Δ'.restrict fun p ↦ cond p.1)) +
        stateMGF t ((costInterp model no).toStateFun (Δ'.restrict fun p ↦ ¬ cond p.1))
      ≤ max M₁ M₂ * stateMGF t (Δ'.restrict fun p ↦ cond p.1) +
        max M₁ M₂ * stateMGF t (Δ'.restrict fun p ↦ ¬ cond p.1) :=
        add_le_add ((hyes.mono (le_max_left _ _)) _) ((hno.mono (le_max_right _ _)) _)
    _ = max M₁ M₂ * stateMGF t Δ' := by
        rw [← mul_add, stateMGF_restrict_add_not]
    _ = expWeight t model.branchCost * max M₁ M₂ * stateMGF t Δ := by
        rw [stateMGF_charge, ← mul_assoc, mul_comm (max M₁ M₂) (expWeight t model.branchCost)]

/-- **Main Bridge Theorem (`MGFBound → Tail Bound`):** Any compositional `MGFBound` directly
certifies an exponential over-budget probability bound for every input state `initial` and
budget `B : ℕ`. -/
theorem exceedProb_le {t : ℝ≥0} {model : ControlCostModel d} {prog : QProg Var d} {M : ℝ≥0∞}
    (hM : MGFBound t model prog M) (initial : CQState (Store Var) d) (B : ℕ) :
    (exceedProb ((costInterp model prog).toStateFun (liftCost initial)) B : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * M * ↑initial.trace := by
  calc (exceedProb ((costInterp model prog).toStateFun (liftCost initial)) B : ℝ≥0∞)
      ≤ ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
          stateMGF t ((costInterp model prog).toStateFun (liftCost initial)) :=
        exceedProb_le_chernoff t _ B
    _ ≤ ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) *
          (M * stateMGF t (liftCost initial)) := by
        gcongr
        exact hM (liftCost initial)
    _ = ENNReal.ofReal (Real.exp (-((t : ℝ) * ((B + 1 : ℕ) : ℝ)))) * M * ↑initial.trace := by
        rw [stateMGF_liftCost, mul_assoc]

/-- **Unbounded `qWhile` Geometric Supermartingale / Cramér MGF Theorem:**
If each guarded iteration (charging `loopGuardCost` plus `body`) contracts the active-branch MGF
by ratio `r` and transfers at most `e` times its MGF to the exited branch, then the unbounded
`qWhile` loop satisfies the closed-form geometric MGF bound `max 1 (e * (1 - r)⁻¹)`.

For a uniform repeat-until-success loop with per-attempt cost `c` and exit probability `p`,
setting `e = p · exp(t · c)` and `r = (1 - p) · exp(t · c) < 1` yields a closed-form upper bound
matching `p · exp(t · c) / (1 - (1 - p) · exp(t · c))` (in `max 1` to cover initially exited
states) without `4^n` matrix enumeration. -/
theorem qWhile_geometric {t : ℝ≥0} {model : ControlCostModel d}
    {guard : Store Var → Prop} [DecidablePred guard] {body : QProg Var d}
    {r e : ℝ≥0∞}
    (hstay : ∀ Δ : CostState Var d,
      stateMGF t ((((do charge model.loopGuardCost; costInterp model body) :
        Q (Store Var × ℕ) d Unit).toStateFun Δ).restrict fun p ↦ guard p.1) ≤
        r * stateMGF t Δ)
    (hexit : ∀ Δ : CostState Var d,
      stateMGF t ((((do charge model.loopGuardCost; costInterp model body) :
        Q (Store Var × ℕ) d Unit).toStateFun Δ).restrict fun p ↦ ¬ guard p.1) ≤
        e * stateMGF t Δ) :
    MGFBound t model (.qWhile guard body) (max 1 (e * (1 - r)⁻¹)) := by
  intro Δ
  let loopStep : Q (Store Var × ℕ) d Unit := do charge model.loopGuardCost; costInterp model body
  let g : Store Var × ℕ → Prop := fun p ↦ guard p.1
  have hrec : ∀ (n : ℕ) (s : CostState Var d),
      stateMGF t ((whileRec loopStep g n).toStateFun s) ≤
        stateMGF t (s.restrict (¬ g ·)) +
          e * (1 - r)⁻¹ * stateMGF t (s.restrict g) := by
    intro n
    induction n with
    | zero =>
        intro s
        simp [whileRec]
    | succ n ih =>
        intro s
        simp only [whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure]
        rw [stateMGF_add]
        set s' := loopStep.toStateFun (s.restrict g)
        have hgeom : e + e * (1 - r)⁻¹ * r = e * (1 - r)⁻¹ := by
          have h1 : 1 + (1 - r)⁻¹ * r = (1 - r)⁻¹ := by
            conv_rhs => rw [← ENNReal.tsum_geometric, tsum_eq_zero_add' ENNReal.summable, pow_zero]
            congr 1
            rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
            exact tsum_congr fun k ↦ (pow_succ r k).symm
          calc e + e * (1 - r)⁻¹ * r
              = e * (1 + (1 - r)⁻¹ * r) := by rw [mul_add, mul_one, mul_assoc]
            _ = e * (1 - r)⁻¹ := by rw [h1]
        calc stateMGF t ((whileRec loopStep g n).toStateFun s') + stateMGF t (s.restrict (¬ g ·))
            ≤ (stateMGF t (s'.restrict (¬ g ·)) + e * (1 - r)⁻¹ * stateMGF t (s'.restrict g)) +
                stateMGF t (s.restrict (¬ g ·)) := by gcongr; exact ih s'
          _ ≤ (e * stateMGF t (s.restrict g) + e * (1 - r)⁻¹ * (r * stateMGF t (s.restrict g))) +
                stateMGF t (s.restrict (¬ g ·)) := by
              gcongr
              · exact hexit (s.restrict g)
              · exact hstay (s.restrict g)
          _ = stateMGF t (s.restrict (¬ g ·)) +
                (e + e * (1 - r)⁻¹ * r) * stateMGF t (s.restrict g) := by
              rw [add_comm, ← mul_assoc, ← add_mul]
          _ = stateMGF t (s.restrict (¬ g ·)) +
                e * (1 - r)⁻¹ * stateMGF t (s.restrict g) := by
              rw [hgeom]
  simp only [costInterp, Q.toStateFun_ωSup]
  let ch : OmegaCompletePartialOrder.Chain (CostState Var d) :=
    (OmegaCompletePartialOrder.Chain.map
      ⟨whileRec loopStep g, whileRec_monotone loopStep g⟩ Q.toStateFunEmb.toOrderHom).map
      (Pi.evalOrderHom Δ)
  change stateMGF t (OmegaCompletePartialOrder.ωSup ch) ≤ _
  rw [stateMGF_ωSup]
  refine iSup_le fun n ↦ ?_
  calc stateMGF t ((whileRec loopStep g n).toStateFun Δ)
      ≤ stateMGF t (Δ.restrict (¬ g ·)) + e * (1 - r)⁻¹ * stateMGF t (Δ.restrict g) :=
        hrec n Δ
    _ ≤ max 1 (e * (1 - r)⁻¹) * stateMGF t (Δ.restrict (¬ g ·)) +
        max 1 (e * (1 - r)⁻¹) * stateMGF t (Δ.restrict g) := by
        refine add_le_add ?_ ?_
        · calc stateMGF t (Δ.restrict (¬ g ·))
              = 1 * stateMGF t (Δ.restrict (¬ g ·)) := (one_mul _).symm
            _ ≤ max 1 (e * (1 - r)⁻¹) * stateMGF t (Δ.restrict (¬ g ·)) := by
                gcongr; exact le_max_left _ _
        · gcongr; exact le_max_right _ _
    _ = max 1 (e * (1 - r)⁻¹) * stateMGF t Δ := by
        rw [← mul_add, add_comm, stateMGF_restrict_add_not]

end MGFBound

end MGFCalculus

/-! ## First-Moment Bridge (`stateExpectedCost` vs. `expectedControlCost`) -/

section FirstMomentBridge
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- **Unconditional First-Moment Inequality:** For every program (including `abort`, incomplete
measurements, and divergent `qWhile` loops) and every cost-tracked input state `Δ`, the expected
accumulated cost of the output state is bounded above by the initial expected cost plus the
branch-weighted `expectedControlCost` of the erased state. -/
theorem stateExpectedCost_costInterp_le (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) :
    stateExpectedCost ((costInterp model prog).toStateFun Δ) ≤
      stateExpectedCost Δ + expectedControlCost model prog (eraseCost Δ) := by
  induction prog generalizing Δ with
  | skip => simp [costInterp, expectedControlCost]
  | abort => simp [costInterp, expectedControlCost]
  | assign x e =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, stateExpectedCost_costAssign,
        stateExpectedCost_charge, trace_eraseCost]
      exact le_rfl
  | qMeasure x ℳ =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, trace_eraseCost]
      exact (stateExpectedCost_costMeasure_le x ℳ _).trans_eq (stateExpectedCost_charge _ Δ)
  | qSet =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, Q.toStateFun_qSet,
        stateExpectedCost_qSet, stateExpectedCost_charge, trace_eraseCost]
      exact le_rfl
  | qAssign U =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, Q.toStateFun_qAssign,
        stateExpectedCost_qAssign, stateExpectedCost_charge, trace_eraseCost]
      exact le_rfl
  | qSeq c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind]
      calc stateExpectedCost ((costInterp model c₂).toStateFun ((costInterp model c₁).toStateFun Δ))
          ≤ stateExpectedCost ((costInterp model c₁).toStateFun Δ) +
              expectedControlCost model c₂ (eraseCost ((costInterp model c₁).toStateFun Δ)) :=
            ih₂ _
        _ ≤ (stateExpectedCost Δ + expectedControlCost model c₁ (eraseCost Δ)) +
              expectedControlCost model c₂ ((interp c₁).toStateFun (eraseCost Δ)) := by
            rw [eraseCost_costInterp]
            gcongr
            exact ih₁ Δ
        _ = stateExpectedCost Δ +
              (expectedControlCost model c₁ (eraseCost Δ) +
                expectedControlCost model c₂ ((interp c₁).toStateFun (eraseCost Δ))) :=
            add_assoc _ _ _
  | qIf b c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, Q.toStateFun_cqIf]
      rw [stateExpectedCost_add]
      set Δ' := (charge model.branchCost).toStateFun Δ
      have her₁ : eraseCost (Δ'.restrict fun p ↦ b p.1) = (eraseCost Δ).restrict b := by
        rw [eraseCost_restrict, eraseCost_charge]
      have her₂ : eraseCost (Δ'.restrict fun p ↦ ¬ b p.1) = (eraseCost Δ).restrict (¬ b ·) := by
        rw [eraseCost_restrict (fun s ↦ ¬ b s), eraseCost_charge]
      calc stateExpectedCost ((costInterp model c₁).toStateFun (Δ'.restrict fun p ↦ b p.1)) +
            stateExpectedCost ((costInterp model c₂).toStateFun (Δ'.restrict fun p ↦ ¬ b p.1))
          ≤ (stateExpectedCost (Δ'.restrict fun p ↦ b p.1) +
              expectedControlCost model c₁ ((eraseCost Δ).restrict b)) +
            (stateExpectedCost (Δ'.restrict fun p ↦ ¬ b p.1) +
              expectedControlCost model c₂ ((eraseCost Δ).restrict (¬ b ·))) := by
            rw [← her₁, ← her₂]
            exact add_le_add (ih₁ _) (ih₂ _)
        _ = (stateExpectedCost (Δ'.restrict fun p ↦ b p.1) +
              stateExpectedCost (Δ'.restrict fun p ↦ ¬ b p.1)) +
            (expectedControlCost model c₁ ((eraseCost Δ).restrict b) +
              expectedControlCost model c₂ ((eraseCost Δ).restrict (¬ b ·))) :=
            add_add_add_comm _ _ _ _
        _ = stateExpectedCost Δ +
              (↑(eraseCost Δ).trace * ↑model.branchCost +
                expectedControlCost model c₁ ((eraseCost Δ).restrict b) +
                expectedControlCost model c₂ ((eraseCost Δ).restrict (¬ b ·))) := by
            rw [stateExpectedCost_restrict_add_not, stateExpectedCost_charge, trace_eraseCost]
            ac_rfl
  | qWhile b body ih =>
      let loopStep : Q (Store Var × ℕ) d Unit :=
        do charge model.loopGuardCost; costInterp model body
      let g : Store Var × ℕ → Prop := fun p ↦ b p.1
      let stepCost : CQState (Store Var) d → ℝ≥0∞ :=
        fun s ↦ ↑s.trace * ↑model.loopGuardCost + expectedControlCost model body s
      have hrec : ∀ (n : ℕ) (s : CostState Var d),
          stateExpectedCost ((whileRec loopStep g n).toStateFun s) ≤
            stateExpectedCost s +
              whileRecCost stepCost (interp body).toStateFun b n (eraseCost s) := by
        intro n
        induction n with
        | zero => intro s; simp [whileRec]
        | succ n ihn =>
            intro s
            simp only [whileRec_succ, whileRecCost_succ, Q.toStateFun_cqIf, Q.toStateFun_bind,
              Q.toStateFun_pure]
            rw [stateExpectedCost_add]
            set s₁ := (charge model.loopGuardCost).toStateFun (s.restrict g)
            set s' := (costInterp model body).toStateFun s₁
            have her₁ : eraseCost s₁ = (eraseCost s).restrict b := by
              rw [eraseCost_charge, eraseCost_restrict]
            have her' : eraseCost s' = (interp body).toStateFun ((eraseCost s).restrict b) := by
              rw [eraseCost_costInterp, her₁]
            calc stateExpectedCost ((whileRec loopStep g n).toStateFun s') +
                  stateExpectedCost (s.restrict (¬ g ·))
                ≤ (stateExpectedCost s' +
                    whileRecCost stepCost (interp body).toStateFun b n (eraseCost s')) +
                  stateExpectedCost (s.restrict (¬ g ·)) := by
                  gcongr; exact ihn s'
              _ ≤ ((stateExpectedCost s₁ + expectedControlCost model body (eraseCost s₁)) +
                    whileRecCost stepCost (interp body).toStateFun b n (eraseCost s')) +
                  stateExpectedCost (s.restrict (¬ g ·)) := by
                  gcongr; exact ih s₁
              _ = (stateExpectedCost (s.restrict g) + stateExpectedCost (s.restrict (¬ g ·))) +
                    (stepCost ((eraseCost s).restrict b) +
                      whileRecCost stepCost (interp body).toStateFun b n
                        ((interp body).toStateFun ((eraseCost s).restrict b))) := by
                  rw [her', her₁, stateExpectedCost_charge]
                  have htr : (s.restrict g).trace = ((eraseCost s).restrict b).trace := by
                    rw [← trace_eraseCost, eraseCost_restrict]
                  rw [htr]
                  dsimp only [stepCost]
                  ac_rfl
              _ = stateExpectedCost s +
                    (stepCost ((eraseCost s).restrict b) +
                      whileRecCost stepCost (interp body).toStateFun b n
                        ((interp body).toStateFun ((eraseCost s).restrict b))) := by
                  rw [stateExpectedCost_restrict_add_not]
      simp only [costInterp, expectedControlCost, Q.toStateFun_ωSup]
      let ch : OmegaCompletePartialOrder.Chain (CostState Var d) :=
        (OmegaCompletePartialOrder.Chain.map
          ⟨whileRec loopStep g, whileRec_monotone loopStep g⟩ Q.toStateFunEmb.toOrderHom).map
          (Pi.evalOrderHom Δ)
      change stateExpectedCost (OmegaCompletePartialOrder.ωSup ch) ≤ _
      rw [stateExpectedCost_ωSup]
      refine iSup_le fun n ↦ (hrec n Δ).trans ?_
      gcongr
      exact le_iSup (fun m ↦ whileRecCost stepCost (interp body).toStateFun b m (eraseCost Δ)) n

/-- Starting at accumulated cost `0`, the output expected cost is unconditionally bounded above by
`expectedControlCost`. -/
theorem stateExpectedCost_costInterp_liftCost_le (model : ControlCostModel d)
    (prog : QProg Var d) (initial : CQState (Store Var) d) :
    stateExpectedCost ((costInterp model prog).toStateFun (liftCost initial)) ≤
      expectedControlCost model prog initial := by
  simpa only [stateExpectedCost_liftCost, zero_add, eraseCost_liftCost] using
    stateExpectedCost_costInterp_le model prog (liftCost initial)

end FirstMomentBridge

/-! ### Additivity and cost-counter monotonicity of `costInterp` -/

section AdditivityHelpers
open scoped Matrix MatrixOrder
variable {d : ℕ}

private lemma nnreal_eq_of_add_eq {a₁ b₁ a₂ b₂ : ℝ≥0}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (heq : a₁ + a₂ = b₁ + b₂) :
    a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨le_antisymm h₁ (le_of_not_gt fun hlt ↦ (add_lt_add_of_lt_of_le hlt h₂).ne heq),
   le_antisymm h₂ (le_of_not_gt fun hlt ↦ (add_lt_add_of_le_of_lt h₁ hlt).ne heq)⟩

private lemma nnreal_eq_of_tsum_eq {α : Type*} {f g : α → ℝ≥0}
    (hf : Summable f) (hg : Summable g) (hle : ∀ a, f a ≤ g a)
    (heq : ∑' a, f a = ∑' a, g a) (a : α) : f a = g a := by
  have hfc := NNReal.summable_coe.mpr hf
  have hgc := NNReal.summable_coe.mpr hg
  have h0 : ∑' x, ((g x : ℝ) - f x) = 0 := by
    rw [hgc.tsum_sub hfc, ← NNReal.coe_tsum, ← NNReal.coe_tsum, heq, sub_self]
  have hle0 : (g a : ℝ) - f a ≤ 0 := h0 ▸
    le_hasSum (hgc.sub hfc).hasSum a fun x _ ↦ sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hle x))
  exact NNReal.coe_injective (le_antisymm (NNReal.coe_le_coe.mpr (hle a)) (sub_nonpos.mp hle0))

private lemma cqState_add_zero {State : Type*} (Δ : CQState State d)
    (h : Δ.trace + (0 : CQState State d).trace ≤ 1) :
    Δ.add 0 h = Δ :=
  Subtype.ext <| funext fun σ ↦ Subtype.ext (add_zero (Δ σ).1)

private lemma cqState_restrict_add {State : Type*} (cond : State → Prop) [DecidablePred cond]
    (Δ₁ Δ₂ : CQState State d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (Δ₁.add Δ₂ h).restrict cond =
      (Δ₁.restrict cond).add (Δ₂.restrict cond)
        ((add_le_add (Δ₁.trace_restrict_le cond) (Δ₂.trace_restrict_le cond)).trans h) :=
  Subtype.ext <| funext fun σ ↦ Subtype.ext <| by by_cases hc : cond σ <;> simp [hc]

private lemma cqState_conj_add {State : Type*} (M : Matrix (Fin d) (Fin d) ℂ) (hM : Mᴴ * M ≤ 1)
    (Δ₁ Δ₂ : CQState State d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (Δ₁.add Δ₂ h).conj M hM =
      (Δ₁.conj M hM).add (Δ₂.conj M hM)
        ((add_le_add (Δ₁.trace_conj_le M hM) (Δ₂.trace_conj_le M hM)).trans h) :=
  Subtype.ext <| funext fun σ ↦ Subtype.ext <| Subtype.ext <| by
    change M * ((Δ₁ σ).1.mat + (Δ₂ σ).1.mat) * Mᴴ =
      M * (Δ₁ σ).1.mat * Mᴴ + M * (Δ₂ σ).1.mat * Mᴴ
    simp [mul_add, add_mul]

private lemma cqState_qSet_add [NeZero d] {State : Type*} (Δ₁ Δ₂ : CQState State d)
    (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (Δ₁.add Δ₂ h).qSet =
      Δ₁.qSet.add Δ₂.qSet (by simpa [CQState.trace_qSet] using h) := by
  have hsingle_add (r₁ r₂ : ℝ) :
      HermitianMat.single (0 : Fin d) (r₁ + r₂) =
        HermitianMat.single (0 : Fin d) r₁ + HermitianMat.single (0 : Fin d) r₂ := by
    apply Subtype.ext
    ext i j
    change Matrix.single 0 0 ((r₁ + r₂ : ℝ) : ℂ) i j =
      Matrix.single 0 0 (r₁ : ℂ) i j + Matrix.single 0 0 (r₂ : ℂ) i j
    simp only [Matrix.single_apply]
    split_ifs <;> simp
  refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
  change HermitianMat.single (0 : Fin d) (((Δ₁.add Δ₂ h) σ).trace : ℝ) =
    HermitianMat.single (0 : Fin d) ((Δ₁ σ).trace : ℝ) +
      HermitianMat.single (0 : Fin d) ((Δ₂ σ).trace : ℝ)
  simpa [CQState.add_coe, PartialDensityOperator.trace_add, NNReal.coe_add] using
    hsingle_add ((Δ₁ σ).trace : ℝ) ((Δ₂ σ).trace : ℝ)

private lemma cqCostMeasure_add {Var : Type} [DecidableEq Var] {i : ℕ}
    (x : Var) (ℳ : Measurement d i) (Δ₁ Δ₂ : CostState Var d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    cqCostMeasure x ℳ (Δ₁.add Δ₂ h) =
      (cqCostMeasure x ℳ Δ₁).add (cqCostMeasure x ℳ Δ₂)
        ((add_le_add (trace_cqCostMeasure_le x ℳ Δ₁) (trace_cqCostMeasure_le x ℳ Δ₂)).trans h) := by
  unfold cqCostMeasure
  have hterm (o : Fin i) :
      ((Δ₁.add Δ₂ h).conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x ↑o.1, p.2)) =
        ((Δ₁.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x ↑o.1, p.2))).add
          ((Δ₂.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x ↑o.1, p.2)))
          (by simpa [CQState.trace_map] using
            (add_le_add (Δ₁.trace_conj_le _ _) (Δ₂.trace_conj_le _ _)).trans h) := by
    rw [cqState_conj_add, map_add]
  refine Subtype.ext <| funext fun p ↦ Subtype.ext ?_
  change (∑ o : Fin i, (((Δ₁.add Δ₂ h).conj (ℳ.1 o) (ℳ.le_one o)).map
      (fun p ↦ (p.1.subst x ↑o.1, p.2)) p).1) =
    (∑ o : Fin i, (((Δ₁.conj (ℳ.1 o) (ℳ.le_one o)).map
      (fun p ↦ (p.1.subst x ↑o.1, p.2)) p).1)) +
    (∑ o : Fin i, (((Δ₂.conj (ℳ.1 o) (ℳ.le_one o)).map
      (fun p ↦ (p.1.subst x ↑o.1, p.2)) p).1))
  simp_rw [hterm]
  exact Finset.sum_add_distrib

private lemma cqState_ωSup_add {State : Type*}
    (ch₁ ch₂ : OmegaCompletePartialOrder.Chain (CQState State d))
    (h : ∀ i, (ch₁ i).trace + (ch₂ i).trace ≤ 1) :
    ∃ hsup : (OmegaCompletePartialOrder.ωSup ch₁).trace +
        (OmegaCompletePartialOrder.ωSup ch₂).trace ≤ 1,
      OmegaCompletePartialOrder.ωSup
          ⟨fun i ↦ (ch₁ i).add (ch₂ i) (h i),
            fun _ _ hij ↦ CQState.add_mono (ch₁.monotone hij) (ch₂.monotone hij)⟩ =
        (OmegaCompletePartialOrder.ωSup ch₁).add (OmegaCompletePartialOrder.ωSup ch₂) hsup := by
  let chAdd : OmegaCompletePartialOrder.Chain (CQState State d) :=
    ⟨fun i ↦ (ch₁ i).add (ch₂ i) (h i),
      fun _ _ hij ↦ CQState.add_mono (ch₁.monotone hij) (ch₂.monotone hij)⟩
  have hpt : ∀ σ : State,
      ((OmegaCompletePartialOrder.ωSup chAdd) σ).1 =
        ((OmegaCompletePartialOrder.ωSup ch₁) σ).1 +
          ((OmegaCompletePartialOrder.ωSup ch₂) σ).1 := fun σ ↦ by
    have ht : ∀ ch : OmegaCompletePartialOrder.Chain (CQState State d),
        Filter.Tendsto (fun i ↦ (ch i σ).1) Filter.atTop
          (nhds ((OmegaCompletePartialOrder.ωSup ch) σ).1) := fun ch ↦
      (continuous_subtype_val.tendsto _).comp
        (OmegaCompletePartialOrder.tendsto_ωSup
          ((ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom σ)))
    exact tendsto_nhds_unique (ht chAdd) ((ht ch₁).add (ht ch₂))
  have htr : (OmegaCompletePartialOrder.ωSup ch₁).trace +
      (OmegaCompletePartialOrder.ωSup ch₂).trace ≤ 1 := by
    have hhs : HasSum (fun σ ↦ ((OmegaCompletePartialOrder.ωSup chAdd) σ).trace)
        ((OmegaCompletePartialOrder.ωSup ch₁).trace +
          (OmegaCompletePartialOrder.ωSup ch₂).trace) := by
      refine ((OmegaCompletePartialOrder.ωSup ch₁).hasSum_trace.add
        (OmegaCompletePartialOrder.ωSup ch₂).hasSum_trace).congr_fun fun σ ↦ ?_
      have htrσ := congrArg HermitianMat.trace (hpt σ)
      exact NNReal.coe_injective (by simpa [PartialDensityOperator.coe_trace] using htrσ)
    rw [← (OmegaCompletePartialOrder.ωSup chAdd).trace_eq_of_hasSum_trace hhs]
    exact (OmegaCompletePartialOrder.ωSup chAdd).trace_le_one
  exact ⟨htr, Subtype.ext <| funext fun σ ↦ Subtype.ext (hpt σ)⟩

private lemma cqIf_add {State : Type} (cond : State → Prop) [DecidablePred cond]
    (S₁ S₂ : Q State d Unit)
    (h₁ : ∀ Δ₁ Δ₂ h, S₁.toStateFun (Δ₁.add Δ₂ h) = (S₁.toStateFun Δ₁).add (S₁.toStateFun Δ₂)
      ((add_le_add (S₁.trace_toStateFun_le Δ₁) (S₁.trace_toStateFun_le Δ₂)).trans h))
    (h₂ : ∀ Δ₁ Δ₂ h, S₂.toStateFun (Δ₁.add Δ₂ h) = (S₂.toStateFun Δ₁).add (S₂.toStateFun Δ₂)
      ((add_le_add (S₂.trace_toStateFun_le Δ₁) (S₂.trace_toStateFun_le Δ₂)).trans h))
    (Δ₁ Δ₂ : CQState State d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (cqIf cond S₁ S₂).toStateFun (Δ₁.add Δ₂ h) =
      ((cqIf cond S₁ S₂).toStateFun Δ₁).add ((cqIf cond S₁ S₂).toStateFun Δ₂)
        ((add_le_add ((cqIf cond S₁ S₂).trace_toStateFun_le Δ₁)
          ((cqIf cond S₁ S₂).trace_toStateFun_le Δ₂)).trans h) := by
  simp only [Q.toStateFun_cqIf, cqState_restrict_add, h₁, h₂]
  exact Subtype.ext <| funext fun σ ↦ Subtype.ext (add_add_add_comm _ _ _ _)

private lemma whileRec_add {State : Type} (step : Q State d Unit)
    (hstep : ∀ Δ₁ Δ₂ h, step.toStateFun (Δ₁.add Δ₂ h) =
      (step.toStateFun Δ₁).add (step.toStateFun Δ₂)
        ((add_le_add (step.trace_toStateFun_le Δ₁) (step.trace_toStateFun_le Δ₂)).trans h))
    (b : State → Prop) [DecidablePred b] (n : ℕ)
    (Δ₁ Δ₂ : CQState State d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (whileRec step b n).toStateFun (Δ₁.add Δ₂ h) =
      ((whileRec step b n).toStateFun Δ₁).add ((whileRec step b n).toStateFun Δ₂)
        ((add_le_add ((whileRec step b n).trace_toStateFun_le Δ₁)
          ((whileRec step b n).trace_toStateFun_le Δ₂)).trans h) := by
  induction n generalizing Δ₁ Δ₂ with
  | zero => exact (cqState_add_zero 0 _).symm
  | succ n ih =>
      rw [whileRec_succ]
      exact cqIf_add b _ _ (fun A B hab ↦ by rw [Q.toStateFun_bind, hstep, ih]; rfl)
        (fun _ _ _ ↦ rfl) Δ₁ Δ₂ h

private lemma map_eq_zero_of_lt {Var : Type} (f : Store Var × ℕ → Store Var × ℕ)
    (hf : ∀ p, p.2 ≤ (f p).2) {k₀ : ℕ} {Δ : CostState Var d} (hΔ : ∀ p, p.2 < k₀ → Δ p = 0)
    (q : Store Var × ℕ) (hq : q.2 < k₀) : (Δ.map f) q = 0 := by
  refine Subtype.ext ?_
  change (∑' p : {p // f p = q}, (Δ p.1).1) = 0
  have h0 : ∀ p : {p // f p = q}, (Δ p.1).1 = 0 := fun p ↦ by
    have hp : p.1.2 < k₀ := (hf p.1).trans_lt (by rwa [show f p.1 = q from p.2])
    simp [hΔ p.1 hp]
  exact (tsum_congr h0).trans tsum_zero

/-- Remaining state after `n` guarded loop steps (before the `(n + 1)`-th guard split). -/
private noncomputable def loopState {State : Type}
    (step : Q State d Unit) (g : State → Prop) [DecidablePred g] :
    ℕ → CQState State d → CQState State d
  | 0, Δ => Δ
  | n + 1, Δ => loopState step g n (step.toStateFun (Δ.restrict g))

private lemma trace_whileRec_add_loopState_le {State : Type}
    (step : Q State d Unit) (g : State → Prop) [DecidablePred g]
    (n : ℕ) (Δ : CQState State d) :
    ((whileRec step g n).toStateFun Δ).trace + (loopState step g n Δ).trace ≤ Δ.trace := by
  induction n generalizing Δ with
  | zero => simp [loopState]
  | succ n ih =>
      simp only [whileRec_succ, loopState, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure,
        CQState.trace_add]
      calc ((whileRec step g n).toStateFun (step.toStateFun (Δ.restrict g))).trace +
            (Δ.restrict (¬ g ·)).trace +
            (loopState step g n (step.toStateFun (Δ.restrict g))).trace
          = (((whileRec step g n).toStateFun (step.toStateFun (Δ.restrict g))).trace +
              (loopState step g n (step.toStateFun (Δ.restrict g))).trace) +
            (Δ.restrict (¬ g ·)).trace := add_right_comm _ _ _
        _ ≤ (step.toStateFun (Δ.restrict g)).trace + (Δ.restrict (¬ g ·)).trace :=
            add_le_add (ih _) le_rfl
        _ ≤ (Δ.restrict g).trace + (Δ.restrict (¬ g ·)).trace :=
            add_le_add (step.trace_toStateFun_le _) le_rfl
        _ = Δ.trace := Δ.trace_restrict_add_trace_restrict_not g

private lemma whileRec_add_eq {State : Type}
    (step : Q State d Unit) (g : State → Prop) [DecidablePred g]
    (N M : ℕ) (Δ : CQState State d) :
    (whileRec step g (N + M)).toStateFun Δ =
      ((whileRec step g M).toStateFun (loopState step g N Δ)).add
        ((whileRec step g N).toStateFun Δ)
        (by
          calc ((whileRec step g M).toStateFun (loopState step g N Δ)).trace +
                ((whileRec step g N).toStateFun Δ).trace
              ≤ (loopState step g N Δ).trace + ((whileRec step g N).toStateFun Δ).trace :=
                add_le_add ((whileRec step g M).trace_toStateFun_le _) le_rfl
            _ = ((whileRec step g N).toStateFun Δ).trace + (loopState step g N Δ).trace :=
                add_comm _ _
            _ ≤ Δ.trace := trace_whileRec_add_loopState_le step g N Δ
            _ ≤ 1 := Δ.trace_le_one) := by
  induction N generalizing Δ with
  | zero =>
      simp only [Nat.zero_add, loopState, whileRec_zero, Q.toStateFun_abort, Pi.zero_apply]
      exact (cqState_add_zero _ _).symm
  | succ N ih =>
      refine Subtype.ext <| funext fun σ ↦ Subtype.ext ?_
      have hrec := congrArg (fun s : CQState State d ↦ (s σ).1)
        (ih (step.toStateFun (Δ.restrict g)))
      rw [Nat.succ_add]
      change (((whileRec step g (N + M + 1)).toStateFun Δ) σ).1 =
        (((whileRec step g M).toStateFun
            (loopState step g N (step.toStateFun (Δ.restrict g)))) σ).1 +
        (((whileRec step g (N + 1)).toStateFun Δ) σ).1
      rw [whileRec_succ, whileRec_succ]
      simp only [Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure, CQState.add_coe,
        PartialDensityOperator.add_coe] at hrec ⊢
      rw [hrec, add_assoc]

private lemma eraseCost_loopState {Var : Type}
    (step : Q (Store Var × ℕ) d Unit) (body : Q (Store Var) d Unit)
    (hstep : ∀ Δ : CostState Var d, eraseCost (step.toStateFun Δ) = body.toStateFun (eraseCost Δ))
    (b : Store Var → Prop) [DecidablePred b] (n : ℕ) (Δ : CostState Var d) :
    eraseCost (loopState step (fun p ↦ b p.1) n Δ) =
      loopState body b n (eraseCost Δ) := by
  induction n generalizing Δ with
  | zero => rfl
  | succ n ih => simp only [loopState, ih, hstep, eraseCost_restrict]

end AdditivityHelpers

/-! ### Exact single-state trace-preserving first-moment equality -/

section ExactFirstMoment
variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- **Linearity / Additivity of `costInterp`:** For every program (including `qWhile`) and every
pair of cost-tracked states with combined trace at most `1`, `costInterp` distributes over
`CQState.add`. -/
theorem costInterp_add (model : ControlCostModel d) (prog : QProg Var d)
    (Δ₁ Δ₂ : CostState Var d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    (costInterp model prog).toStateFun (Δ₁.add Δ₂ h) =
      ((costInterp model prog).toStateFun Δ₁).add ((costInterp model prog).toStateFun Δ₂)
        ((add_le_add ((costInterp model prog).trace_toStateFun_le Δ₁)
          ((costInterp model prog).trace_toStateFun_le Δ₂)).trans h) := by
  induction prog generalizing Δ₁ Δ₂ with
  | skip => rfl
  | abort => exact (cqState_add_zero 0 _).symm
  | assign x e =>
      simp only [costInterp, Q.toStateFun_bind, toStateFun_charge, toStateFun_costAssign, map_add]
  | qMeasure x ℳ =>
      simp only [costInterp, Q.toStateFun_bind, toStateFun_charge, toStateFun_costMeasure,
        map_add, cqCostMeasure_add]
  | qSet =>
      simp only [costInterp, Q.toStateFun_bind, toStateFun_charge, Q.toStateFun_qSet,
        map_add, cqState_qSet_add]
  | qAssign U =>
      simp only [costInterp, Q.toStateFun_bind, toStateFun_charge, Q.toStateFun_qAssign,
        map_add, CQState.qAssign, cqState_conj_add]
  | qSeq c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, Q.toStateFun_bind]
      rw [ih₁, ih₂]
  | qIf b c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, Q.toStateFun_bind, toStateFun_charge, map_add]
      exact cqIf_add _ _ _ (fun A B hab ↦ ih₁ A B hab) (fun A B hab ↦ ih₂ A B hab) _ _ _
  | qWhile b body ih =>
      let loopStep : Q (Store Var × ℕ) d Unit :=
        do charge model.loopGuardCost; costInterp model body
      let g : Store Var × ℕ → Prop := fun p ↦ b p.1
      have hstep : ∀ A B hab, loopStep.toStateFun (A.add B hab) =
          (loopStep.toStateFun A).add (loopStep.toStateFun B)
            ((add_le_add (loopStep.trace_toStateFun_le A)
              (loopStep.trace_toStateFun_le B)).trans hab) := fun A B hab ↦ by
        simp only [loopStep, Q.toStateFun_bind, toStateFun_charge, map_add, ih]
      let mkCh : CostState Var d → OmegaCompletePartialOrder.Chain (CostState Var d) := fun s ↦
        (OmegaCompletePartialOrder.Chain.map
          ⟨whileRec loopStep g, whileRec_monotone loopStep g⟩ Q.toStateFunEmb.toOrderHom).map
          (Pi.evalOrderHom s)
      have hch : ∀ n, (mkCh Δ₁ n).trace + (mkCh Δ₂ n).trace ≤ 1 := fun n ↦
        (add_le_add ((whileRec loopStep g n).trace_toStateFun_le Δ₁)
          ((whileRec loopStep g n).trace_toStateFun_le Δ₂)).trans h
      obtain ⟨_, hω⟩ := cqState_ωSup_add (mkCh Δ₁) (mkCh Δ₂) hch
      have heq : mkCh (Δ₁.add Δ₂ h) =
          ⟨fun n ↦ (mkCh Δ₁ n).add (mkCh Δ₂ n) (hch n),
            fun _ _ hij ↦ CQState.add_mono ((mkCh Δ₁).monotone hij) ((mkCh Δ₂).monotone hij)⟩ :=
        DFunLike.ext _ _ fun n ↦ whileRec_add loopStep hstep g n Δ₁ Δ₂ h
      simp only [costInterp, Q.toStateFun_ωSup]
      change OmegaCompletePartialOrder.ωSup (mkCh (Δ₁.add Δ₂ h)) =
        (OmegaCompletePartialOrder.ωSup (mkCh Δ₁)).add (OmegaCompletePartialOrder.ωSup (mkCh Δ₂)) _
      rw [heq, hω]

private lemma costInterp_eq_zero_of_lt (model : ControlCostModel d) (prog : QProg Var d)
    {k₀ : ℕ} {Δ : CostState Var d} (hΔ : ∀ p, p.2 < k₀ → Δ p = 0) :
    ∀ p, p.2 < k₀ → ((costInterp model prog).toStateFun Δ) p = 0 := by
  induction prog generalizing Δ with
  | skip => exact hΔ
  | abort => intro _ _; rfl
  | assign x e =>
      intro q hq
      rw [costInterp, Q.toStateFun_bind, toStateFun_costAssign, toStateFun_charge]
      exact map_eq_zero_of_lt (fun p ↦ (p.1.subst x e, p.2)) (fun _ ↦ le_rfl)
        (map_eq_zero_of_lt (fun p ↦ (p.1, p.2 + model.assignmentCost))
          (fun p ↦ Nat.le_add_right p.2 _) hΔ) q hq
  | qMeasure x ℳ =>
      intro q hq
      rw [costInterp, Q.toStateFun_bind, toStateFun_costMeasure, toStateFun_charge]
      refine Subtype.ext ?_
      change (∑ o : Fin _, (((Δ.map _).conj (ℳ.1 o) (ℳ.le_one o)).map _ q).1) = 0
      refine Finset.sum_eq_zero fun o _ ↦ ?_
      have hconj : ∀ p, p.2 < k₀ →
          ((Δ.map fun p ↦ (p.1, p.2 + model.measurementCost ℳ)).conj (ℳ.1 o) (ℳ.le_one o)) p =
            0 := fun p hp ↦ by
        have hz := map_eq_zero_of_lt (fun r ↦ (r.1, r.2 + model.measurementCost ℳ))
          (fun r ↦ Nat.le_add_right r.2 _) hΔ p hp
        exact Subtype.ext <| by simp [CQState.conj, hz]
      exact congrArg Subtype.val
        (map_eq_zero_of_lt (fun p ↦ (p.1.subst x ↑o.1, p.2)) (fun _ ↦ le_rfl) hconj q hq)
  | qSet =>
      intro q hq
      rw [costInterp, Q.toStateFun_bind, Q.toStateFun_qSet, toStateFun_charge]
      have hz := map_eq_zero_of_lt (fun p ↦ (p.1, p.2 + model.resetCost))
        (fun p ↦ Nat.le_add_right p.2 _) hΔ q hq
      exact Subtype.ext <| by simp [CQState.qSet_val, hz]
  | qAssign U =>
      intro q hq
      rw [costInterp, Q.toStateFun_bind, Q.toStateFun_qAssign, toStateFun_charge]
      have hz := map_eq_zero_of_lt (fun p ↦ (p.1, p.2 + model.unitaryCost U))
        (fun p ↦ Nat.le_add_right p.2 _) hΔ q hq
      exact Subtype.ext <| by simp [CQState.qAssign_val, hz]
  | qSeq c₁ c₂ ih₁ ih₂ => exact ih₂ (ih₁ hΔ)
  | qIf b c₁ c₂ ih₁ ih₂ =>
      intro q hq
      simp only [costInterp, Q.toStateFun_bind, Q.toStateFun_cqIf, toStateFun_charge]
      have hch := map_eq_zero_of_lt (fun p ↦ (p.1, p.2 + model.branchCost))
        (fun p ↦ Nat.le_add_right p.2 _) hΔ
      have hr : ∀ cond [DecidablePred cond], ∀ p, p.2 < k₀ →
          ((Δ.map fun p ↦ (p.1, p.2 + model.branchCost)).restrict cond) p = 0 :=
        fun cond _ p hp ↦ by simp [CQState.restrict, hch p hp]
      have h1 := ih₁ (hr (fun p ↦ b p.1)) q hq
      have h2 := ih₂ (hr (fun p ↦ ¬ b p.1)) q hq
      exact Subtype.ext <| by simp [CQState.add, h1, h2]
  | qWhile b body ih =>
      let loopStep : Q (Store Var × ℕ) d Unit :=
        do charge model.loopGuardCost; costInterp model body
      let g : Store Var × ℕ → Prop := fun p ↦ b p.1
      have hrec : ∀ (n : ℕ) (s : CostState Var d), (∀ p, p.2 < k₀ → s p = 0) →
          ∀ p, p.2 < k₀ → ((whileRec loopStep g n).toStateFun s) p = 0 := by
        intro n
        induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ihn =>
            intro s hs q hq
            simp only [whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure]
            have h1 : ((whileRec loopStep g n).toStateFun (loopStep.toStateFun (s.restrict g))) q =
                0 := ihn _ (ih (map_eq_zero_of_lt (fun p ↦ (p.1, p.2 + model.loopGuardCost))
                  (fun p ↦ Nat.le_add_right p.2 _)
                  (fun p hp ↦ by simp [CQState.restrict, hs p hp]))) q hq
            exact Subtype.ext <| by by_cases hg : g q <;> simp [CQState.add, h1, hg, hs q hq]
      intro q hq
      simp only [costInterp, Q.toStateFun_ωSup]
      let cp : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
        (((OmegaCompletePartialOrder.Chain.map
          ⟨whileRec loopStep g, whileRec_monotone loopStep g⟩ Q.toStateFunEmb.toOrderHom).map
          (Pi.evalOrderHom Δ)).map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom q)
      change OmegaCompletePartialOrder.ωSup cp = 0
      exact le_antisymm (OmegaCompletePartialOrder.ωSup_le cp 0 fun n ↦ (hrec n Δ hΔ q hq).le)
        zero_le

omit [DecidableEq Var] [NeZero d] in
private lemma cqState_eq_restrict_add_not (cond : Store Var × ℕ → Prop) [DecidablePred cond]
    (Δ : CostState Var d) :
    Δ = (Δ.restrict cond).add (Δ.restrict (¬ cond ·))
      ((Δ.trace_restrict_add_trace_restrict_not cond).le.trans Δ.trace_le_one) :=
  Subtype.ext <| funext fun p ↦ Subtype.ext <| by by_cases h : cond p <;> simp [h]

omit [DecidableEq Var] [NeZero d] in
private lemma stateExpectedCost_slice_le (P : Q (Store Var × ℕ) d Unit)
    (hPadd : ∀ Δ₁ Δ₂ h, P.toStateFun (Δ₁.add Δ₂ h) =
      (P.toStateFun Δ₁).add (P.toStateFun Δ₂)
        ((add_le_add (P.trace_toStateFun_le Δ₁) (P.trace_toStateFun_le Δ₂)).trans h))
    (hPmono : ∀ {k₀ : ℕ} {s : CostState Var d},
      (∀ p, p.2 < k₀ → s p = 0) → ∀ p, p.2 < k₀ → (P.toStateFun s) p = 0)
    (Δ : CostState Var d) (hPtr : (P.toStateFun Δ).trace = Δ.trace) (k₀ : ℕ) :
    stateExpectedCost (Δ.restrict fun p ↦ p.2 = k₀) ≤
      stateExpectedCost (P.toStateFun (Δ.restrict fun p ↦ p.2 = k₀)) := by
  let S := Δ.restrict fun p ↦ p.2 = k₀
  let R := Δ.restrict fun p ↦ ¬ p.2 = k₀
  have hle : S.trace + R.trace ≤ 1 :=
    (Δ.trace_restrict_add_trace_restrict_not _).le.trans Δ.trace_le_one
  have hΔeq : Δ = S.add R hle := cqState_eq_restrict_add_not (fun p ↦ p.2 = k₀) Δ
  have hadd : (P.toStateFun S).trace + (P.toStateFun R).trace = S.trace + R.trace := by
    have h1 := congrArg CQState.trace (hPadd S R hle)
    rw [← hΔeq, hPtr, CQState.trace_add] at h1
    have h2 := congrArg CQState.trace hΔeq
    rw [CQState.trace_add] at h2
    exact h1.symm.trans h2
  have hStr : (P.toStateFun S).trace = S.trace :=
    (nnreal_eq_of_add_eq (P.trace_toStateFun_le S) (P.trace_toStateFun_le R) hadd).1
  have hzero : ∀ p, p.2 < k₀ → (P.toStateFun S) p = 0 :=
    hPmono fun p hp ↦ by simp [S, Nat.ne_of_lt hp]
  calc stateExpectedCost S
      = ∑' p : Store Var × ℕ, (k₀ : ℝ≥0∞) * ↑(S p).trace :=
        tsum_congr fun p ↦ by by_cases hp : p.2 = k₀ <;> simp [S, hp]
    _ = (k₀ : ℝ≥0∞) * ↑(P.toStateFun S).trace := by
        rw [ENNReal.tsum_mul_left, hStr, CQState.trace_eq_tsum, ENNReal.coe_tsum S.summable_trace]
    _ = ∑' p : Store Var × ℕ, (k₀ : ℝ≥0∞) * ↑((P.toStateFun S) p).trace := by
        rw [CQState.trace_eq_tsum, ENNReal.coe_tsum (P.toStateFun S).summable_trace,
          ENNReal.tsum_mul_left]
    _ ≤ stateExpectedCost (P.toStateFun S) := ENNReal.tsum_le_tsum fun p ↦ by
        by_cases hp : p.2 < k₀
        · simp [hzero p hp]
        · gcongr; exact Nat.le_of_not_lt hp

omit [DecidableEq Var] [NeZero d] in
private lemma cqState_restrict_or_eq_add {State : Type*}
    (p q r : State → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hdisj : ∀ σ, ¬ (p σ ∧ q σ)) (hiff : ∀ σ, r σ ↔ p σ ∨ q σ) (Δ : CQState State d) :
    ∃ h : (Δ.restrict p).trace + (Δ.restrict q).trace ≤ 1,
      Δ.restrict r = (Δ.restrict p).add (Δ.restrict q) h := by
  have hval : ∀ σ, ((Δ.restrict r) σ).1 = ((Δ.restrict p) σ).1 + ((Δ.restrict q) σ).1 := by
    intro σ
    by_cases hp : p σ
    · have hq : ¬ q σ := fun hq ↦ hdisj σ ⟨hp, hq⟩
      have hr : r σ := (hiff σ).mpr (Or.inl hp)
      simp [hp, hq, hr]
    · by_cases hq : q σ
      · have hr : r σ := (hiff σ).mpr (Or.inr hq)
        simp [hp, hq, hr]
      · have hr : ¬ r σ := fun hr ↦ ((hiff σ).mp hr).elim hp hq
        simp [hp, hq, hr]
  have hle : (Δ.restrict p).trace + (Δ.restrict q).trace ≤ 1 := by
    have hsum : (Δ.restrict p).trace + (Δ.restrict q).trace = (Δ.restrict r).trace := by
      rw [CQState.trace_eq_tsum, CQState.trace_eq_tsum, CQState.trace_eq_tsum,
        ← (Δ.restrict p).summable_trace.tsum_add (Δ.restrict q).summable_trace]
      exact tsum_congr fun σ ↦ NNReal.coe_injective (by
        have := congrArg HermitianMat.trace (hval σ)
        simpa [PartialDensityOperator.coe_trace] using this.symm)
    exact hsum.le.trans (CQState.trace_le_one _)
  exact ⟨hle, Subtype.ext <| funext fun σ ↦ Subtype.ext (hval σ)⟩

omit [DecidableEq Var] [NeZero d] in
private lemma stateExpectedCost_le_of_add_of_mono_of_trace_eq
    (P : Q (Store Var × ℕ) d Unit)
    (hPadd : ∀ Δ₁ Δ₂ h, P.toStateFun (Δ₁.add Δ₂ h) =
      (P.toStateFun Δ₁).add (P.toStateFun Δ₂)
        ((add_le_add (P.trace_toStateFun_le Δ₁) (P.trace_toStateFun_le Δ₂)).trans h))
    (hPmono : ∀ {k₀ : ℕ} {s : CostState Var d},
      (∀ p, p.2 < k₀ → s p = 0) → ∀ p, p.2 < k₀ → (P.toStateFun s) p = 0)
    (Δ : CostState Var d) (hPtr : (P.toStateFun Δ).trace = Δ.trace) :
    stateExpectedCost Δ ≤ stateExpectedCost (P.toStateFun Δ) := by
  have hfin : ∀ F : Finset ℕ,
      stateExpectedCost (Δ.restrict fun p ↦ p.2 ∈ F) ≤
        stateExpectedCost (P.toStateFun (Δ.restrict fun p ↦ p.2 ∈ F)) := by
    intro F
    induction F using Finset.induction with
    | empty =>
        have h0 : (Δ.restrict fun p ↦ p.2 ∈ (∅ : Finset ℕ)) = 0 :=
          Subtype.ext <| funext fun _ ↦ by simp
        rw [h0, stateExpectedCost_zero]
        exact zero_le
    | insert a F ha ihF =>
        obtain ⟨hle1, hins⟩ := cqState_restrict_or_eq_add
          (fun p : Store Var × ℕ ↦ p.2 = a) (fun p ↦ p.2 ∈ F) (fun p ↦ p.2 ∈ insert a F)
          (fun p ⟨h1, h2⟩ ↦ ha (h1 ▸ h2)) (fun _ ↦ Finset.mem_insert) Δ
        have hP := hPadd _ _ hle1
        rw [← hins] at hP
        calc stateExpectedCost (Δ.restrict fun p ↦ p.2 ∈ insert a F)
            = stateExpectedCost (Δ.restrict fun p ↦ p.2 = a) +
                stateExpectedCost (Δ.restrict fun p ↦ p.2 ∈ F) := by
              rw [hins, stateExpectedCost_add]
          _ ≤ stateExpectedCost (P.toStateFun (Δ.restrict fun p ↦ p.2 = a)) +
                stateExpectedCost (P.toStateFun (Δ.restrict fun p ↦ p.2 ∈ F)) :=
              add_le_add (stateExpectedCost_slice_le P hPadd hPmono Δ hPtr a) ihF
          _ = stateExpectedCost (P.toStateFun (Δ.restrict fun p ↦ p.2 ∈ insert a F)) := by
              rw [hP, stateExpectedCost_add]
  rw [stateExpectedCost, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let F : Finset ℕ := s.image Prod.snd
  have hΔF := cqState_eq_restrict_add_not (fun p ↦ p.2 ∈ F) Δ
  have hPF := hPadd _ _ ((Δ.trace_restrict_add_trace_restrict_not (fun p ↦ p.2 ∈ F)).le.trans
    Δ.trace_le_one)
  calc ∑ p ∈ s, (p.2 : ℝ≥0∞) * ↑(Δ p).trace
      = ∑ p ∈ s, (p.2 : ℝ≥0∞) * ↑((Δ.restrict fun p ↦ p.2 ∈ F) p).trace :=
        Finset.sum_congr rfl fun p hp ↦ by simp [F, Finset.mem_image_of_mem Prod.snd hp]
    _ ≤ stateExpectedCost (Δ.restrict fun p ↦ p.2 ∈ F) := ENNReal.sum_le_tsum s
    _ ≤ stateExpectedCost (P.toStateFun (Δ.restrict fun p ↦ p.2 ∈ F)) := hfin F
    _ ≤ stateExpectedCost (P.toStateFun Δ) := by
        rw [← hΔF] at hPF
        rw [hPF, stateExpectedCost_add]
        exact le_self_add

private lemma stateExpectedCost_le_costInterp_of_trace_eq (model : ControlCostModel d)
    (prog : QProg Var d) (Δ : CostState Var d)
    (htr : ((interp prog).toStateFun (eraseCost Δ)).trace = Δ.trace) :
    stateExpectedCost Δ ≤ stateExpectedCost ((costInterp model prog).toStateFun Δ) :=
  stateExpectedCost_le_of_add_of_mono_of_trace_eq (costInterp model prog)
    (costInterp_add model prog) (costInterp_eq_zero_of_lt model prog) Δ
    (by rw [← trace_eraseCost, eraseCost_costInterp, htr])

omit [NeZero d] in
private lemma stateExpectedCost_costMeasure_of_trace_eq {i : ℕ} (x : Var)
    (ℳ : Measurement d i) (Δ : CostState Var d)
    (htr : ((costMeasure x ℳ).toStateFun Δ).trace = Δ.trace) :
    stateExpectedCost ((costMeasure x ℳ).toStateFun Δ) = stateExpectedCost Δ := by
  have hhs := hasSum_sum (s := (Finset.univ : Finset (Fin i)))
    fun o _ ↦ (Δ.conj (ℳ.1 o) (ℳ.le_one o)).hasSum_trace
  have hsum_tr : (∑' p : Store Var × ℕ, ∑ o : Fin i, ((Δ.conj (ℳ.1 o) (ℳ.le_one o)) p).trace) =
      ∑' p : Store Var × ℕ, (Δ p).trace := by
    rw [hhs.tsum_eq, ← CQState.trace_eq_tsum]
    simpa [toStateFun_costMeasure, cqCostMeasure, CQState.trace_sum, CQState.trace_map] using htr
  have hpt : ∀ p : Store Var × ℕ,
      ∑ o : Fin i, ((Δ.conj (ℳ.1 o) (ℳ.le_one o)) p).trace = (Δ p).trace :=
    nnreal_eq_of_tsum_eq hhs.summable Δ.summable_trace
      (fun p ↦ by
        rw [← NNReal.coe_le_coe, NNReal.coe_sum]
        simpa [PartialDensityOperator.coe_trace] using ℳ.sum_trace_conj_le (Δ p).2.1)
      hsum_tr
  rw [toStateFun_costMeasure, cqCostMeasure, stateExpectedCost_sum]
  have hmap : ∀ o : Fin i,
      stateExpectedCost ((Δ.conj (ℳ.1 o) (ℳ.le_one o)).map (fun p ↦ (p.1.subst x ↑o.1, p.2))) =
        stateExpectedCost (Δ.conj (ℳ.1 o) (ℳ.le_one o)) :=
    fun o ↦ stateExpectedCost_map_cost_preserved _ _ (fun _ ↦ rfl)
  simp_rw [hmap, stateExpectedCost]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun _ _ ↦ ENNReal.summable]
  refine tsum_congr fun p ↦ ?_
  rw [← Finset.mul_sum, ← ENNReal.ofNNReal_finsetSum, hpt p]

private noncomputable def stepLoss (body : QProg Var d) (s : CQState (Store Var) d) : ℝ≥0 :=
  s.trace - ((interp body).toStateFun s).trace

/-- Exact trace balance across `n + 1` loop unrollings without assuming `Lossless body`. -/
private lemma trace_unroll_balance (b : Store Var → Prop) [DecidablePred b]
    (body : QProg Var d) (n : ℕ) (s : CQState (Store Var) d) :
    s.trace =
      ((whileRec (interp body) b (n + 1)).toStateFun s).trace +
        (activeIter b body n s).trace +
        ∑ k ∈ Finset.range n, stepLoss body (activeIter b body k s) := by
  induction n generalizing s with
  | zero =>
      rw [trace_whileRec_succ, whileRec_zero, Q.toStateFun_abort, Pi.zero_apply,
        CQState.trace_zero, zero_add, activeIter_zero, Finset.range_zero, Finset.sum_empty,
        add_zero, add_comm, s.trace_restrict_add_trace_restrict_not b]
  | succ n ih =>
      set s₁ := (interp body).toStateFun (s.restrict b)
      have hbal := ih s₁
      have hloss : s₁.trace + stepLoss body (s.restrict b) = (s.restrict b).trace :=
        add_tsub_cancel_of_le ((interp body).trace_toStateFun_le (s.restrict b))
      calc s.trace
          = (s.restrict b).trace + (s.restrict (¬ b ·)).trace :=
            (s.trace_restrict_add_trace_restrict_not b).symm
        _ = (s₁.trace + stepLoss body (s.restrict b)) + (s.restrict (¬ b ·)).trace := by
            rw [hloss]
        _ = (((whileRec (interp body) b (n + 1)).toStateFun s₁).trace +
              (activeIter b body n s₁).trace +
              ∑ k ∈ Finset.range n, stepLoss body (activeIter b body k s₁)) +
              stepLoss body (s.restrict b) + (s.restrict (¬ b ·)).trace := by
            rw [hbal]
        _ = (((whileRec (interp body) b (n + 1)).toStateFun s₁).trace +
              (s.restrict (¬ b ·)).trace) +
            (activeIter b body (n + 1) s).trace +
            (stepLoss body (activeIter b body 0 s) +
              ∑ k ∈ Finset.range n, stepLoss body (activeIter b body (k + 1) s)) := by
            simp only [activeIter_zero, activeIter_succ]
            ac_rfl
        _ = ((whileRec (interp body) b (n + 1 + 1)).toStateFun s).trace +
            (activeIter b body (n + 1) s).trace +
            ∑ k ∈ Finset.range (n + 1), stepLoss body (activeIter b body k s) := by
            conv_rhs => rw [trace_whileRec_succ, Finset.sum_range_succ']
            rw [add_comm (∑ k ∈ Finset.range n, _)]

private lemma trace_body_activeIter_eq_of_qWhile {b : Store Var → Prop} [DecidablePred b]
    {body : QProg Var d} {s : CQState (Store Var) d}
    (htr : ((interp (.qWhile b body)).toStateFun s).trace = s.trace) (k : ℕ) :
    ((interp body).toStateFun (activeIter b body k s)).trace =
      (activeIter b body k s).trace := by
  have hloss_le : stepLoss body (activeIter b body k s) ≤ s.trace := by
    have hbal := trace_unroll_balance b body (k + 1) s
    have hmem : stepLoss body (activeIter b body k s) ≤
        ∑ j ∈ Finset.range (k + 1), stepLoss body (activeIter b body j s) :=
      Finset.single_le_sum (f := fun j ↦ stepLoss body (activeIter b body j s))
        (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact (hmem.trans le_add_self).trans_eq hbal.symm
  let ch : OmegaCompletePartialOrder.Chain (CQState (Store Var) d) :=
    (OmegaCompletePartialOrder.Chain.map
      ⟨whileRec (interp body) b, whileRec_monotone _ _⟩ Q.toStateFunEmb.toOrderHom).map
      (Pi.evalOrderHom s)
  have hbound : ∀ m : ℕ, (ch m).trace ≤ s.trace - stepLoss body (activeIter b body k s) := by
    intro m
    let n := max m (k + 1)
    have hm : m ≤ n + 1 := (le_max_left m (k + 1)).trans (Nat.le_succ _)
    have hk : k ∈ Finset.range n := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_max_right m (k + 1)))
    have hbal := trace_unroll_balance b body n s
    have hstep_le : ((whileRec (interp body) b (n + 1)).toStateFun s).trace +
        stepLoss body (activeIter b body k s) ≤ s.trace := by
      have hmem : stepLoss body (activeIter b body k s) ≤
          ∑ j ∈ Finset.range n, stepLoss body (activeIter b body j s) :=
        Finset.single_le_sum (f := fun j ↦ stepLoss body (activeIter b body j s))
          (fun _ _ ↦ zero_le) hk
      calc ((whileRec (interp body) b (n + 1)).toStateFun s).trace +
            stepLoss body (activeIter b body k s)
          ≤ ((whileRec (interp body) b (n + 1)).toStateFun s).trace +
              ((activeIter b body n s).trace +
                ∑ j ∈ Finset.range n, stepLoss body (activeIter b body j s)) :=
            add_le_add le_rfl (hmem.trans le_add_self)
        _ = s.trace := by rw [← add_assoc, ← hbal]
    have hmono : (ch m).trace ≤ ((whileRec (interp body) b (n + 1)).toStateFun s).trace :=
      CQState.trace_mono (whileRec_monotone (interp body) b hm s)
    exact le_tsub_of_add_le_right ((add_le_add hmono le_rfl).trans hstep_le)
  have hsup : s.trace ≤ s.trace - stepLoss body (activeIter b body k s) :=
    htr.symm.le.trans (CQState.trace_ωSup_le ch _ hbound)
  have hloss0 : stepLoss body (activeIter b body k s) = 0 := by
    have hle : s.trace + stepLoss body (activeIter b body k s) ≤ s.trace + 0 := by
      simpa [tsub_add_cancel_of_le hloss_le] using
        add_le_add hsup (le_rfl : stepLoss body (activeIter b body k s) ≤ _)
    exact nonpos_iff_eq_zero.mp (le_of_add_le_add_left hle)
  exact le_antisymm ((interp body).trace_toStateFun_le _) (tsub_eq_zero_iff_le.mp hloss0)

private lemma trace_qWhile_loopState_eq_of_qWhile {b : Store Var → Prop} [DecidablePred b]
    {body : QProg Var d} {s : CQState (Store Var) d}
    (htr : ((interp (.qWhile b body)).toStateFun s).trace = s.trace) (N : ℕ) :
    ((interp (.qWhile b body)).toStateFun (loopState (interp body) b N s)).trace =
      (loopState (interp body) b N s).trace := by
  have hbody := trace_body_activeIter_eq_of_qWhile htr
  have hsum_eq : ∀ (n : ℕ) (t : CQState (Store Var) d),
      (∀ k < n, ((interp body).toStateFun (activeIter b body k t)).trace =
        (activeIter b body k t).trace) →
      ((whileRec (interp body) b n).toStateFun t).trace +
        (loopState (interp body) b n t).trace = t.trace := by
    intro n
    induction n with
    | zero => intro t _; simp [loopState]
    | succ n ihn =>
        intro t ht
        simp only [whileRec_succ, loopState, Q.toStateFun_cqIf, Q.toStateFun_bind,
          Q.toStateFun_pure, CQState.trace_add]
        have ht0 : ((interp body).toStateFun (t.restrict b)).trace = (t.restrict b).trace :=
          ht 0 (Nat.zero_lt_succ n)
        rw [add_right_comm, ihn _ (fun k hk ↦ ht (k + 1) (Nat.succ_lt_succ hk)),
          ht0, t.trace_restrict_add_trace_restrict_not b]
  have hN := hsum_eq N s fun k _ ↦ hbody k
  let sN := loopState (interp body) b N s
  let ch : OmegaCompletePartialOrder.Chain (CQState (Store Var) d) :=
    (OmegaCompletePartialOrder.Chain.map
      ⟨whileRec (interp body) b, whileRec_monotone _ _⟩ Q.toStateFunEmb.toOrderHom).map
      (Pi.evalOrderHom s)
  let chN : OmegaCompletePartialOrder.Chain (CQState (Store Var) d) :=
    (OmegaCompletePartialOrder.Chain.map
      ⟨whileRec (interp body) b, whileRec_monotone _ _⟩ Q.toStateFunEmb.toOrderHom).map
      (Pi.evalOrderHom sN)
  have hle : s.trace ≤ ((interp (.qWhile b body)).toStateFun sN).trace +
      ((whileRec (interp body) b N).toStateFun s).trace := by
    refine htr.symm.le.trans (CQState.trace_ωSup_le ch _ fun m ↦ ?_)
    have hm : (ch m).trace ≤ ((whileRec (interp body) b (N + m)).toStateFun s).trace :=
      CQState.trace_mono (whileRec_monotone (interp body) b (Nat.le_add_left m N) s)
    rw [whileRec_add_eq, CQState.trace_add] at hm
    exact hm.trans (add_le_add
      (CQState.trace_mono (OmegaCompletePartialOrder.le_ωSup chN m)) le_rfl)
  refine le_antisymm ((interp (.qWhile b body)).trace_toStateFun_le sN) ?_
  rw [← hN, add_comm] at hle
  exact le_of_add_le_add_right hle

/-- **Exact Single-State Trace-Preserving First-Moment Equality:** Whenever a program preserves
trace on `eraseCost Δ` (even without global `Lossless`, e.g. an unreachable `abort` branch or a
single-state terminating loop), the expected accumulated cost of the output state equals
`stateExpectedCost Δ + expectedControlCost model prog (eraseCost Δ)` identically in `ℝ≥0∞`
(including infinite-moment `⊤` cases). -/
theorem stateExpectedCost_costInterp_of_trace_eq (model : ControlCostModel d)
    (prog : QProg Var d) (Δ : CostState Var d)
    (htr : ((interp prog).toStateFun (eraseCost Δ)).trace = Δ.trace) :
    stateExpectedCost ((costInterp model prog).toStateFun Δ) =
      stateExpectedCost Δ + expectedControlCost model prog (eraseCost Δ) := by
  induction prog generalizing Δ with
  | skip => simp [costInterp, expectedControlCost]
  | abort =>
      have h0 : Δ.trace = 0 := by simpa [interp] using htr.symm
      simp [costInterp, expectedControlCost, stateExpectedCost_eq_zero_of_trace_eq_zero h0]
  | assign x e =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, stateExpectedCost_costAssign,
        stateExpectedCost_charge, trace_eraseCost]
  | qMeasure x ℳ =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind]
      set Δ' := (charge (model.measurementCost ℳ)).toStateFun Δ
      have htr' : ((costMeasure x ℳ).toStateFun Δ').trace = Δ'.trace := by
        rw [← trace_eraseCost, eraseCost_costMeasure, eraseCost_charge]
        simpa [Δ', toStateFun_charge, interp] using htr
      rw [stateExpectedCost_costMeasure_of_trace_eq x ℳ Δ' htr', stateExpectedCost_charge,
        trace_eraseCost]
  | qSet =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, Q.toStateFun_qSet,
        stateExpectedCost_qSet, stateExpectedCost_charge, trace_eraseCost]
  | qAssign U =>
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, Q.toStateFun_qAssign,
        stateExpectedCost_qAssign, stateExpectedCost_charge, trace_eraseCost]
  | qSeq c₁ c₂ ih₁ ih₂ =>
      simp only [interp, Q.toStateFun_bind] at htr
      have h₁ : ((interp c₁).toStateFun (eraseCost Δ)).trace = Δ.trace :=
        le_antisymm (((interp c₁).trace_toStateFun_le _).trans_eq (trace_eraseCost Δ))
          (htr.ge.trans ((interp c₂).trace_toStateFun_le _))
      set Δ₁ := (costInterp model c₁).toStateFun Δ
      have h₂ : ((interp c₂).toStateFun (eraseCost Δ₁)).trace = Δ₁.trace := by
        rw [eraseCost_costInterp, htr, ← trace_eraseCost Δ₁, eraseCost_costInterp, h₁]
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind]
      rw [ih₂ Δ₁ h₂, ih₁ Δ h₁, eraseCost_costInterp, add_assoc]
  | qIf b c₁ c₂ ih₁ ih₂ =>
      simp only [interp, Q.toStateFun_cqIf, CQState.trace_add] at htr
      rw [← trace_eraseCost Δ, ← (eraseCost Δ).trace_restrict_add_trace_restrict_not b] at htr
      obtain ⟨h₁, h₂⟩ := nnreal_eq_of_add_eq
        ((interp c₁).trace_toStateFun_le _) ((interp c₂).trace_toStateFun_le _) htr
      simp only [costInterp, expectedControlCost, Q.toStateFun_bind, Q.toStateFun_cqIf]
      rw [stateExpectedCost_add]
      set Δ' := (charge model.branchCost).toStateFun Δ
      have her₁ : eraseCost (Δ'.restrict fun p ↦ b p.1) = (eraseCost Δ).restrict b := by
        rw [eraseCost_restrict, eraseCost_charge]
      have her₂ : eraseCost (Δ'.restrict fun p ↦ ¬ b p.1) = (eraseCost Δ).restrict (¬ b ·) := by
        rw [eraseCost_restrict (fun s ↦ ¬ b s), eraseCost_charge]
      rw [ih₁ _ (by rw [← trace_eraseCost, her₁, h₁]),
        ih₂ _ (by rw [← trace_eraseCost, her₂, h₂]), her₁, her₂,
        add_add_add_comm, stateExpectedCost_restrict_add_not, stateExpectedCost_charge,
        trace_eraseCost]
      ac_rfl
  | qWhile b body ih =>
      refine le_antisymm (stateExpectedCost_costInterp_le model (.qWhile b body) Δ) ?_
      let loopStep : Q (Store Var × ℕ) d Unit :=
        do charge model.loopGuardCost; costInterp model body
      let g : Store Var × ℕ → Prop := fun p ↦ b p.1
      let stepCost : CQState (Store Var) d → ℝ≥0∞ :=
        fun s ↦ ↑s.trace * ↑model.loopGuardCost + expectedControlCost model body s
      have htrS : ((interp (.qWhile b body)).toStateFun (eraseCost Δ)).trace =
          (eraseCost Δ).trace := htr.trans (trace_eraseCost Δ).symm
      have hbody := trace_body_activeIter_eq_of_qWhile htrS
      have hres := trace_qWhile_loopState_eq_of_qWhile htrS
      have hstepErase : ∀ s : CostState Var d,
          eraseCost (loopStep.toStateFun s) = (interp body).toStateFun (eraseCost s) := fun s ↦ by
        rw [Q.toStateFun_bind, eraseCost_costInterp, eraseCost_charge]
      have htele : ∀ (N : ℕ) (s : CostState Var d),
          (∀ k < N, ((interp body).toStateFun (activeIter b body k (eraseCost s))).trace =
            (activeIter b body k (eraseCost s)).trace) →
          stateExpectedCost (loopState loopStep g N s) +
            stateExpectedCost ((whileRec loopStep g N).toStateFun s) =
          stateExpectedCost s +
            whileRecCost stepCost (interp body).toStateFun b N (eraseCost s) := by
        intro N
        induction N with
        | zero => intro s _; simp [loopState]
        | succ N ihN =>
            intro s hs
            set s₁ := (charge model.loopGuardCost).toStateFun (s.restrict g)
            set s' := (costInterp model body).toStateFun s₁
            have her₁ : eraseCost s₁ = (eraseCost s).restrict b := by
              rw [eraseCost_charge, eraseCost_restrict]
            have her' : eraseCost s' = (interp body).toStateFun ((eraseCost s).restrict b) := by
              rw [eraseCost_costInterp, her₁]
            have hs' : ∀ k < N,
                ((interp body).toStateFun (activeIter b body k (eraseCost s'))).trace =
                  (activeIter b body k (eraseCost s')).trace := fun k hk ↦ by
              rw [her']
              exact hs (k + 1) (Nat.succ_lt_succ hk)
            have hb0 : ((interp body).toStateFun (eraseCost s₁)).trace = s₁.trace := by
              rw [← trace_eraseCost s₁, her₁]
              exact hs 0 (Nat.zero_lt_succ N)
            simp only [loopState, whileRec_succ, whileRecCost_succ, Q.toStateFun_cqIf,
              Q.toStateFun_bind, Q.toStateFun_pure]
            rw [stateExpectedCost_add, ← add_assoc]
            change (stateExpectedCost (loopState loopStep g N s') +
                stateExpectedCost ((whileRec loopStep g N).toStateFun s')) +
                stateExpectedCost (s.restrict (¬ g ·)) = _
            rw [ihN s' hs', ih s₁ hb0, her', her₁, stateExpectedCost_charge]
            have htrG : (s.restrict g).trace = ((eraseCost s).restrict b).trace := by
              rw [← trace_eraseCost, eraseCost_restrict]
            rw [htrG]
            calc ((stateExpectedCost (s.restrict g) +
                    ↑((eraseCost s).restrict b).trace * ↑model.loopGuardCost) +
                    expectedControlCost model body ((eraseCost s).restrict b) +
                    whileRecCost stepCost (interp body).toStateFun b N
                      ((interp body).toStateFun ((eraseCost s).restrict b))) +
                  stateExpectedCost (s.restrict (¬ g ·))
                = (stateExpectedCost (s.restrict g) + stateExpectedCost (s.restrict (¬ g ·))) +
                    (stepCost ((eraseCost s).restrict b) +
                      whileRecCost stepCost (interp body).toStateFun b N
                        ((interp body).toStateFun ((eraseCost s).restrict b))) := by
                  dsimp only [stepCost]
                  ac_rfl
              _ = stateExpectedCost s +
                    (stepCost ((eraseCost s).restrict b) +
                      whileRecCost stepCost (interp body).toStateFun b N
                        ((interp body).toStateFun ((eraseCost s).restrict b))) := by
                  rw [stateExpectedCost_restrict_add_not]
      have hsup_eq : ∀ s : CostState Var d,
          stateExpectedCost ((costInterp model (.qWhile b body)).toStateFun s) =
            ⨆ m, stateExpectedCost ((whileRec loopStep g m).toStateFun s) := fun s ↦ by
        simp only [costInterp, Q.toStateFun_ωSup]
        let ch : OmegaCompletePartialOrder.Chain (CostState Var d) :=
          (OmegaCompletePartialOrder.Chain.map
            ⟨whileRec loopStep g, whileRec_monotone loopStep g⟩ Q.toStateFunEmb.toOrderHom).map
            (Pi.evalOrderHom s)
        exact stateExpectedCost_ωSup ch
      have hN : ∀ N : ℕ,
          stateExpectedCost Δ +
            whileRecCost stepCost (interp body).toStateFun b N (eraseCost Δ) ≤
          stateExpectedCost ((costInterp model (.qWhile b body)).toStateFun Δ) := by
        intro N
        set ΔN := loopState loopStep g N Δ
        have herN : eraseCost ΔN = loopState (interp body) b N (eraseCost Δ) :=
          eraseCost_loopState loopStep (interp body) hstepErase b N Δ
        have htrN : ((interp (.qWhile b body)).toStateFun (eraseCost ΔN)).trace = ΔN.trace := by
          rw [← trace_eraseCost ΔN, herN]
          exact hres N
        have hlow : stateExpectedCost ΔN ≤
            ⨆ M, stateExpectedCost ((whileRec loopStep g M).toStateFun ΔN) := by
          rw [← hsup_eq ΔN]
          exact stateExpectedCost_le_costInterp_of_trace_eq model (.qWhile b body) ΔN htrN
        rw [← htele N Δ fun k _ ↦ hbody k, hsup_eq Δ]
        calc stateExpectedCost ΔN + stateExpectedCost ((whileRec loopStep g N).toStateFun Δ)
            ≤ (⨆ M, stateExpectedCost ((whileRec loopStep g M).toStateFun ΔN)) +
                stateExpectedCost ((whileRec loopStep g N).toStateFun Δ) :=
              add_le_add hlow le_rfl
          _ = ⨆ M, (stateExpectedCost ((whileRec loopStep g M).toStateFun ΔN) +
                stateExpectedCost ((whileRec loopStep g N).toStateFun Δ)) :=
              ENNReal.iSup_add _
          _ ≤ ⨆ n, stateExpectedCost ((whileRec loopStep g n).toStateFun Δ) := by
              refine iSup_le fun M ↦ ?_
              have heq := congrArg stateExpectedCost (whileRec_add_eq loopStep g N M Δ)
              rw [stateExpectedCost_add] at heq
              exact heq.symm.le.trans
                (le_iSup (fun n ↦ stateExpectedCost ((whileRec loopStep g n).toStateFun Δ)) (N + M))
      simp only [expectedControlCost]
      rw [ENNReal.add_iSup]
      exact iSup_le hN

/-- Starting at accumulated cost `0`, if `prog` preserves trace on `initial`, then the output
expected cost equals `expectedControlCost model prog initial` identically in `ℝ≥0∞`. -/
theorem stateExpectedCost_costInterp_liftCost_of_trace_eq (model : ControlCostModel d)
    (prog : QProg Var d) (initial : CQState (Store Var) d)
    (htr : ((interp prog).toStateFun initial).trace = initial.trace) :
    stateExpectedCost ((costInterp model prog).toStateFun (liftCost initial)) =
      expectedControlCost model prog initial := by
  have h := stateExpectedCost_costInterp_of_trace_eq model prog (liftCost initial)
    (by simpa [eraseCost_liftCost, trace_liftCost] using htr)
  simpa only [stateExpectedCost_liftCost, zero_add, eraseCost_liftCost] using h

/-- Corollary for globally `Lossless` programs: `stateExpectedCost` after `costInterp` equals
`stateExpectedCost Δ + expectedControlCost model prog (eraseCost Δ)` for every input `Δ`. -/
theorem stateExpectedCost_costInterp_of_lossless (model : ControlCostModel d)
    {prog : QProg Var d} (h : Lossless prog) (Δ : CostState Var d) :
    stateExpectedCost ((costInterp model prog).toStateFun Δ) =
      stateExpectedCost Δ + expectedControlCost model prog (eraseCost Δ) :=
  stateExpectedCost_costInterp_of_trace_eq model prog Δ
    ((h.trace_eq (eraseCost Δ)).trans (trace_eraseCost Δ))

end ExactFirstMoment

end ResourceCounting
