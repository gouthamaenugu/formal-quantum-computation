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

public import QuantumComputation.QuantumHoareLogic.ResourceCounting.TailBounds

/-!
# Independent Ghost-Variable Instrumentation Equivalence for `costInterp`

Validates the exact distributional cost semantics `costInterp` defined in `TailBounds.lean`
against an **independent, purely syntactic source-to-source ghost-variable instrumentation**
executed solely under upstream `QProg.interp`.

Specifically:
* User variables `v : Var` are embedded as `some v : Option Var`, while `none : Option Var`
  serves as an integer ghost cost counter.
* `embedStore : Store Var × ℕ → Store (Option Var)` embeds `(σ, k)` by mapping `none ↦ (k : ℤ)`
  and `some v ↦ σ v`, inducing the pushforward
  `embedCostState : CostState Var d → CQState (Store (Option Var)) d`.
* `ghostInstrument (model : ControlCostModel d) : QProg Var d → QProg (Option Var) d`
  inserts `.assign none (fun τ ↦ τ none + (w : ℤ))` at the exact same charge points as
  `costInterp` (primitive assignments, measurements, resets, unitaries, `qIf` branch evaluation,
  and entry to each `qWhile` loop iteration).

## Main Results

* `embedCostState_whileRec` — exact equivalence on every finite loop approximant `whileRec n`
  for arbitrary initial `CostState Var d`.
* `embedCostState_ωSup` — `embedCostState` commutes with `OmegaCompletePartialOrder.ωSup`.
* `embedCostState_costInterp` — full pushed-forward `CQState` equality
  `embedCostState ((costInterp model prog).toStateFun Δ) =`
  `(interp (ghostInstrument model prog)).toStateFun (embedCostState Δ)`
  for **every** `prog : QProg Var d` (both loop-free and arbitrary `qWhile` programs),
  **every** `model : ControlCostModel d` (including nonzero `branchCost` and `loopGuardCost`),
  and **every** initial `Δ : CostState Var d` (including nonzero initial counter and arbitrary
  classical-quantum-cost correlations).
* `ghostCostProb_ghostInstrument`, `ghostExceedProb_ghostInstrument`,
  `ghostExpectedCost_ghostInstrument`, `ghostMGF_ghostInstrument` — all distributional cost
  statistics read off the ghost variable `none` agree identically with `TailBounds`.
-/

@[expose] public section

open Operator QProg QMonad QMonad.Q
open scoped NNReal ENNReal
open Store (Expr)

namespace ResourceCounting.GhostCounter

section StoreEmbedding

variable {Var : Type}

/-- Project a ghost-instrumented store `Store (Option Var)` back to the user store `Store Var`. -/
def projectStore (τ : Store (Option Var)) : Store Var :=
  fun v ↦ τ (some v)

/-- Embed a user store and natural-number cost counter `(σ, k)` into `Store (Option Var)`
by storing `(k : ℤ)` in the ghost variable `none` and `σ v` in `some v`. -/
def embedStore (p : Store Var × ℕ) : Store (Option Var)
  | none => (p.2 : ℤ)
  | some v => p.1 v

@[simp] theorem embedStore_none (p : Store Var × ℕ) :
    embedStore p none = (p.2 : ℤ) := rfl

@[simp] theorem embedStore_some (p : Store Var × ℕ) (v : Var) :
    embedStore p (some v) = p.1 v := rfl

@[simp] theorem projectStore_embedStore (p : Store Var × ℕ) :
    projectStore (embedStore p) = p.1 := rfl

/-- `embedStore` is injective: distinct `(store, cost)` pairs map to distinct ghost stores. -/
theorem embedStore_injective : Function.Injective (embedStore (Var := Var)) := by
  intro p₁ p₂ h
  apply Prod.ext
  · funext v
    exact congrFun h (some v)
  · exact Int.ofNat.inj (congrFun h none)

/-- A ghost store lies in the range of `embedStore` iff its ghost counter `none` is nonnegative. -/
theorem mem_range_embedStore_iff (τ : Store (Option Var)) :
    τ ∈ Set.range (embedStore (Var := Var)) ↔ 0 ≤ τ none := by
  constructor
  · rintro ⟨p, rfl⟩
    exact Int.natCast_nonneg p.2
  · intro hτ
    refine ⟨(projectStore τ, (τ none).toNat), ?_⟩
    funext v
    cases v with
    | none => exact Int.toNat_of_nonneg hτ
    | some x => rfl

/-- Lift a user classical expression `Expr Var` to `Expr (Option Var)` via `projectStore`. -/
def liftExpr (e : Expr Var) : Expr (Option Var) :=
  fun τ ↦ e (projectStore τ)

@[simp] theorem liftExpr_embedStore (e : Expr Var) (p : Store Var × ℕ) :
    liftExpr e (embedStore p) = e p.1 := rfl

/-- Lift a user store predicate `Store Var → Prop` to `Store (Option Var) → Prop`
via `projectStore`. -/
def liftPred (b : Store Var → Prop) : Store (Option Var) → Prop :=
  fun τ ↦ b (projectStore τ)

instance instDecidablePredLiftPred (b : Store Var → Prop) [DecidablePred b] :
    DecidablePred (liftPred b) :=
  fun τ ↦ inferInstanceAs (Decidable (b (projectStore τ)))

@[simp] theorem liftPred_embedStore (b : Store Var → Prop) (p : Store Var × ℕ) :
    liftPred b (embedStore p) ↔ b p.1 := Iff.rfl

/-- Incrementing the natural-number cost counter commutes with `embedStore` via ghost assignment
to `none`. -/
theorem embedStore_add_cost [DecidableEq Var] (p : Store Var × ℕ) (w : ℕ) :
    embedStore (p.1, p.2 + w) =
      (embedStore p).subst none (fun τ ↦ τ none + (w : ℤ)) := by
  funext v
  cases v with
  | none => simp [Store.subst]
  | some x => simp [Store.subst]

/-- Substituting a user variable `x` commutes with `embedStore` via substitution on `some x`. -/
theorem embedStore_subst [DecidableEq Var] (p : Store Var × ℕ) (x : Var) (e : Expr Var) :
    embedStore (p.1.subst x e, p.2) =
      (embedStore p).subst (some x) (liftExpr e) := by
  funext v
  cases v with
  | none => simp [Store.subst]
  | some y =>
      by_cases h : y = x
      · subst h; simp [Store.subst]
      · simp [Store.subst, h]

/-- Substituting a constant value into a user variable `x` commutes with `embedStore`. -/
theorem embedStore_subst_const [DecidableEq Var] (p : Store Var × ℕ) (x : Var) (c : ℤ) :
    embedStore (p.1.subst x (c : Expr Var), p.2) =
      (embedStore p).subst (some x) (c : Expr (Option Var)) :=
  embedStore_subst p x (c : Expr Var)

end StoreEmbedding

section GhostStatePushforward

variable {Var : Type} {d : ℕ}

/-- Pushforward of a `CostState Var d` along `embedStore` into `CQState (Store (Option Var)) d`. -/
noncomputable def embedCostState (Δ : CostState Var d) : CQState (Store (Option Var)) d :=
  Δ.map embedStore

@[simp] theorem embedCostState_zero :
    embedCostState (0 : CostState Var d) = 0 :=
  CQState.map_zero embedStore

@[simp] theorem trace_embedCostState (Δ : CostState Var d) :
    (embedCostState Δ).trace = Δ.trace :=
  CQState.trace_map embedStore Δ

/-- On every store in the image of `embedStore`, `embedCostState Δ` equals `Δ` pointwise. -/
@[simp] theorem embedCostState_apply_embedStore (Δ : CostState Var d) (p : Store Var × ℕ) :
    (embedCostState Δ) (embedStore p) = Δ p := by
  apply Subtype.ext
  change (∑' q : {q : Store Var × ℕ // embedStore q = embedStore p}, (Δ q.1).1) = (Δ p).1
  exact tsum_eq_single (⟨p, rfl⟩ : {q : Store Var × ℕ // embedStore q = embedStore p})
    fun q hq ↦ absurd (Subtype.ext (embedStore_injective q.2)) hq

/-- Outside the image of `embedStore` (e.g., negative ghost counter values), `embedCostState Δ`
vanishes identically. -/
theorem embedCostState_apply_not_mem_range (Δ : CostState Var d) {τ : Store (Option Var)}
    (hτ : τ ∉ Set.range (embedStore (Var := Var))) :
    (embedCostState Δ) τ = 0 := by
  apply Subtype.ext
  change (∑' q : {q : Store Var × ℕ // embedStore q = τ}, (Δ q.1).1) = 0
  have : IsEmpty {q : Store Var × ℕ // embedStore q = τ} :=
    ⟨fun q ↦ hτ ⟨q.1, q.2⟩⟩
  exact tsum_empty

/-- Every negative ghost-counter store carries zero mass in `embedCostState Δ`. -/
theorem embedCostState_apply_of_neg (Δ : CostState Var d) {τ : Store (Option Var)}
    (hτ : τ none < 0) :
    (embedCostState Δ) τ = 0 :=
  embedCostState_apply_not_mem_range Δ (by rw [mem_range_embedStore_iff]; exact not_le.mpr hτ)

theorem embedCostState_le_iff {Δ₁ Δ₂ : CostState Var d} :
    embedCostState Δ₁ ≤ embedCostState Δ₂ ↔ Δ₁ ≤ Δ₂ := by
  constructor
  · intro h p
    simpa only [embedCostState_apply_embedStore] using h (embedStore p)
  · intro h τ
    by_cases hτ : τ ∈ Set.range (embedStore (Var := Var))
    · rcases hτ with ⟨p, rfl⟩
      simpa only [embedCostState_apply_embedStore] using h p
    · rw [embedCostState_apply_not_mem_range Δ₁ hτ,
        embedCostState_apply_not_mem_range Δ₂ hτ]

@[gcongr] theorem embedCostState_mono {Δ₁ Δ₂ : CostState Var d} (h : Δ₁ ≤ Δ₂) :
    embedCostState Δ₁ ≤ embedCostState Δ₂ :=
  embedCostState_le_iff.mpr h

theorem embedCostState_injective : Function.Injective (embedCostState (Var := Var) (d := d)) := by
  intro Δ₁ Δ₂ h
  apply le_antisymm
  · exact embedCostState_le_iff.mp h.le
  · exact embedCostState_le_iff.mp h.symm.le

/-- `embedCostState` packaged as an `OrderHom` for lifting `ω`-chains. -/
noncomputable def embedCostStateOrderHom :
    CostState Var d →o CQState (Store (Option Var)) d where
  toFun := embedCostState
  monotone' _ _ h := embedCostState_mono h

@[simp] theorem embedCostStateOrderHom_apply (Δ : CostState Var d) :
    embedCostStateOrderHom Δ = embedCostState Δ := rfl

/-- Projecting the ghost-embedded state back onto user variables recovers `eraseCost`. -/
theorem map_projectStore_embedCostState (Δ : CostState Var d) :
    (embedCostState Δ).map projectStore = eraseCost Δ := by
  unfold embedCostState eraseCost
  rw [CQState.map_map]
  rfl

/-- Pushing forward `liftCost initial` embeds `initial` with ghost counter `none` set to `0`. -/
theorem embedCostState_liftCost (initial : CQState (Store Var) d) :
    embedCostState (liftCost initial) = initial.map (fun σ ↦ embedStore (σ, 0)) := by
  unfold embedCostState liftCost
  rw [CQState.map_map]
  rfl

/-- **`ωSup` Preservation Theorem:** `embedCostState` commutes with `OmegaCompletePartialOrder.ωSup`
for every monotone chain of `CostState Var d`. -/
theorem embedCostState_ωSup (ch : OmegaCompletePartialOrder.Chain (CostState Var d)) :
    embedCostState (OmegaCompletePartialOrder.ωSup ch) =
      OmegaCompletePartialOrder.ωSup (ch.map embedCostStateOrderHom) := by
  refine Subtype.ext <| funext fun τ ↦ ?_
  by_cases hτ : τ ∈ Set.range (embedStore (Var := Var))
  · rcases hτ with ⟨p, rfl⟩
    rw [embedCostState_apply_embedStore]
    change OmegaCompletePartialOrder.ωSup
        ((ch.map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom p)) =
      OmegaCompletePartialOrder.ωSup
        (((ch.map embedCostStateOrderHom).map (OrderHom.Subtype.val _)).map
          (Pi.evalOrderHom (embedStore p)))
    refine congrArg OmegaCompletePartialOrder.ωSup ?_
    refine DFunLike.ext _ _ fun i ↦ ?_
    exact (embedCostState_apply_embedStore (ch i) p).symm
  · rw [embedCostState_apply_not_mem_range _ hτ]
    let cτ : OmegaCompletePartialOrder.Chain (𝒟 (Fin d)) :=
      ((ch.map embedCostStateOrderHom).map (OrderHom.Subtype.val _)).map (Pi.evalOrderHom τ)
    change (0 : 𝒟 (Fin d)) = OmegaCompletePartialOrder.ωSup cτ
    have hzero : ∀ k : ℕ, cτ k = 0 := fun k ↦ embedCostState_apply_not_mem_range (ch k) hτ
    have hstab : OmegaCompletePartialOrder.ωSup cτ = cτ 0 :=
      OmegaCompletePartialOrder.ωSup_eq_of_stabilizes cτ 0 fun k _ ↦ by
        rw [hzero k, hzero 0]
    rw [hstab, hzero 0]

lemma embedCostState_add (Δ₁ Δ₂ : CostState Var d) (h : Δ₁.trace + Δ₂.trace ≤ 1) :
    embedCostState (Δ₁.add Δ₂ h) =
      (embedCostState Δ₁).add (embedCostState Δ₂) (by simpa using h) :=
  map_add embedStore Δ₁ Δ₂ h

lemma embedCostState_restrict (b : Store Var → Prop)
    (Δ : CostState Var d)
    [DecidablePred (fun p : Store Var × ℕ ↦ b p.1)]
    [DecidablePred (liftPred b)] :
    embedCostState (Δ.restrict fun p ↦ b p.1) =
      (embedCostState Δ).restrict (liftPred b) := by
  unfold embedCostState
  rw [CQState.restrict_map]
  congr 1
  exact CQState.restrict_congr rfl fun _ _ ↦ Iff.rfl

lemma embedCostState_restrict_not (b : Store Var → Prop)
    (Δ : CostState Var d)
    [DecidablePred (fun p : Store Var × ℕ ↦ ¬ b p.1)]
    [DecidablePred (fun τ : Store (Option Var) ↦ ¬ liftPred b τ)] :
    embedCostState (Δ.restrict fun p ↦ ¬ b p.1) =
      (embedCostState Δ).restrict (fun τ ↦ ¬ liftPred b τ) := by
  unfold embedCostState
  rw [CQState.restrict_map]
  congr 1
  exact CQState.restrict_congr rfl fun _ _ ↦ Iff.rfl

lemma embedCostState_charge [DecidableEq Var] (w : ℕ) (Δ : CostState Var d) :
    embedCostState ((charge w).toStateFun Δ) =
      (embedCostState Δ).assign none (fun τ ↦ τ none + (w : ℤ)) := by
  unfold embedCostState CQState.assign
  rw [toStateFun_charge, CQState.map_map, CQState.map_map]
  congr 1
  funext p
  exact embedStore_add_cost p w

lemma embedCostState_costAssign [DecidableEq Var] (x : Var) (e : Expr Var)
    (Δ : CostState Var d) :
    embedCostState ((costAssign x e).toStateFun Δ) =
      (embedCostState Δ).assign (some x) (liftExpr e) := by
  unfold embedCostState CQState.assign
  rw [toStateFun_costAssign, CQState.map_map, CQState.map_map]
  congr 1
  funext p
  exact embedStore_subst p x e

lemma embedCostState_qAssign (U : Unitary d) (Δ : CostState Var d) :
    embedCostState (Δ.qAssign U) = (embedCostState Δ).qAssign U := by
  simpa [embedCostState, CQState.qAssign] using (CQState.conj_map Δ embedStore U.1 _).symm

lemma embedCostState_qSet [NeZero d] (Δ : CostState Var d) :
    embedCostState Δ.qSet = (embedCostState Δ).qSet := by
  refine Subtype.ext <| funext fun τ ↦ ?_
  by_cases hτ : τ ∈ Set.range (embedStore (Var := Var))
  · rcases hτ with ⟨p, rfl⟩
    simp [embedCostState_apply_embedStore, CQState.qSet_val]
  · simp [embedCostState_apply_not_mem_range _ hτ, CQState.qSet_val]

lemma embedCostState_costMeasure [DecidableEq Var] {i : ℕ} (x : Var) (ℳ : Measurement d i)
    (Δ : CostState Var d) :
    embedCostState ((costMeasure x ℳ).toStateFun Δ) =
      (embedCostState Δ).qMeasurement (some x) ℳ := by
  simp only [toStateFun_costMeasure, cqCostMeasure, embedCostState, map_sum, CQState.qMeasurement]
  congr 1
  ext o : 1
  rw [CQState.map_map, CQState.conj_map, CQState.assign, CQState.map_map]
  congr 1
  funext p
  exact embedStore_subst_const p x (o.1 : ℤ)

end GhostStatePushforward

section GhostInstrumentation

/-- **Finite-Approximant (`whileRec`) Equivalence:** If a cost-tracked loop body and its
ghost-instrumented counterpart agree under `embedCostState` on every `CostState Var d`, then
their `n`-step `whileRec` unrollings agree identically for every `n : ℕ` and every initial
`CostState Var d`. -/
theorem embedCostState_whileRec
    {Var : Type} {d : ℕ}
    (bodyCost : Q (Store Var × ℕ) d Unit)
    (bodyGhost : Q (Store (Option Var)) d Unit)
    (b : Store Var → Prop)
    [DecidablePred (fun p : Store Var × ℕ ↦ b p.1)]
    [DecidablePred (liftPred b)]
    (hbody : ∀ Δ : CostState Var d,
      embedCostState (bodyCost.toStateFun Δ) = bodyGhost.toStateFun (embedCostState Δ))
    (n : ℕ) (Δ : CostState Var d) :
    embedCostState ((whileRec bodyCost (fun p ↦ b p.1) n).toStateFun Δ) =
      (whileRec bodyGhost (liftPred b) n).toStateFun (embedCostState Δ) := by
  induction n generalizing Δ with
  | zero =>
      simp [whileRec]
  | succ n ih =>
      simp only [whileRec_succ, Q.toStateFun_cqIf, Q.toStateFun_bind, Q.toStateFun_pure]
      rw [embedCostState_add]
      congr 1
      · rw [ih, hbody, embedCostState_restrict b Δ]
      · exact embedCostState_restrict_not b Δ

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Ghost counter increment statement `none := none + w` in `QProg (Option Var) d`. -/
def ghostCharge (w : ℕ) : QProg (Option Var) d :=
  .assign none (fun τ ↦ τ none + (w : ℤ))

/-- Source-to-source ghost-variable cost instrumentation compiling any `QProg Var d` into a
standard `QProg (Option Var) d` whose ghost variable `none` accumulates cost at the exact same
charge points as `costInterp` (`TailBounds.lean:333-353`). -/
def ghostInstrument (model : ControlCostModel d) : QProg Var d → QProg (Option Var) d
  | .skip => .skip
  | .abort => .abort
  | .assign x e => .qSeq (ghostCharge model.assignmentCost) (.assign (some x) (liftExpr e))
  | .qMeasure x ℳ => .qSeq (ghostCharge (model.measurementCost ℳ)) (.qMeasure (some x) ℳ)
  | .qSet => .qSeq (ghostCharge model.resetCost) .qSet
  | .qAssign U => .qSeq (ghostCharge (model.unitaryCost U)) (.qAssign U)
  | .qSeq c₁ c₂ => .qSeq (ghostInstrument model c₁) (ghostInstrument model c₂)
  | @QProg.qIf _ _ b _ c₁ c₂ =>
      .qSeq (ghostCharge model.branchCost)
        (.qIf (liftPred b) (ghostInstrument model c₁) (ghostInstrument model c₂))
  | @QProg.qWhile _ _ b _ c =>
      .qWhile (liftPred b)
        (.qSeq (ghostCharge model.loopGuardCost) (ghostInstrument model c))

/-- **Full Ghost-Counter Semantics Equivalence (All Programs, Arbitrary Initial `CostState`):**
For every program `prog : QProg Var d` (including loop-free programs, `qIf` with nonzero
`branchCost`, measurement overwriting a user variable, aborting branches, and arbitrary nested
`qWhile` loops with nonzero `loopGuardCost`) and every initial `Δ : CostState Var d` (including
nonzero initial cost counters and arbitrary classical-quantum-cost correlations), pushing forward
`costInterp model prog` along `embedStore` equals executing `ghostInstrument model prog` under
ordinary upstream `interp`. -/
theorem embedCostState_costInterp (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) :
    embedCostState ((costInterp model prog).toStateFun Δ) =
      (interp (ghostInstrument model prog)).toStateFun (embedCostState Δ) := by
  induction prog generalizing Δ with
  | skip =>
      rfl
  | abort =>
      simp [costInterp, ghostInstrument]
  | assign x e =>
      simp only [costInterp, ghostInstrument, ghostCharge, interp_qSeq, interp_assign,
        Q.toStateFun_bind, Q.toStateFun_assign]
      rw [embedCostState_costAssign, embedCostState_charge]
  | qMeasure x ℳ =>
      simp only [costInterp, ghostInstrument, ghostCharge, interp_qSeq, interp_assign,
        interp_qMeasure, Q.toStateFun_bind, Q.toStateFun_assign, Q.toStateFun_qMeasurement]
      rw [embedCostState_costMeasure, embedCostState_charge]
  | qSet =>
      simp only [costInterp, ghostInstrument, ghostCharge, interp_qSeq, interp_assign,
        interp_qSet, Q.toStateFun_bind, Q.toStateFun_assign, Q.toStateFun_qSet]
      rw [embedCostState_qSet, embedCostState_charge]
  | qAssign U =>
      simp only [costInterp, ghostInstrument, ghostCharge, interp_qSeq, interp_assign,
        interp_qAssign, Q.toStateFun_bind, Q.toStateFun_assign, Q.toStateFun_qAssign]
      rw [embedCostState_qAssign, embedCostState_charge]
  | qSeq c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, ghostInstrument, interp_qSeq, Q.toStateFun_bind]
      rw [ih₂, ih₁]
  | qIf b c₁ c₂ ih₁ ih₂ =>
      simp only [costInterp, ghostInstrument, ghostCharge, interp_qSeq, interp_assign, interp_qIf,
        Q.toStateFun_bind, Q.toStateFun_assign, Q.toStateFun_cqIf]
      rw [embedCostState_add]
      congr 1
      · rw [ih₁, embedCostState_restrict b, embedCostState_charge]
      · rw [ih₂, embedCostState_restrict_not b, embedCostState_charge]
  | qWhile b c ih =>
      let _ : DecidablePred (fun p : Store Var × ℕ ↦ b p.1) :=
        fun p ↦ inferInstanceAs (Decidable (b p.1))
      let bodyCost : Q (Store Var × ℕ) d Unit := do
        charge model.loopGuardCost
        costInterp model c
      let bodyGhost : Q (Store (Option Var)) d Unit :=
        interp (.qSeq (ghostCharge model.loopGuardCost) (ghostInstrument model c))
      have hbody : ∀ s : CostState Var d,
          embedCostState (bodyCost.toStateFun s) = bodyGhost.toStateFun (embedCostState s) := by
        intro s
        simp only [bodyCost, bodyGhost, ghostCharge, interp_qSeq, interp_assign,
          Q.toStateFun_bind, Q.toStateFun_assign]
        rw [ih, embedCostState_charge]
      simp only [costInterp, ghostInstrument, interp_qWhile, Q.toStateFun_ωSup]
      change embedCostState
          (OmegaCompletePartialOrder.ωSup
            ((OmegaCompletePartialOrder.Chain.map
              ⟨whileRec bodyCost (fun p ↦ b p.1), whileRec_monotone _ _⟩
              Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom Δ))) =
        OmegaCompletePartialOrder.ωSup
          ((OmegaCompletePartialOrder.Chain.map
            ⟨whileRec bodyGhost (liftPred b), whileRec_monotone _ _⟩
            Q.toStateFunEmb.toOrderHom).map (Pi.evalOrderHom (embedCostState Δ)))
      rw [embedCostState_ωSup]
      congr 1
      ext n
      exact embedCostState_whileRec bodyCost bodyGhost b hbody n Δ

end GhostInstrumentation

section GhostDistributionalReadouts

variable {Var : Type} {d : ℕ}

/-- Probability mass of ghost-instrumented paths whose ghost counter `none` equals `k`. -/
noncomputable def ghostCostProb (Γ : CQState (Store (Option Var)) d) (k : ℕ) : ℝ≥0 :=
  (Γ.restrict fun τ ↦ τ none = (k : ℤ)).trace

/-- Exceedance probability `Pr(C > B)` read directly from the ghost counter `none`. -/
noncomputable def ghostExceedProb (Γ : CQState (Store (Option Var)) d) (B : ℕ) : ℝ≥0 :=
  (Γ.restrict fun τ ↦ (B : ℤ) < τ none).trace

/-- Expected cost read directly from the ghost counter `none` (clamped at `0` via `Int.toNat`). -/
noncomputable def ghostExpectedCost (Γ : CQState (Store (Option Var)) d) : ℝ≥0∞ :=
  ∑' τ : Store (Option Var), ((τ none).toNat : ℝ≥0∞) * ↑(Γ τ).trace

/-- Exponential MGF `E[exp(t · C)]` read directly from the ghost counter `none` (clamped at `0`
via `Int.toNat` on any negative ghost counter, matching `ghostExpectedCost`; embedded ghost
executions carry zero mass on negative counters by `ghostInstrument_apply_of_neg`). -/
noncomputable def ghostMGF (t : ℝ≥0) (Γ : CQState (Store (Option Var)) d) : ℝ≥0∞ :=
  ∑' τ : Store (Option Var),
    ENNReal.ofReal (Real.exp ((t : ℝ) * ((τ none).toNat : ℝ))) * ↑(Γ τ).trace

theorem ghostCostProb_embedCostState (Δ : CostState Var d) (k : ℕ) :
    ghostCostProb (embedCostState Δ) k = costProb Δ k := by
  unfold ghostCostProb costProb embedCostState
  rw [CQState.restrict_map, CQState.trace_map]
  congr 1
  exact CQState.restrict_congr rfl fun p _ ↦ Int.ofNat_inj

theorem ghostExceedProb_embedCostState (Δ : CostState Var d) (B : ℕ) :
    ghostExceedProb (embedCostState Δ) B = exceedProb Δ B := by
  unfold ghostExceedProb exceedProb embedCostState
  rw [CQState.restrict_map, CQState.trace_map]
  congr 1
  exact CQState.restrict_congr rfl fun p _ ↦ Int.ofNat_lt

private lemma tsum_embedCostState_eq (Δ : CostState Var d)
    (w : Store (Option Var) → ℝ≥0∞) :
    (∑' τ : Store (Option Var), w τ * ↑(embedCostState Δ τ).trace) =
      ∑' p : Store Var × ℕ, w (embedStore p) * ↑(Δ p).trace := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun p ↦ embedStore p.1) ?_ ?_ ?_
  · intro p₁ p₂ h
    exact Subtype.ext (embedStore_injective h)
  · intro τ hτ
    have hmem : τ ∈ Set.range (embedStore (Var := Var)) := by
      by_contra hnot
      apply hτ
      simp [embedCostState_apply_not_mem_range Δ hnot]
    rcases hmem with ⟨p, rfl⟩
    refine ⟨⟨p, ?_⟩, rfl⟩
    intro hp
    apply hτ
    simpa [embedCostState_apply_embedStore] using hp
  · intro p
    simp [embedCostState_apply_embedStore]

theorem ghostExpectedCost_embedCostState (Δ : CostState Var d) :
    ghostExpectedCost (embedCostState Δ) = stateExpectedCost Δ := by
  unfold ghostExpectedCost stateExpectedCost
  rw [tsum_embedCostState_eq]
  refine tsum_congr fun p ↦ ?_
  simp

theorem ghostMGF_embedCostState (t : ℝ≥0) (Δ : CostState Var d) :
    ghostMGF t (embedCostState Δ) = stateMGF t Δ := by
  unfold ghostMGF stateMGF
  rw [tsum_embedCostState_eq]
  refine tsum_congr fun p ↦ ?_
  simp

variable [DecidableEq Var] [NeZero d]

/-- Running `ghostInstrument model prog` from any embedded state `embedCostState Δ` assigns zero
mass to every negative ghost-counter store. -/
theorem ghostInstrument_apply_of_neg (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) {τ : Store (Option Var)} (hτ : τ none < 0) :
    ((interp (ghostInstrument model prog)).toStateFun (embedCostState Δ)) τ = 0 := by
  rw [← embedCostState_costInterp]
  exact embedCostState_apply_of_neg _ hτ

theorem ghostCostProb_ghostInstrument (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) (k : ℕ) :
    ghostCostProb ((interp (ghostInstrument model prog)).toStateFun (embedCostState Δ)) k =
      costProb ((costInterp model prog).toStateFun Δ) k := by
  rw [← embedCostState_costInterp, ghostCostProb_embedCostState]

theorem ghostExceedProb_ghostInstrument (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) (B : ℕ) :
    ghostExceedProb ((interp (ghostInstrument model prog)).toStateFun (embedCostState Δ)) B =
      exceedProb ((costInterp model prog).toStateFun Δ) B := by
  rw [← embedCostState_costInterp, ghostExceedProb_embedCostState]

theorem ghostExpectedCost_ghostInstrument (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) :
    ghostExpectedCost ((interp (ghostInstrument model prog)).toStateFun (embedCostState Δ)) =
      stateExpectedCost ((costInterp model prog).toStateFun Δ) := by
  rw [← embedCostState_costInterp, ghostExpectedCost_embedCostState]

theorem ghostMGF_ghostInstrument (t : ℝ≥0) (model : ControlCostModel d) (prog : QProg Var d)
    (Δ : CostState Var d) :
    ghostMGF t ((interp (ghostInstrument model prog)).toStateFun (embedCostState Δ)) =
      stateMGF t ((costInterp model prog).toStateFun Δ) := by
  rw [← embedCostState_costInterp, ghostMGF_embedCostState]

end GhostDistributionalReadouts

end ResourceCounting.GhostCounter
