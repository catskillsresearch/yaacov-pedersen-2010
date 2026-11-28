/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in file LICENSE.

Paper pin: §7 FO provability with metric; vision.md page 14
-/
module

public import ContinuousFOL.Group2Axioms.MetricAxiomSchema
public import Mathlib.Data.Set.Basic

@[expose] public section

noncomputable section
open Classical

namespace ContinuousFOL

/-- Derivability certificate for metric `Γ ⊢_Q φ`. -/
inductive ProvableMetricQCore {LM : MetricSignature} (Γ : Set (Formula LM.toSignature)) :
    Formula LM.toSignature → Prop
  | ax  {xs : List Var} {ψ : Formula LM.toSignature} :
      MetricAxiomSchema (LM := LM) ψ → ProvableMetricQCore Γ (Formula.genList xs ψ)
  | hyp {φ : Formula LM.toSignature} : φ ∈ Γ → ProvableMetricQCore Γ φ
  | mp  {φ ψ : Formula LM.toSignature} :
      ProvableMetricQCore Γ φ → ProvableMetricQCore Γ (.tsub ψ φ) → ProvableMetricQCore Γ ψ

/-- Provability `Γ ⊢_Q φ` over a metric signature (all generalizations of (A1)–(A14)). -/
abbrev ProvableMetricQ {LM : MetricSignature} (Γ : Set (Formula LM.toSignature))
    (φ : Formula LM.toSignature) : Prop :=
  ProvableMetricQCore Γ φ

end ContinuousFOL
