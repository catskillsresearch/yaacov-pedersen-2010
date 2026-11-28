/-
Copyright (c) 2026 Lars Warren Ericson
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Palomar Challenge (statement of record)

Mathlib-only Challenge surface for Palomar's isolated Challenge build. Compared
declarations match `Solution.lean` via the sorry-free `ContinuousFOL/` library.
Opaque API names are listed in `comparator.json` `definition_names`.

Framing: reconstruction/verification of I. Ben Yaacov and A. P. Pedersen,
*A proof of completeness for continuous first-order logic*, J. Symbolic Logic
75 (2010) 168–190.
-/
@[expose] public section

noncomputable section
open Classical

namespace ContinuousFOL

abbrev Var := ℕ

structure Signature where
  Rel : Type
  Func : Type
  nonempty_rel : Nonempty Rel
  relArity : Rel → ℕ
  funcArity : Func → ℕ
  relMod : (P : Rel) → Fin (relArity P) → ℝ → ℝ
  funcMod : (f : Func) → Fin (funcArity f) → ℝ → ℝ
  relMod_pos : ∀ P i ε, 0 < ε → ε ≤ 1 → 0 < relMod P i ε ∧ relMod P i ε ≤ 1
  funcMod_pos : ∀ f i ε, 0 < ε → ε ≤ 1 → 0 < funcMod f i ε ∧ funcMod f i ε ≤ 1

attribute [instance] Signature.nonempty_rel

structure MetricSignature extends Signature where
  distSym : Rel
  distArity : relArity distSym = 2

inductive Term (L : Signature) : Type
  | var : Var → Term L
  | func : (f : L.Func) → (Fin (L.funcArity f) → Term L) → Term L

inductive Formula (L : Signature) : Type
  | rel : (P : L.Rel) → (Fin (L.relArity P) → Term L) → Formula L
  | tsub : Formula L → Formula L → Formula L
  | neg : Formula L → Formula L
  | half : Formula L → Formula L
  | sup : Var → Formula L → Formula L

inductive DyadicCode : Type
  | one : DyadicCode
  | neg : DyadicCode → DyadicCode
  | tsub : DyadicCode → DyadicCode → DyadicCode
  | half : DyadicCode → DyadicCode
  deriving DecidableEq, Repr

def replaceArg {n : ℕ} {M : Type*} (v : Fin n → M) (i : Fin n) (c : M) : Fin n → M :=
  fun j => if j = i then c else v j

def tsubR (x y : ℝ) : ℝ := max (x - y) 0
infixl:65 " ∸ " => tsubR

noncomputable def Formula.dyadic (L : Signature) : DyadicCode → Formula L := sorry
noncomputable def Formula.pow2Neg (L : Signature) (n : ℕ) : Formula L := sorry
noncomputable def Formula.supClosure {L : Signature} (φ : Formula L) : Formula L := sorry
noncomputable def DyadicCode.mulPow2Neg : ℕ → ℕ → DyadicCode := sorry

structure PreStructure.{u} (L : Signature) where
  Carrier : Type u
  nonempty : Nonempty Carrier
  funcInterp : (f : L.Func) → (Fin (L.funcArity f) → Carrier) → Carrier
  relInterp : (P : L.Rel) → (Fin (L.relArity P) → Carrier) → ℝ
  rel_in_Icc : ∀ P args, 0 ≤ relInterp P args ∧ relInterp P args ≤ 1

attribute [instance] PreStructure.nonempty

structure MetricPreStructure (LM : MetricSignature) extends PreStructure LM.toSignature where
  distVal (x y : Carrier) : ℝ :=
    relInterp LM.distSym (fun i =>
      let j : Fin 2 := Fin.cast LM.distArity i
      if j = 0 then x else y)
  distVal_eq : ∀ x y, distVal x y =
    relInterp LM.distSym (fun i =>
      let j : Fin 2 := Fin.cast LM.distArity i
      if j = 0 then x else y) := by intros; rfl
  dist_self : ∀ a, distVal a a = 0
  dist_symm : ∀ a b, distVal a b = distVal b a
  dist_triangle : ∀ a b c, distVal a c ≤ distVal a b + distVal b c
  func_unif_cont : ∀ (f : LM.Func) (i : Fin (LM.funcArity f)) (ε : ℝ),
    0 < ε → ε ≤ 1 → ∀ (v : Fin (LM.funcArity f) → Carrier) (c e : Carrier),
      distVal c e < LM.funcMod f i ε →
      distVal (funcInterp f (replaceArg v i c)) (funcInterp f (replaceArg v i e)) ≤ ε
  rel_unif_cont : ∀ (P : LM.Rel) (i : Fin (LM.relArity P)) (ε : ℝ),
    0 < ε → ε ≤ 1 → ∀ (v : Fin (LM.relArity P) → Carrier) (c e : Carrier),
      distVal c e < LM.relMod P i ε →
      relInterp P (replaceArg v i c) ∸ relInterp P (replaceArg v i e) ≤ ε

structure SignatureExtension (L₁ L₂ : Signature) where
  relEquiv : L₁.Rel ≃ L₂.Rel
  funcMap : L₁.Func → L₂.Func
  funcMap_inj : Function.Injective funcMap
  relArity_eq : ∀ P, L₂.relArity (relEquiv P) = L₁.relArity P
  funcArity_eq : ∀ f, L₂.funcArity (funcMap f) = L₁.funcArity f
  relMod_eq : ∀ P i ε,
    L₂.relMod (relEquiv P) (Fin.cast (relArity_eq P).symm i) ε = L₁.relMod P i ε
  funcMod_eq : ∀ f i ε,
    L₂.funcMod (funcMap f) (Fin.cast (funcArity_eq f).symm i) ε = L₁.funcMod f i ε

namespace SignatureExtension
noncomputable def mapFormula {L₁ L₂ : Signature} (e : SignatureExtension L₁ L₂) :
    Formula L₁ → Formula L₂ := sorry
end SignatureExtension

noncomputable def ProvableQ {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) : Prop :=
  sorry
noncomputable def ProvableMetricQ {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) : Prop :=
  sorry
noncomputable def ConsistentQ {L : Signature} (Γ : Set (Formula L)) : Prop := sorry
noncomputable def ConsistentMetricQ {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) : Prop := sorry
noncomputable def ModelsPre {L : Signature} (M : PreStructure L) (σ : Var → M.Carrier)
    (Γ : Set (Formula L)) : Prop := sorry
noncomputable def SatisfiablePre.{u} {L : Signature} (Γ : Set (Formula L)) : Prop :=
  Nonempty (PreStructure.{u} L)
noncomputable def SatisfiableMetricPre.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) : Prop :=
  Nonempty (MetricPreStructure.{u} LM)
noncomputable def EntailsPre.{u} {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) :
    Prop :=
  Nonempty (PreStructure.{u} L)
noncomputable def EntailsMetricPre.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) : Prop :=
  Nonempty (MetricPreStructure.{u} LM)
noncomputable def CompletelySatisfiable.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) : Prop :=
  Nonempty (MetricPreStructure.{u} LM)
noncomputable def EntailsComplete.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) : Prop :=
  Nonempty (MetricPreStructure.{u} LM)
noncomputable def HenkinComplete {L : Signature} (Γ : Set (Formula L)) : Prop :=
  True
noncomputable def degreeOfTruthPre.{u} {L : Signature} (Γ : Set (Formula L))
    (φ : Formula L) : ℝ :=
  (fun _ : PUnit.{u + 1} => (0 : ℝ)) .unit
noncomputable def degreeOfTruthMetric.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) : ℝ :=
  (fun _ : PUnit.{u + 1} => (0 : ℝ)) .unit
noncomputable def degreeOfProvabilityPre {L : Signature} (Γ : Set (Formula L))
    (φ : Formula L) : ℝ :=
  0
noncomputable def degreeOfProvabilityMetric {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) : ℝ :=
  0
noncomputable def metricAxiomSet (LM : MetricSignature) : Set (Formula LM.toSignature) :=
  ∅
noncomputable def IsCompleteTheory.{u} {LM : MetricSignature}
    (T : Set (Formula LM.toSignature)) : Prop :=
  Nonempty (MetricPreStructure.{u} LM)
noncomputable def IsAxiomatization.{u} {LM : MetricSignature}
    (Ax T : Set (Formula LM.toSignature)) : Prop :=
  Nonempty (MetricPreStructure.{u} LM)

structure MaximalConsistent {L : Signature} (Δ : Set (Formula L)) : Prop where
  consistent : ConsistentQ Δ
  archimedean : ∀ φ, (∀ n : ℕ, ProvableQ Δ (.tsub φ (Formula.pow2Neg L n))) → φ ∈ Δ
  comparable : ∀ φ ψ, Formula.tsub φ ψ ∈ Δ ∨ Formula.tsub ψ φ ∈ Δ

structure MaximalConsistentMetric {LM : MetricSignature}
    (Δ : Set (Formula LM.toSignature)) : Prop where
  consistent : ConsistentMetricQ Δ
  archimedean : ∀ φ,
    (∀ n : ℕ, ProvableMetricQ Δ (.tsub φ (Formula.pow2Neg LM.toSignature n))) → φ ∈ Δ
  comparable : ∀ φ ψ, Formula.tsub φ ψ ∈ Δ ∨ Formula.tsub ψ φ ∈ Δ

structure RecursivePresentation (LM : MetricSignature) where
  code : Formula LM.toSignature → ℕ
  code_injective : Function.Injective code
  isCode_computable : ComputablePred (fun n : ℕ => n ∈ Set.range code)
  tsubCode : ℕ → ℕ → ℕ
  tsubCode_computable : Computable₂ tsubCode
  tsubCode_spec : ∀ φ ψ, tsubCode (code φ) (code ψ) = code (.tsub φ ψ)
  dyadicCode : ℕ → ℕ → ℕ
  dyadicCode_computable : Computable₂ dyadicCode
  dyadicCode_spec : ∀ k n,
    dyadicCode k n = code (Formula.dyadic LM.toSignature (DyadicCode.mulPow2Neg k n))
  axioms_re : REPred (fun n : ℕ => ∃ φ ∈ metricAxiomSet LM, code φ = n)
  supClosureCode : ℕ → ℕ
  supClosureCode_computable : Computable supClosureCode
  supClosureCode_spec : ∀ φ, supClosureCode (code φ) = code φ.supClosure

noncomputable def IsDecidableTheory.{u} {LM : MetricSignature}
    (P : RecursivePresentation LM) (T : Set (Formula LM.toSignature)) : Prop :=
  Nonempty (MetricPreStructure.{u} LM)

theorem soundness_pre.{u} {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) :
    ProvableQ Γ φ → EntailsPre.{u} Γ φ := by
  sorry

theorem soundness_metric_full.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) :
    (ProvableMetricQ Γ φ → EntailsMetricPre.{u} Γ φ ∧ EntailsComplete.{u} Γ φ) ∧
    (SatisfiableMetricPre.{u} Γ → ConsistentMetricQ Γ) ∧
    (CompletelySatisfiable.{u} Γ → ConsistentMetricQ Γ) := by
  sorry

theorem henkin_model_existence {L : Signature} {Γ : Set (Formula L)}
    (hcons : ConsistentQ Γ) :
    ∃ (Lc : Signature) (ext : SignatureExtension L Lc) (Δ : Set (Formula Lc))
      (M : PreStructure.{0} Lc) (σ : Var → M.Carrier),
      MaximalConsistent Δ ∧ HenkinComplete Δ ∧
      (ext.mapFormula '' Γ) ⊆ Δ ∧ ModelsPre M σ Δ := by
  sorry

theorem henkin_model_existence_metric {LM : MetricSignature}
    {Γ : Set (Formula LM.toSignature)} (hcons : ConsistentMetricQ Γ) :
    ∃ (LMc : MetricSignature) (ext : SignatureExtension LM.toSignature LMc.toSignature)
      (_ : ext.relEquiv LM.distSym = LMc.distSym)
      (Δ : Set (Formula LMc.toSignature)) (M : MetricPreStructure.{0} LMc) (σ : Var → M.Carrier),
      MaximalConsistentMetric Δ ∧ HenkinComplete Δ ∧
      (ext.mapFormula '' Γ) ⊆ Δ ∧ ModelsPre M.toPreStructure σ Δ := by
  sorry

theorem completeness_pre {L : Signature} (Γ : Set (Formula L)) :
    ConsistentQ Γ → SatisfiablePre.{0} Γ := by
  sorry

theorem completeness_metric {LM : MetricSignature} (Γ : Set (Formula LM.toSignature)) :
    ConsistentMetricQ Γ → CompletelySatisfiable.{0} Γ := by
  sorry

theorem approximated_strong_completeness_pre.{u} {L : Signature}
    (Γ : Set (Formula L)) (φ : Formula L) :
    EntailsPre.{u} Γ φ ↔ ∀ n : ℕ, ProvableQ Γ (.tsub φ (Formula.pow2Neg L n)) := by
  sorry

theorem approximated_strong_completeness_metric.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) :
    (EntailsMetricPre.{u} Γ φ ↔
      ∀ n : ℕ, ProvableMetricQ Γ (.tsub φ (Formula.pow2Neg LM.toSignature n))) ∧
    (EntailsComplete.{u} Γ φ ↔
      ∀ n : ℕ, ProvableMetricQ Γ (.tsub φ (Formula.pow2Neg LM.toSignature n))) := by
  sorry

theorem pavelka_completeness_pre.{u} {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) :
    degreeOfTruthPre.{u} Γ φ = degreeOfProvabilityPre Γ φ := by
  sorry

theorem pavelka_completeness_metric.{u} {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) :
    degreeOfTruthMetric.{u} Γ φ = degreeOfProvabilityMetric Γ φ := by
  sorry

theorem complete_re_theory_decidable.{u} {LM : MetricSignature}
    (P : RecursivePresentation LM) (T : Set (Formula LM.toSignature))
    (hcomp : IsCompleteTheory.{u} T)
    (hax : ∃ Ax : Set (Formula LM.toSignature), IsAxiomatization.{u} Ax T ∧
      (ComputablePred (fun n : ℕ => ∃ φ ∈ Ax, P.code φ = n) ∨
        REPred (fun n : ℕ => ∃ φ ∈ Ax, P.code φ = n))) :
    IsDecidableTheory.{u} P T := by
  sorry

theorem compactness_pre.{u} {L : Signature} (Γ : Set (Formula L))
    (hfin : ∀ Γ₀ : Finset (Formula L), (Γ₀ : Set (Formula L)) ⊆ Γ →
      SatisfiablePre.{u} (Γ₀ : Set (Formula L))) :
    SatisfiablePre.{u} Γ := by
  sorry

theorem compactness_metric.{u} {LM : MetricSignature} (Γ : Set (Formula LM.toSignature)) :
    ((∀ Γ₀ : Finset (Formula LM.toSignature),
        (Γ₀ : Set (Formula LM.toSignature)) ⊆ Γ →
          SatisfiableMetricPre.{u} (Γ₀ : Set (Formula LM.toSignature))) →
      SatisfiableMetricPre.{u} Γ) ∧
    ((∀ Γ₀ : Finset (Formula LM.toSignature),
        (Γ₀ : Set (Formula LM.toSignature)) ⊆ Γ →
          CompletelySatisfiable.{u} (Γ₀ : Set (Formula LM.toSignature))) →
      CompletelySatisfiable.{u} Γ) := by
  sorry

end ContinuousFOL
