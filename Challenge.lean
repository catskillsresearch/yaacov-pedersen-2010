/-
Copyright (c) 2026 Lars Warren Ericson
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Function.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Palomar Challenge (statement of record)

Mathlib-only Challenge surface. Semantic definitions match `ContinuousFOL/`;
proof-system predicates `ProvableQ` / `ProvableMetricQ` / `metricAxiomSet` are
opaque pins listed in `comparator.json` `definition_names`. Compared theorems
match `Solution.lean` via the sorry-free library.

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

def updateAssign {M : Type*} (σ : Var → M) (x : Var) (a : M) : Var → M :=
  fun y => if x = y then a else σ y

namespace DyadicCode
def zero : DyadicCode := .neg .one
def pow2Neg : ℕ → DyadicCode
  | 0 => .one
  | n + 1 => .half (pow2Neg n)
def val : DyadicCode → ℝ
  | .one => 1
  | .neg d => 1 - d.val
  | .tsub a b => a.val ∸ b.val
  | .half d => d.val / 2
def add (a b : DyadicCode) : DyadicCode := .neg (.tsub (.neg a) b)
def mulPow2Neg : ℕ → ℕ → DyadicCode
  | 0, _ => zero
  | k + 1, n => add (mulPow2Neg k n) (pow2Neg n)
end DyadicCode

namespace Term
variable {L : Signature}
def vars : Term L → Finset Var
  | .var x => {x}
  | .func _ args => Finset.univ.biUnion (fun i => (args i).vars)
def subst (s : Term L) (t : Term L) (x : Var) : Term L :=
  match s with
  | .var y => if y = x then t else .var y
  | .func f args => .func f (fun i => (args i).subst t x)
end Term

structure PreStructure.{u} (L : Signature) where
  Carrier : Type u
  nonempty : Nonempty Carrier
  funcInterp : (f : L.Func) → (Fin (L.funcArity f) → Carrier) → Carrier
  relInterp : (P : L.Rel) → (Fin (L.relArity P) → Carrier) → ℝ
  rel_in_Icc : ∀ P args, 0 ≤ relInterp P args ∧ relInterp P args ≤ 1

attribute [instance] PreStructure.nonempty

namespace Term
variable {L : Signature}
def eval (M : PreStructure L) (σ : Var → M.Carrier) : Term L → M.Carrier
  | .var x => σ x
  | .func f args => M.funcInterp f (fun i => (args i).eval M σ)
end Term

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

structure ContinuousStructure (LM : MetricSignature) extends MetricPreStructure LM where
  metricSpace : MetricSpace Carrier
  dist_eq : ∀ a b, @Dist.dist Carrier metricSpace.toDist a b = distVal a b
  completeSpace : @CompleteSpace Carrier metricSpace.toUniformSpace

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

namespace Formula
variable {L : Signature}
def freeVars : Formula L → Finset Var
  | .rel _ args => Finset.univ.biUnion (fun i => (args i).vars)
  | .tsub α β => α.freeVars ∪ β.freeVars
  | .neg α => α.freeVars
  | .half α => α.freeVars
  | .sup x α => α.freeVars.erase x
def freeSubst (φ : Formula L) (t : Term L) (x : Var) : Formula L :=
  match φ with
  | .rel P args => .rel P (fun i => (args i).subst t x)
  | .tsub α β => .tsub (α.freeSubst t x) (β.freeSubst t x)
  | .neg α => .neg (α.freeSubst t x)
  | .half α => .half (α.freeSubst t x)
  | .sup y α => if y = x then .sup y α else .sup y (α.freeSubst t x)
def minF (φ ψ : Formula L) : Formula L := .tsub φ (.tsub φ ψ)
def defaultAtom (L : Signature) : Formula L :=
  let P : L.Rel := Classical.arbitrary L.Rel
  .rel P (fun _ => .var 0)
def one (L : Signature) : Formula L :=
  let φ₀ := defaultAtom L
  .neg (.tsub φ₀ φ₀)
def dyadic (L : Signature) : DyadicCode → Formula L
  | .one => one L
  | .neg d => .neg (dyadic L d)
  | .tsub a b => .tsub (dyadic L a) (dyadic L b)
  | .half d => .half (dyadic L d)
def pow2Neg (L : Signature) (n : ℕ) : Formula L := dyadic L (.pow2Neg n)
def supClosure (φ : Formula L) : Formula L :=
  (φ.freeVars.sort (· ≤ ·)).foldr (fun x ψ => .sup x ψ) φ
def eval (M : PreStructure L) (σ : Var → M.Carrier) : Formula L → ℝ
  | .rel P args => M.relInterp P (fun i => (args i).eval M σ)
  | .tsub α β => α.eval M σ ∸ β.eval M σ
  | .neg α => 1 - α.eval M σ
  | .half α => α.eval M σ / 2
  | .sup x α => sSup (Set.range (fun a : M.Carrier => α.eval M (updateAssign σ x a)))
end Formula

namespace SignatureExtension
def mapTerm {L₁ L₂ : Signature} (e : SignatureExtension L₁ L₂) : Term L₁ → Term L₂
  | .var x => .var x
  | .func f args =>
      .func (e.funcMap f) (fun i => e.mapTerm (args (Fin.cast (e.funcArity_eq f) i)))
def mapFormula {L₁ L₂ : Signature} (e : SignatureExtension L₁ L₂) : Formula L₁ → Formula L₂
  | .rel P args =>
      .rel (e.relEquiv P) (fun i => e.mapTerm (args (Fin.cast (e.relArity_eq P) i)))
  | .tsub α β => .tsub (e.mapFormula α) (e.mapFormula β)
  | .neg α => .neg (e.mapFormula α)
  | .half α => .half (e.mapFormula α)
  | .sup x α => .sup x (e.mapFormula α)
end SignatureExtension

/-- Opaque pin: continuous FO provability without metric. -/
noncomputable def ProvableQ {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) : Prop :=
  sorry
/-- Opaque pin: continuous FO provability with metric. -/
noncomputable def ProvableMetricQ {LM : MetricSignature}
    (Γ : Set (Formula LM.toSignature)) (φ : Formula LM.toSignature) : Prop :=
  sorry
/-- Opaque pin: metric axiom set used by recursive presentations. -/
noncomputable def metricAxiomSet (LM : MetricSignature) : Set (Formula LM.toSignature) :=
  sorry

def ConsistentQ {L : Signature} (Γ : Set (Formula L)) : Prop :=
  ∃ φ : Formula L, ¬ ProvableQ Γ φ
def ConsistentMetricQ {LM : MetricSignature} (Γ : Set (Formula LM.toSignature)) : Prop :=
  ∃ φ : Formula LM.toSignature, ¬ ProvableMetricQ Γ φ

def ModelsPre {L : Signature} (M : PreStructure L) (σ : Var → M.Carrier)
    (Γ : Set (Formula L)) : Prop :=
  ∀ φ ∈ Γ, φ.eval M σ = 0
def SatisfiablePre.{u} {L : Signature} (Γ : Set (Formula L)) : Prop :=
  ∃ (M : PreStructure.{u} L) (σ : Var → M.Carrier), ModelsPre M σ Γ
def SatisfiableMetricPre.{u} {LM : MetricSignature} (Γ : Set (Formula LM.toSignature)) : Prop :=
  ∃ (M : MetricPreStructure.{u} LM) (σ : Var → M.Carrier), ModelsPre M.toPreStructure σ Γ
def EntailsPre.{u} {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) : Prop :=
  ∀ (M : PreStructure.{u} L) (σ : Var → M.Carrier), ModelsPre M σ Γ → φ.eval M σ = 0
def EntailsMetricPre.{u} {LM : MetricSignature} (Γ : Set (Formula LM.toSignature))
    (φ : Formula LM.toSignature) : Prop :=
  ∀ (M : MetricPreStructure.{u} LM) (σ : Var → M.Carrier),
    ModelsPre M.toPreStructure σ Γ → φ.eval M.toPreStructure σ = 0
def CompletelySatisfiable.{u} {LM : MetricSignature} (Γ : Set (Formula LM.toSignature)) : Prop :=
  ∃ (M : ContinuousStructure.{u} LM) (σ : Var → M.Carrier), ModelsPre M.toPreStructure σ Γ
def EntailsComplete.{u} {LM : MetricSignature} (Γ : Set (Formula LM.toSignature))
    (φ : Formula LM.toSignature) : Prop :=
  ∀ (M : ContinuousStructure.{u} LM) (σ : Var → M.Carrier),
    ModelsPre M.toPreStructure σ Γ → φ.eval M.toPreStructure σ = 0

def HenkinComplete {L : Signature} (Γ : Set (Formula L)) : Prop :=
  ∀ (φ : Formula L) (x : Var) (p q : DyadicCode),
    p.val < q.val →
    ∃ (c : L.Func) (hc : L.funcArity c = 0),
      let cTerm : Term L := .func c (fun i => (Fin.elim0 (Fin.cast hc i)))
      Formula.minF (.tsub (.sup x φ) (Formula.dyadic L q))
                   (.tsub (Formula.dyadic L p) (φ.freeSubst cTerm x)) ∈ Γ

def degreeOfTruthPre.{u} {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) : ℝ :=
  sSup {r : ℝ | ∃ (M : PreStructure.{u} L) (σ : Var → M.Carrier),
    ModelsPre M σ Γ ∧ r = φ.eval M σ}
def degreeOfTruthMetric.{u} {LM : MetricSignature} (Γ : Set (Formula LM.toSignature))
    (φ : Formula LM.toSignature) : ℝ :=
  sSup {r : ℝ | ∃ (M : MetricPreStructure.{u} LM) (σ : Var → M.Carrier),
    ModelsPre M.toPreStructure σ Γ ∧ r = φ.eval M.toPreStructure σ}
def degreeOfProvabilityPre {L : Signature} (Γ : Set (Formula L)) (φ : Formula L) : ℝ :=
  sInf {r : ℝ | ∃ p : DyadicCode, r = p.val ∧ ProvableQ Γ (.tsub φ (Formula.dyadic L p))}
def degreeOfProvabilityMetric {LM : MetricSignature} (Γ : Set (Formula LM.toSignature))
    (φ : Formula LM.toSignature) : ℝ :=
  sInf {r : ℝ | ∃ p : DyadicCode, r = p.val ∧
    ProvableMetricQ Γ (.tsub φ (Formula.dyadic LM.toSignature p))}

def IsSentence {L : Signature} (φ : Formula L) : Prop := φ.freeVars = ∅
def IsTheory {LM : MetricSignature} (T : Set (Formula LM.toSignature)) : Prop :=
  ∀ φ ∈ T, IsSentence φ
def IsCompleteTheory.{u} {LM : MetricSignature} (T : Set (Formula LM.toSignature)) : Prop :=
  IsTheory T ∧ ∃ (M : ContinuousStructure.{u} LM) (σ : Var → M.Carrier),
    T = {φ | IsSentence φ ∧ φ.eval M.toPreStructure σ = 0}
def IsAxiomatization.{u} {LM : MetricSignature} (Ax T : Set (Formula LM.toSignature)) : Prop :=
  IsTheory Ax ∧ ∀ φ, IsSentence φ → (φ ∈ T ↔ EntailsComplete.{u} Ax φ)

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

def DegreeUniformlyComputable.{u} {LM : MetricSignature} (P : RecursivePresentation LM)
    (T : Set (Formula LM.toSignature)) : Prop :=
  ∃ f : ℕ → ℕ → ℤ, Computable₂ f ∧
    ∀ φ : Formula LM.toSignature, IsSentence φ → ∀ n : ℕ,
      |(f (P.code φ) n : ℝ) / 2 ^ n - degreeOfTruthMetric.{u} T φ| ≤ (2 : ℝ) ^ (-(n : ℤ))

def IsDecidableTheory.{u} {LM : MetricSignature} (P : RecursivePresentation LM)
    (T : Set (Formula LM.toSignature)) : Prop :=
  (IsCompleteTheory.{u} T → DegreeUniformlyComputable.{u} P T) ∧
  (¬ IsCompleteTheory.{u} T → DegreeUniformlyComputable.{u} P T)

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
