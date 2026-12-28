import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linter.Lint

/-!
# Network Flow Theory: Basic Definitions and Weak Duality

This file defines capacitated directed flow networks, skew-symmetric flows,
non-negative flows (together with their value-preserving correspondence),
`s-t` cuts, the Flow-Cut Identity, and Weak Duality (`flowValue f ≤ cutCapacity K`)
over an arbitrary `LinearOrderedAddCommGroup`.
-/

namespace NetworkFlow

open Finset

/-- A capacitated directed flow network on vertex type `V` with capacity type `C`,
distinguished source `s` and sink `t` (`s ≠ t`), and non-negative edge capacities `cap`. -/
structure FlowNetwork (V : Type*) (C : Type*) [Zero C] [LE C] where
  /-- The source vertex. -/
  s : V
  /-- The sink vertex. -/
  t : V
  /-- The source and sink are distinct. -/
  hst : s ≠ t
  /-- Edge capacity function `cap u v`. -/
  cap : V → V → C
  /-- Capacities are non-negative. -/
  cap_nonneg : ∀ u v, 0 ≤ cap u v

/-- A skew-symmetric feasible `s-t` flow on a flow network `N`. -/
@[ext]
structure Flow {V C : Type*} [Fintype V] [LinearOrderedAddCommGroup C]
    (N : FlowNetwork V C) where
  /-- The skew-symmetric flow value on directed pair `(u, v)`. -/
  val : V → V → C
  /-- Skew symmetry: `val u v = -val v u`. -/
  skew : ∀ u v, val u v = -val v u
  /-- Capacity constraint: `val u v ≤ N.cap u v`. -/
  cap_le : ∀ u v, val u v ≤ N.cap u v
  /-- Flow conservation at all intermediate vertices. -/
  conserve : ∀ v, v ≠ N.s → v ≠ N.t → ∑ u : V, val v u = 0

/-- A non-negative feasible `s-t` flow on a flow network `N`, satisfying
`0 ≤ val u v ≤ cap u v` and out-flow = in-flow at intermediate vertices. -/
@[ext]
structure NonnegFlow {V C : Type*} [Fintype V] [LinearOrderedAddCommGroup C]
    (N : FlowNetwork V C) where
  /-- The non-negative flow on directed pair `(u, v)`. -/
  val : V → V → C
  /-- Non-negativity of flow on every edge. -/
  nonneg : ∀ u v, 0 ≤ val u v
  /-- Capacity constraint: `val u v ≤ N.cap u v`. -/
  cap_le : ∀ u v, val u v ≤ N.cap u v
  /-- Flow conservation: out-flow equals in-flow at intermediate vertices. -/
  conserve : ∀ v, v ≠ N.s → v ≠ N.t → ∑ u : V, val v u = ∑ u : V, val u v

/-- An `s-t` cut in a network on vertex type `V`, given by a finite set `S`
containing `s` and excluding `t`. -/
@[ext]
structure Cut (V : Type*) (s t : V) where
  /-- The source-side vertex set of the cut. -/
  S : Finset V
  /-- The source belongs to `S`. -/
  source_mem : s ∈ S
  /-- The sink does not belong to `S`. -/
  sink_not_mem : t ∉ S

section BasicProperties

variable {V C : Type*} [Fintype V] [LinearOrderedAddCommGroup C]

/-- The zero flow on any flow network `N`. -/
def Flow.zero (N : FlowNetwork V C) : Flow N where
  val _ _ := 0
  skew _ _ := by simp
  cap_le u v := N.cap_nonneg u v
  conserve _ _ _ := by simp

/-- On the diagonal `(u, u)`, any skew-symmetric flow in a `LinearOrderedAddCommGroup` is zero. -/
lemma Flow.val_self {N : FlowNetwork V C} (f : Flow N) (u : V) : f.val u u = 0 := by
  have h := f.skew u u
  rcases lt_trichotomy (f.val u u) 0 with hlt | heq | hgt
  · have : 0 < -f.val u u := neg_pos.mpr hlt
    rw [← h] at this
    exact absurd this (not_lt.mpr hlt.le)
  · exact heq
  · have : -f.val u u < 0 := neg_neg_of_pos hgt
    rw [← h] at this
    exact absurd this (not_lt.mpr hgt.le)

/-- The value of a skew-symmetric flow `f`, defined as net outflow from `N.s`. -/
def Flow.flowValue {N : FlowNetwork V C} (f : Flow N) : C :=
  ∑ v : V, f.val N.s v

@[simp]
lemma Flow.zero_flowValue (N : FlowNetwork V C) : (Flow.zero N).flowValue = 0 := by
  simp [Flow.flowValue, Flow.zero]

/-- The value of a non-negative flow `g`, defined as outflow minus inflow at `N.s`. -/
def NonnegFlow.flowValue {N : FlowNetwork V C} (g : NonnegFlow N) : C :=
  (∑ v : V, g.val N.s v) - ∑ v : V, g.val v N.s

/-- Auxiliary identity: `max x 0 - max (-x) 0 = x` in any `LinearOrderedAddCommGroup`. -/
private lemma max_zero_sub_max_neg_zero (x : C) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · have hnx : -x ≤ 0 := neg_nonpos.mpr hx
    rw [max_eq_left hx, max_eq_right hnx, sub_zero]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [max_eq_right hx, max_eq_left hnx, zero_sub, neg_neg]

/-- Canonical projection from a skew-symmetric flow `f` to a non-negative flow
by taking the positive part `max (f.val u v) 0`. -/
def Flow.toNonnegFlow {N : FlowNetwork V C} (f : Flow N) : NonnegFlow N where
  val u v := max (f.val u v) 0
  nonneg _ _ := le_max_right _ _
  cap_le u v := max_le (f.cap_le u v) (N.cap_nonneg u v)
  conserve v hvs hvt := by
    have hdiff : (∑ u : V, max (f.val v u) 0) - (∑ u : V, max (f.val u v) 0) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ u : V, max (f.val v u) 0 - max (f.val u v) 0 = f.val v u := by
        intro u
        rw [f.skew u v]
        exact max_zero_sub_max_neg_zero (f.val v u)
      simp_rw [hterm]
      exact f.conserve v hvs hvt
    exact sub_eq_zero.mp hdiff

/-- The non-negative projection preserves flow value. -/
lemma Flow.toNonnegFlow_flowValue {N : FlowNetwork V C} (f : Flow N) :
    f.toNonnegFlow.flowValue = f.flowValue := by
  simp only [NonnegFlow.flowValue, Flow.toNonnegFlow, Flow.flowValue]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [f.skew v N.s]
  exact max_zero_sub_max_neg_zero (f.val N.s v)

/-- Canonical lift from a non-negative flow `g` to a skew-symmetric flow
via `g.val u v - g.val v u`. -/
def NonnegFlow.toFlow {N : FlowNetwork V C} (g : NonnegFlow N) : Flow N where
  val u v := g.val u v - g.val v u
  skew u v := by rw [neg_sub]
  cap_le u v := by
    have h1 := g.cap_le u v
    have h2 := g.nonneg v u
    exact sub_le_self (g.val u v) h2 |>.trans h1
  conserve v hvs hvt := by
    rw [Finset.sum_sub_distrib, g.conserve v hvs hvt, sub_self]

/-- Lifting a non-negative flow to a skew-symmetric flow preserves flow value. -/
lemma NonnegFlow.toFlow_flowValue {N : FlowNetwork V C} (g : NonnegFlow N) :
    g.toFlow.flowValue = g.flowValue := by
  simp only [Flow.flowValue, NonnegFlow.toFlow, NonnegFlow.flowValue, Finset.sum_sub_distrib]

section CutsAndDuality

variable [DecidableEq V]

/-- The trivial `s-t` cut `{s}`. -/
def Cut.sourceCut (N : FlowNetwork V C) : Cut V N.s N.t where
  S := {N.s}
  source_mem := Finset.mem_singleton_self N.s
  sink_not_mem := by simp [N.hst.symm]

/-- The capacity of an `s-t` cut `K`, defined as the sum of capacities of edges
from `K.S` to `K.Sᶜ`. -/
def FlowNetwork.cutCapacity (N : FlowNetwork V C) (K : Cut V N.s N.t) : C :=
  ∑ u ∈ K.S, ∑ v ∈ K.Sᶜ, N.cap u v

/-- The cut capacity is always non-negative. -/
lemma FlowNetwork.cutCapacity_nonneg (N : FlowNetwork V C) (K : Cut V N.s N.t) :
    0 ≤ N.cutCapacity K := by
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => N.cap_nonneg u v

/-- The net flow crossing an `s-t` cut `K` from `K.S` to `K.Sᶜ`. -/
def Flow.netFlowAcross {N : FlowNetwork V C} (f : Flow N) (K : Cut V N.s N.t) : C :=
  ∑ u ∈ K.S, ∑ v ∈ K.Sᶜ, f.val u v

omit [DecidableEq V] in
/-- The double sum of a skew-symmetric flow over `S × S` vanishes. -/
lemma Flow.sum_self_block_eq_zero {N : FlowNetwork V C} (f : Flow N) (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ S, f.val u v = 0 := by
  have h : ∑ u ∈ S, ∑ v ∈ S, f.val u v = -(∑ u ∈ S, ∑ v ∈ S, f.val u v) := by
    calc ∑ u ∈ S, ∑ v ∈ S, f.val u v
        = ∑ u ∈ S, ∑ v ∈ S, (-f.val v u) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => f.skew u v
      _ = -(∑ u ∈ S, ∑ v ∈ S, f.val v u) := by simp [Finset.sum_neg_distrib]
      _ = -(∑ v ∈ S, ∑ u ∈ S, f.val v u) := by rw [Finset.sum_comm]
  rcases lt_trichotomy (∑ u ∈ S, ∑ v ∈ S, f.val u v) 0 with hlt | heq | hgt
  · have hpos : 0 < -(∑ u ∈ S, ∑ v ∈ S, f.val u v) := neg_pos.mpr hlt
    rw [← h] at hpos
    exact absurd hpos (not_lt.mpr hlt.le)
  · exact heq
  · have hneg : -(∑ u ∈ S, ∑ v ∈ S, f.val u v) < 0 := neg_neg_of_pos hgt
    rw [← h] at hneg
    exact absurd hneg (not_lt.mpr hgt.le)

/-- **Flow-Cut Identity**: The value of any flow `f` equals its net flow across any `s-t` cut `K`. -/
theorem Flow.flowValue_eq_netFlowAcross {N : FlowNetwork V C}
    (f : Flow N) (K : Cut V N.s N.t) :
    f.flowValue = f.netFlowAcross K := by
  have hsum : ∑ u ∈ K.S, ∑ v : V, f.val u v = f.flowValue := by
    rw [← Finset.add_sum_erase _ _ K.source_mem]
    have hrest : ∑ u ∈ K.S.erase N.s, ∑ v : V, f.val u v = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hus : u ≠ N.s := (Finset.mem_erase.mp hu).1
      have huS : u ∈ K.S := (Finset.mem_erase.mp hu).2
      have hut : u ≠ N.t := fun h => K.sink_not_mem (h ▸ huS)
      exact f.conserve u hus hut
    rw [hrest, add_zero]
    rfl
  have hsplit : ∑ u ∈ K.S, ∑ v : V, f.val u v =
      (∑ u ∈ K.S, ∑ v ∈ K.S, f.val u v) + (∑ u ∈ K.S, ∑ v ∈ K.Sᶜ, f.val u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_add_sum_compl K.S (fun v => f.val u v)).symm
  rw [← hsum, hsplit, f.sum_self_block_eq_zero K.S, zero_add]
  rfl

/-- **Weak Duality**: For any flow `f` and any `s-t` cut `K`, `f.flowValue ≤ N.cutCapacity K`. -/
theorem Flow.flowValue_le_cutCapacity {N : FlowNetwork V C}
    (f : Flow N) (K : Cut V N.s N.t) :
    f.flowValue ≤ N.cutCapacity K := by
  rw [f.flowValue_eq_netFlowAcross K]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => f.cap_le u v

/-- A flow `f` is a maximum flow if no feasible flow has strictly larger value. -/
def Flow.IsMaxFlow {N : FlowNetwork V C} (f : Flow N) : Prop :=
  ∀ f' : Flow N, f'.flowValue ≤ f.flowValue

/-- An `s-t` cut `K` is a minimum cut if no `s-t` cut has strictly smaller capacity. -/
def Cut.IsMinCut (N : FlowNetwork V C) (K : Cut V N.s N.t) : Prop :=
  ∀ K' : Cut V N.s N.t, N.cutCapacity K ≤ N.cutCapacity K'

/-- Optimality certificate: if `f.flowValue = N.cutCapacity K`, then `f` is a maximum flow. -/
theorem Flow.isMaxFlow_of_eq_cutCapacity {N : FlowNetwork V C}
    (f : Flow N) (K : Cut V N.s N.t) (h : f.flowValue = N.cutCapacity K) :
    f.IsMaxFlow := fun f' => by
  rw [h]
  exact f'.flowValue_le_cutCapacity K

/-- Optimality certificate: if `f.flowValue = N.cutCapacity K`, then `K` is a minimum cut. -/
theorem Cut.isMinCut_of_eq_flowValue {N : FlowNetwork V C}
    (f : Flow N) (K : Cut V N.s N.t) (h : f.flowValue = N.cutCapacity K) :
    K.IsMinCut N := fun K' => by
  rw [← h]
  exact f.flowValue_le_cutCapacity K'

end CutsAndDuality

end BasicProperties

end NetworkFlow
