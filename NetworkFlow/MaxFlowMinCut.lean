import NetworkFlow.Residual
import Mathlib.Logic.Relation
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# The Max-Flow Min-Cut Theorem (3-Way Equivalence)

This file proves the 3-way Max-Flow Min-Cut equivalence over any
`LinearOrderedAddCommGroup C` and finite vertex type `V`:
For any feasible flow `f : Flow N`, the following are equivalent:
1. `f.IsMaxFlow` (`f` maximizes `flowValue` over all flows on `N`),
2. `IsEmpty (AugPath N f)` (the residual graph admits no `s-t` augmenting path),
3. `∃ K : Cut V N.s N.t, f.flowValue = N.cutCapacity K` (specifically witnessed by the
   residual-reachable cut `reachableCut`).
-/

namespace NetworkFlow

open Finset

section LoopErasure

variable {V : Type*} [DecidableEq V]

/-- Suffix of `l` starting at the first occurrence of `x` (or `[]` if `x ∉ l`). -/
def suffixFrom (x : V) : List V → List V
  | [] => []
  | y :: ys => if y = x then y :: ys else suffixFrom x ys

lemma suffixFrom_head? {x : V} {l : List V} (hx : x ∈ l) :
    (suffixFrom x l).head? = some x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    unfold suffixFrom
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      have hx' : x ∈ ys := by
        rw [List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hyx)
      exact ih hx'

lemma suffixFrom_getLast? {x : V} {l : List V} (hx : x ∈ l) :
    (suffixFrom x l).getLast? = l.getLast? := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    unfold suffixFrom
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ↓reduceIte]
      have hx' : x ∈ ys := by
        rw [List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hyx)
      have hys_ne : ys ≠ [] := List.ne_nil_of_mem hx'
      rw [ih hx']
      cases ys with
      | nil => exact absurd rfl hys_ne
      | cons z zs => rfl

lemma suffixFrom_nodup {x : V} {l : List V} (hnd : l.Nodup) :
    (suffixFrom x l).Nodup := by
  induction l with
  | nil => simp [suffixFrom]
  | cons y ys ih =>
    unfold suffixFrom
    split_ifs
    · exact hnd
    · exact ih (List.nodup_cons.mp hnd).2

lemma suffixFrom_pathEdges_subset {x : V} {l : List V} {e : V × V}
    (he : e ∈ pathEdges (suffixFrom x l)) : e ∈ pathEdges l := by
  induction l with
  | nil => simp [suffixFrom, pathEdges] at he
  | cons y ys ih =>
    unfold suffixFrom at he
    split_ifs at he with hyx
    · exact he
    · cases ys with
      | nil => simp [suffixFrom, pathEdges] at he
      | cons z zs =>
        exact List.mem_cons_of_mem _ (ih he)

/-- Computable loop erasure: removes all repeated vertices from a walk while preserving
its start vertex, end vertex, and subset of directed edges. -/
def eraseLoops : List V → List V
  | [] => []
  | x :: xs =>
    let ys := eraseLoops xs
    if x ∈ ys then suffixFrom x ys else x :: ys

lemma eraseLoops_nodup (l : List V) : (eraseLoops l).Nodup := by
  induction l with
  | nil => simp [eraseLoops]
  | cons x xs ih =>
    dsimp only [eraseLoops]
    split_ifs with hx
    · exact suffixFrom_nodup ih
    · exact List.nodup_cons.mpr ⟨hx, ih⟩

lemma eraseLoops_head? (l : List V) : (eraseLoops l).head? = l.head? := by
  induction l with
  | nil => rfl
  | cons x xs _ =>
    dsimp only [eraseLoops]
    split_ifs with hx
    · exact suffixFrom_head? hx
    · rfl

lemma eraseLoops_getLast? (l : List V) : (eraseLoops l).getLast? = l.getLast? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [eraseLoops]
    split_ifs with hx
    · rw [suffixFrom_getLast? hx, ih]
      cases xs with
      | nil => simp [eraseLoops] at hx
      | cons y ys => rfl
    · cases xs with
      | nil => rfl
      | cons y ys =>
        have hne : eraseLoops (y :: ys) ≠ [] := by
          intro h
          have hh := eraseLoops_head? (y :: ys)
          rw [h] at hh
          simp at hh
        cases heq : eraseLoops (y :: ys) with
        | nil => exact absurd heq hne
        | cons z zs =>
          rw [heq] at ih
          simpa [List.getLast?_cons_cons] using ih

lemma eraseLoops_pathEdges_subset {l : List V} {e : V × V}
    (he : e ∈ pathEdges (eraseLoops l)) : e ∈ pathEdges l := by
  induction l with
  | nil => simp [eraseLoops, pathEdges] at he
  | cons x xs ih =>
    dsimp only [eraseLoops] at he
    split_ifs at he with hx
    · have h1 := suffixFrom_pathEdges_subset he
      cases xs with
      | nil => simp [eraseLoops] at hx
      | cons y ys => exact List.mem_cons_of_mem _ (ih h1)
    · cases xs with
      | nil => simp [eraseLoops, pathEdges] at he
      | cons y ys =>
        have hhead := eraseLoops_head? (y :: ys)
        cases heq : eraseLoops (y :: ys) with
        | nil => rw [heq] at hhead; simp at hhead
        | cons z zs =>
          rw [heq] at hhead he
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [pathEdges, List.mem_cons] at he ⊢
          rcases he with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (ih (heq ▸ hmem))

end LoopErasure

section Reachability

variable {V : Type*}

/-- Any `ReflTransGen R a b` witness produces a vertex walk list from `a` to `b`. -/
lemma exists_walk_of_reflTransGen {R : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen R a b) :
    ∃ l : List V, l.head? = some a ∧ l.getLast? = some b ∧ ∀ e ∈ pathEdges l, R e.1 e.2 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[b], rfl, rfl, fun _ he => by simp [pathEdges] at he⟩
  | head hab _ ih =>
    rcases ih with ⟨l, hhead, hlast, hedges⟩
    cases l with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨_ :: x :: xs, rfl, by simpa using hlast, ?_⟩
      intro e he
      simp only [pathEdges, List.mem_cons] at he
      rcases he with rfl | hmem
      · exact hab
      · exact hedges e hmem

/-- Any walk list from `a` to `b` whose edges satisfy `R` witnesses `ReflTransGen R a b`. -/
lemma reflTransGen_of_walk {R : V → V → Prop} {l : List V} {a b : V}
    (hhead : l.head? = some a) (hlast : l.getLast? = some b)
    (hedges : ∀ e ∈ pathEdges l, R e.1 e.2) :
    Relation.ReflTransGen R a b := by
  induction l generalizing a with
  | nil => simp at hhead
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact Relation.ReflTransGen.refl
    | cons y ys =>
      have hxy : R x y := hedges (x, y) (List.mem_cons_self _ _)
      have htail : Relation.ReflTransGen R y b :=
        ih rfl (by simpa using hlast) fun e he => hedges e (List.mem_cons_of_mem _ he)
      exact Relation.ReflTransGen.head hxy htail

end Reachability

section MaxFlowMinCut

variable {V C : Type*} [Fintype V] [DecidableEq V] [LinearOrderedAddCommGroup C]

/-- Reachability from the source `N.s` in the residual graph of flow `f`. -/
def FlowNetwork.ResidualReachable (N : FlowNetwork V C) (f : Flow N) (v : V) : Prop :=
  Relation.ReflTransGen (N.ResidualAdj f) N.s v

/-- Existence of a simple `s-t` augmenting path is equivalent to residual reachability of `N.t`. -/
theorem nonempty_augPath_iff_reachable {N : FlowNetwork V C} (f : Flow N) :
    Nonempty (AugPath N f) ↔ N.ResidualReachable f N.t := by
  constructor
  · rintro ⟨P⟩
    exact reflTransGen_of_walk P.head_eq P.last_eq P.edges_pos
  · intro hreach
    rcases exists_walk_of_reflTransGen hreach with ⟨l, hhead, hlast, hedges⟩
    refine ⟨⟨eraseLoops l, eraseLoops_nodup l, ?_, ?_, ?_⟩⟩
    · rw [eraseLoops_head?, hhead]
    · rw [eraseLoops_getLast?, hlast]
    · intro e he
      exact hedges e (eraseLoops_pathEdges_subset he)

/-- The canonical residual-reachable `s-t` cut when `N.t` is not reachable from `N.s`
in the residual graph of `f`. -/
noncomputable def Flow.reachableCut {N : FlowNetwork V C} (f : Flow N)
    (hnot : ¬ N.ResidualReachable f N.t) : Cut V N.s N.t := by
  classical
  exact
    { S := Finset.univ.filter (fun v => N.ResidualReachable f v)
      source_mem := by
        simp [FlowNetwork.ResidualReachable, Relation.ReflTransGen.refl]
      sink_not_mem := by
        simp [hnot] }

/-- When `N.t` is not reachable in the residual graph of `f`, every edge crossing
`f.reachableCut` is saturated (`f.val u v = N.cap u v`), so
`f.flowValue = N.cutCapacity (f.reachableCut hnot)`. -/
theorem Flow.flowValue_eq_reachableCutCapacity {N : FlowNetwork V C} (f : Flow N)
    (hnot : ¬ N.ResidualReachable f N.t) :
    f.flowValue = N.cutCapacity (f.reachableCut hnot) := by
  rw [f.flowValue_eq_netFlowAcross (f.reachableCut hnot)]
  simp only [Flow.netFlowAcross, FlowNetwork.cutCapacity]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have hu_reach : N.ResidualReachable f u := by
    classical
    simpa [Flow.reachableCut] using hu
  have hv_not : ¬ N.ResidualReachable f v := by
    classical
    simpa [Flow.reachableCut] using hv
  have hnot_adj : ¬ N.ResidualAdj f u v := fun hadj =>
    hv_not (Relation.ReflTransGen.tail hu_reach hadj)
  have hle : N.cap u v - f.val u v ≤ 0 := not_lt.mp hnot_adj
  exact le_antisymm (f.cap_le u v) (sub_nonpos.mp hle)

/-- **Max-Flow Min-Cut Theorem (3-Way Equivalence)**:
For any feasible flow `f : Flow N` over a `LinearOrderedAddCommGroup C`,
the following are equivalent:
1. `f.IsMaxFlow` (`f` is a maximum flow),
2. `IsEmpty (AugPath N f)` (no `s-t` augmenting path exists in the residual graph),
3. `∃ K : Cut V N.s N.t, f.flowValue = N.cutCapacity K` (there exists a saturated `s-t` cut). -/
theorem maxFlow_minCut_tfae {N : FlowNetwork V C} (f : Flow N) :
    List.TFAE [
      f.IsMaxFlow,
      IsEmpty (AugPath N f),
      ∃ K : Cut V N.s N.t, f.flowValue = N.cutCapacity K
    ] := by
  tfae_have 1 → 2 := by
    intro hmax
    refine ⟨fun P => ?_⟩
    have hle := hmax (f.augment P)
    rw [f.augment_flowValue P] at hle
    have hpos := P.bottleneck_pos
    exact not_lt.mpr hle (lt_add_of_pos_right f.flowValue hpos)
  tfae_have 2 → 3 := by
    intro hempty
    have hnot : ¬ N.ResidualReachable f N.t := by
      intro hreach
      rcases (nonempty_augPath_iff_reachable f).mpr hreach with ⟨P⟩
      exact hempty.false P
    exact ⟨f.reachableCut hnot, f.flowValue_eq_reachableCutCapacity hnot⟩
  tfae_have 3 → 1 := by
    rintro ⟨K, hK⟩
    exact f.isMaxFlow_of_eq_cutCapacity K hK
  tfae_finish

/-- Equivalence between `f.IsMaxFlow` and having no augmenting path. -/
theorem isMaxFlow_iff_isEmpty_augPath {N : FlowNetwork V C} (f : Flow N) :
    f.IsMaxFlow ↔ IsEmpty (AugPath N f) :=
  (maxFlow_minCut_tfae f).out 0 1

/-- Equivalence between `f.IsMaxFlow` and matching the capacity of some `s-t` cut. -/
theorem isMaxFlow_iff_exists_eq_cutCapacity {N : FlowNetwork V C} (f : Flow N) :
    f.IsMaxFlow ↔ ∃ K : Cut V N.s N.t, f.flowValue = N.cutCapacity K :=
  (maxFlow_minCut_tfae f).out 0 2

end MaxFlowMinCut

end NetworkFlow
