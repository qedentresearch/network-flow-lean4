import NetworkFlow.Basic

/-!
# Residual Graph, Augmenting Paths, and Flow Augmentation

This file defines residual capacities `residualCap`, residual adjacency `ResidualAdj`,
simple augmenting paths `AugPath`, bottleneck capacities `bottleneck`, and flow
augmentation `Flow.augment`. It proves:
- Exact flow conservation and skew-symmetry of `f.augment P`.
- `augment_flowValue`: `(f.augment P).flowValue = f.flowValue + P.bottleneck`.
- `augment_residualAdj_of_not`: any newly appearing residual edge `(u, v)` has
  its reverse `(v, u)` on `P`.
- `augment_exists_saturated`: at least one edge on `P` becomes saturated (critical).
-/

namespace NetworkFlow

open Finset

/-- The list of consecutive directed edges `(u, v)` along a vertex list. -/
def pathEdges {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: pathEdges (v :: rest)

lemma mem_pathEdges_fst {V : Type*} {l : List V} {u v : V}
    (h : (u, v) ∈ pathEdges l) : u ∈ l := by
  induction l with
  | nil => simp [pathEdges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at h
    | cons b rest =>
      simp only [pathEdges, List.mem_cons] at h
      rcases h with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (ih hmem)

lemma mem_pathEdges_snd {V : Type*} {l : List V} {u v : V}
    (h : (u, v) ∈ pathEdges l) : v ∈ l := by
  induction l with
  | nil => simp [pathEdges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at h
    | cons b rest =>
      simp only [pathEdges, List.mem_cons] at h
      rcases h with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      · exact List.mem_cons_of_mem _ (ih hmem)

/-- In a duplicate-free vertex list, an edge `(u, v)` and its reverse `(v, u)` cannot both appear. -/
lemma pathEdges_nodup_antisymm {V : Type*} {l : List V} (hnd : l.Nodup) {u v : V}
    (huv : (u, v) ∈ pathEdges l) : (v, u) ∉ pathEdges l := by
  induction l with
  | nil => simp [pathEdges] at huv
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at huv
    | cons b rest =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_not_mem, hnd_t⟩
      rw [pathEdges, List.mem_cons] at huv ⊢
      rintro (hvu_eq | hvu_mem)
      · rcases huv with huv_eq | huv_mem
        · rcases Prod.mk.inj huv_eq with ⟨rfl, rfl⟩
          have hab : u = v := (Prod.mk.inj hvu_eq).1.symm
          exact ha_not_mem (hab ▸ List.mem_cons_self _ _)
        · rcases Prod.mk.inj hvu_eq with ⟨rfl, rfl⟩
          exact ha_not_mem (mem_pathEdges_snd huv_mem)
      · rcases huv with huv_eq | huv_mem
        · rcases Prod.mk.inj huv_eq with ⟨rfl, rfl⟩
          exact ha_not_mem (mem_pathEdges_snd hvu_mem)
        · exact ih hnd_t huv_mem hvu_mem

/-- In a duplicate-free vertex list, `(u, v)` is never a self-loop. -/
lemma pathEdges_nodup_ne {V : Type*} {l : List V} (hnd : l.Nodup) {u v : V}
    (huv : (u, v) ∈ pathEdges l) : u ≠ v := by
  intro heq
  subst heq
  exact pathEdges_nodup_antisymm hnd huv huv

/-- If `l` has distinct head and last elements, `pathEdges l` is nonempty. -/
lemma pathEdges_ne_nil_of_head_ne_last {V : Type*} {l : List V} {s t : V}
    (hhead : l.head? = some s) (hlast : l.getLast? = some t) (hst : s ≠ t) :
    pathEdges l ≠ [] := by
  cases l with
  | nil => simp at hhead
  | cons a rest =>
    cases rest with
    | nil =>
      simp at hhead hlast
      exact absurd (hhead.symm.trans hlast) hst
    | cons b tail =>
      simp [pathEdges]

section ResidualNetwork

variable {V C : Type*} [Fintype V] [LinearOrderedAddCommGroup C]

/-- The residual capacity of directed pair `(u, v)` under flow `f`: `N.cap u v - f.val u v`. -/
def FlowNetwork.residualCap (N : FlowNetwork V C) (f : Flow N) (u v : V) : C :=
  N.cap u v - f.val u v

/-- Residual capacity is always non-negative. -/
lemma FlowNetwork.residualCap_nonneg (N : FlowNetwork V C) (f : Flow N) (u v : V) :
    0 ≤ N.residualCap f u v :=
  sub_nonneg.mpr (f.cap_le u v)

/-- Residual adjacency predicate: there is a residual edge from `u` to `v` iff
`0 < N.residualCap f u v`. -/
def FlowNetwork.ResidualAdj (N : FlowNetwork V C) (f : Flow N) (u v : V) : Prop :=
  0 < N.residualCap f u v

instance FlowNetwork.instDecidableResidualAdj (N : FlowNetwork V C) (f : Flow N) (u v : V) :
    Decidable (N.ResidualAdj f u v) :=
  inferInstanceAs (Decidable (0 < N.residualCap f u v))

/-- A simple `s-t` augmenting path in the residual graph of flow `f`. -/
structure AugPath (N : FlowNetwork V C) (f : Flow N) where
  /-- The sequence of distinct vertices from `N.s` to `N.t`. -/
  verts : List V
  /-- All vertices on the path are distinct (simple path). -/
  nodup : verts.Nodup
  /-- The path starts at the source `N.s`. -/
  head_eq : verts.head? = some N.s
  /-- The path ends at the sink `N.t`. -/
  last_eq : verts.getLast? = some N.t
  /-- Every consecutive directed edge has strictly positive residual capacity. -/
  edges_pos : ∀ e ∈ pathEdges verts, N.ResidualAdj f e.1 e.2

/-- Minimum of a function `w` over a nonempty list of elements. -/
def listMin {α C : Type*} [LinearOrder C] (w : α → C) : (l : List α) → l ≠ [] → C
  | [x], _ => w x
  | x :: y :: rest, _ => min (w x) (listMin w (y :: rest) (List.cons_ne_nil _ _))

lemma listMin_le {α C : Type*} [LinearOrder C] (w : α → C) :
    ∀ (l : List α) (hl : l ≠ []) (e : α), e ∈ l → listMin w l hl ≤ w e
  | [x], _, e, he => by
    simp only [List.mem_singleton] at he
    subst he
    exact le_rfl
  | x :: y :: rest, _, e, he => by
    rw [listMin]
    rw [List.mem_cons] at he
    rcases he with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMin_le w (y :: rest) (List.cons_ne_nil _ _) e hmem)

lemma lt_listMin {α C : Type*} [LinearOrder C] (w : α → C) (c : C) :
    ∀ (l : List α) (hl : l ≠ []), (∀ e ∈ l, c < w e) → c < listMin w l hl
  | [x], _, h => h x (List.mem_singleton_self x)
  | x :: y :: rest, _, h => by
    rw [listMin]
    exact lt_min (h x (List.mem_cons_self _ _))
      (lt_listMin w c (y :: rest) (List.cons_ne_nil _ _) fun e he =>
        h e (List.mem_cons_of_mem _ he))

lemma exists_eq_listMin {α C : Type*} [LinearOrder C] (w : α → C) :
    ∀ (l : List α) (hl : l ≠ []), ∃ e ∈ l, w e = listMin w l hl
  | [x], _ => ⟨x, List.mem_singleton_self x, rfl⟩
  | x :: y :: rest, _ => by
    rw [listMin]
    rcases le_total (w x) (listMin w (y :: rest) (List.cons_ne_nil _ _)) with hle | hle
    · rw [min_eq_left hle]
      exact ⟨x, List.mem_cons_self _ _, rfl⟩
    · rw [min_eq_right hle]
      rcases exists_eq_listMin w (y :: rest) (List.cons_ne_nil _ _) with ⟨e, he, hwe⟩
      exact ⟨e, List.mem_cons_of_mem _ he, hwe⟩

/-- The edge list of an augmenting path is always nonempty. -/
lemma AugPath.edges_ne_nil {N : FlowNetwork V C} {f : Flow N} (P : AugPath N f) :
    pathEdges P.verts ≠ [] :=
  pathEdges_ne_nil_of_head_ne_last P.head_eq P.last_eq N.hst

/-- The bottleneck capacity of an augmenting path `P`: the minimum residual capacity
among its edges. -/
def AugPath.bottleneck {N : FlowNetwork V C} {f : Flow N} (P : AugPath N f) : C :=
  listMin (fun e => N.residualCap f e.1 e.2) (pathEdges P.verts) P.edges_ne_nil

/-- The bottleneck capacity of an augmenting path is strictly positive. -/
lemma AugPath.bottleneck_pos {N : FlowNetwork V C} {f : Flow N} (P : AugPath N f) :
    0 < P.bottleneck :=
  lt_listMin _ 0 (pathEdges P.verts) P.edges_ne_nil P.edges_pos

/-- The bottleneck capacity is at most the residual capacity of every edge on `P`. -/
lemma AugPath.bottleneck_le {N : FlowNetwork V C} {f : Flow N} (P : AugPath N f)
    {e : V × V} (he : e ∈ pathEdges P.verts) :
    P.bottleneck ≤ N.residualCap f e.1 e.2 :=
  listMin_le _ (pathEdges P.verts) P.edges_ne_nil e he

/-- Every augmenting path contains a bottleneck (critical) edge achieving `P.bottleneck`. -/
lemma AugPath.exists_bottleneck_edge {N : FlowNetwork V C} {f : Flow N} (P : AugPath N f) :
    ∃ e ∈ pathEdges P.verts, N.residualCap f e.1 e.2 = P.bottleneck :=
  exists_eq_listMin _ (pathEdges P.verts) P.edges_ne_nil

section Augmentation

variable [DecidableEq V]

/-- Skew-symmetric flow increment along a vertex list `l` by amount `δ`. -/
def pathDelta (l : List V) (δ : C) (u v : V) : C :=
  if (u, v) ∈ pathEdges l then δ
  else if (v, u) ∈ pathEdges l then -δ
  else 0

omit [Fintype V] in
/-- `pathDelta` is skew-symmetric whenever `l` is duplicate-free. -/
lemma pathDelta_skew {l : List V} (hnd : l.Nodup) (δ : C) (u v : V) :
    pathDelta l δ u v = -pathDelta l δ v u := by
  unfold pathDelta
  by_cases huv : (u, v) ∈ pathEdges l
  · have hvu : (v, u) ∉ pathEdges l := pathEdges_nodup_antisymm hnd huv
    simp [huv, hvu]
  · by_cases hvu : (v, u) ∈ pathEdges l
    · simp [huv, hvu]
    · simp [huv, hvu]

/-- Telescoping sum of `pathDelta` out of any vertex `w`: equals `+δ` at the start vertex,
`-δ` at the end vertex, and `0` elsewhere (and `0` if start equals end). -/
lemma sum_pathDelta {l : List V} (hnd : l.Nodup) {a b : V}
    (hhead : l.head? = some a) (hlast : l.getLast? = some b) (δ : C) (w : V) :
    ∑ v : V, pathDelta l δ w v =
      (if w = a then δ else 0) + (if w = b then -δ else 0) := by
  induction l generalizing a with
  | nil => simp at hhead
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [pathDelta, pathEdges, List.not_mem_nil, ↓reduceIte, Finset.sum_const_zero]
      split_ifs <;> simp
    | cons y tail =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hx_not_mem, hnd_rest⟩
      have hlast_rest : (y :: tail).getLast? = some b := by
        simpa using hlast
      have hsplit : ∀ v : V,
          pathDelta (x :: y :: tail) δ w v =
            (if w = x ∧ v = y then δ else if w = y ∧ v = x then -δ else 0) +
            pathDelta (y :: tail) δ w v := by
        intro v
        have hxy_not : (x, y) ∉ pathEdges (y :: tail) := fun h =>
          hx_not_mem (mem_pathEdges_fst h)
        have hyx_not : (y, x) ∉ pathEdges (y :: tail) := fun h =>
          hx_not_mem (mem_pathEdges_snd h)
        have hxy_ne : x ≠ y := fun h => hx_not_mem (h ▸ List.mem_cons_self _ _)
        unfold pathDelta
        simp only [pathEdges, List.mem_cons]
        by_cases h1 : (w, v) = (x, y)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          simp [hxy_not, hyx_not, hxy_ne.symm]
        · by_cases h2 : (v, w) = (x, y)
          · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            simp [hxy_not, hyx_not, hxy_ne.symm]
          · have h1' : ¬(w = x ∧ v = y) := fun ⟨hw, hv⟩ => h1 (Prod.ext hw hv)
            have h2' : ¬(w = y ∧ v = x) := fun ⟨hw, hv⟩ => h2 (Prod.ext hv hw)
            simp [h1, h2, h1', h2']
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih hnd_rest rfl hlast_rest]
      have hedge_sum :
          ∑ v : V, (if w = x ∧ v = y then δ else if w = y ∧ v = x then -δ else 0) =
            (if w = x then δ else 0) + (if w = y then -δ else 0) := by
        have hxy_ne : x ≠ y := fun h => hx_not_mem (h ▸ List.mem_cons_self _ _)
        by_cases hwx : w = x
        · subst hwx
          simp [hxy_ne]
        · by_cases hwy : w = y
          · subst hwy
            simp [hxy_ne.symm]
          · simp [hwx, hwy]
      rw [hedge_sum]
      by_cases hwy : w = y
      · subst hwy; simp [add_assoc]
      · simp [hwy]

/-- Augmenting flow `f` along a simple augmenting path `P` by its bottleneck capacity. -/
def Flow.augment {N : FlowNetwork V C} (f : Flow N) (P : AugPath N f) : Flow N where
  val u v := f.val u v + pathDelta P.verts P.bottleneck u v
  skew u v := by
    dsimp only
    rw [f.skew u v, pathDelta_skew P.nodup P.bottleneck u v, neg_add]
  cap_le u v := by
    unfold pathDelta
    by_cases huv : (u, v) ∈ pathEdges P.verts
    · simp only [huv, ↓reduceIte]
      have hle := P.bottleneck_le huv
      unfold FlowNetwork.residualCap at hle
      exact add_le_of_le_sub_left hle
    · by_cases hvu : (v, u) ∈ pathEdges P.verts
      · simp only [huv, hvu, ↓reduceIte]
        have hpos := P.bottleneck_pos
        have h1 : f.val u v + -P.bottleneck ≤ f.val u v := by
          simpa using add_le_add_left (neg_nonpos.mpr hpos.le) (f.val u v)
        exact h1.trans (f.cap_le u v)
      · simp only [huv, hvu, ↓reduceIte, add_zero]
        exact f.cap_le u v
  conserve v hvs hvt := by
    rw [Finset.sum_add_distrib, f.conserve v hvs hvt, zero_add,
      sum_pathDelta P.nodup P.head_eq P.last_eq P.bottleneck v]
    simp [hvs, hvt]

/-- Augmenting `f` along `P` increases its flow value by exactly `P.bottleneck`. -/
theorem Flow.augment_flowValue {N : FlowNetwork V C} (f : Flow N) (P : AugPath N f) :
    (f.augment P).flowValue = f.flowValue + P.bottleneck := by
  simp only [Flow.flowValue, Flow.augment, Finset.sum_add_distrib]
  rw [sum_pathDelta P.nodup P.head_eq P.last_eq P.bottleneck N.s]
  simp [N.hst]

/-- Residual capacity after augmentation: decreases by `P.bottleneck` on forward edges of `P`,
increases by `P.bottleneck` on reverse edges of `P`, and is unchanged elsewhere. -/
lemma Flow.augment_residualCap {N : FlowNetwork V C} (f : Flow N) (P : AugPath N f) (u v : V) :
    N.residualCap (f.augment P) u v =
      N.residualCap f u v - pathDelta P.verts P.bottleneck u v := by
  simp only [FlowNetwork.residualCap, Flow.augment, sub_add_eq_sub_sub]

/-- **Edmonds–Karp Key Edge Lemma**: If `(u, v)` is not a residual edge in `f`
but becomes a residual edge in `f.augment P`, then the reverse edge `(v, u)`
must belong to `P`. -/
theorem Flow.augment_residualAdj_of_not {N : FlowNetwork V C} (f : Flow N) (P : AugPath N f)
    {u v : V} (hnot : ¬ N.ResidualAdj f u v) (hpos : N.ResidualAdj (f.augment P) u v) :
    (v, u) ∈ pathEdges P.verts := by
  by_contra hvu
  have hle0 : N.residualCap f u v ≤ 0 := not_lt.mp hnot
  have hlt : 0 < N.residualCap (f.augment P) u v := hpos
  rw [f.augment_residualCap P u v] at hlt
  unfold pathDelta at hlt
  by_cases huv : (u, v) ∈ pathEdges P.verts
  · simp only [huv, ↓reduceIte] at hlt
    have hlt2 : P.bottleneck < N.residualCap f u v := sub_pos.mp hlt
    exact not_lt.mpr hle0 (P.bottleneck_pos.trans hlt2)
  · simp only [huv, hvu, ↓reduceIte, sub_zero] at hlt
    exact not_lt.mpr hle0 hlt

/-- After augmenting along `P`, at least one edge `e ∈ pathEdges P.verts` becomes
saturated (its residual capacity drops to `0`, so `¬ N.ResidualAdj (f.augment P) e.1 e.2`). -/
theorem Flow.augment_exists_saturated {N : FlowNetwork V C} (f : Flow N) (P : AugPath N f) :
    ∃ e ∈ pathEdges P.verts, ¬ N.ResidualAdj (f.augment P) e.1 e.2 := by
  rcases P.exists_bottleneck_edge with ⟨e, he, hcap⟩
  refine ⟨e, he, ?_⟩
  simp only [FlowNetwork.ResidualAdj, f.augment_residualCap P e.1 e.2, pathDelta, he, ↓reduceIte,
    hcap, sub_self, lt_self_iff_false, not_false_eq_true]

end Augmentation

end ResidualNetwork

end NetworkFlow
