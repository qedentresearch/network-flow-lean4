import NetworkFlow.FordFulkerson
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Menger's Edge-Disjoint Paths Theorem (Directed and Undirected `SimpleGraph`)

This file deduces **Menger's Edge-Disjoint Paths Theorem** directly from unit-capacity
integer Max-Flow Min-Cut (`maxFlow_eq_minCut_int`):
1. **Unit-Capacity Skew-Symmetric Flow Decomposition (`decompose_unit_flow`)**:
   Any integer flow `f` of value `k : ℕ` on a `{0, 1}`-capacitated network decomposes into
   `k` simple `s-t` paths that are pairwise edge-disjoint even under edge reversal (an
   automatic consequence of skew-symmetry!).
2. **Directed Menger's Theorem (`menger_edge_disjoint_directed`)**:
   In any finite directed graph `D : V → V → Prop` with `s ≠ t`, the maximum number of
   pairwise edge-disjoint directed `s-t` paths equals the minimum `s-t` edge-cut size.
3. **Undirected `SimpleGraph` Menger's Theorem (`menger_edge_disjoint_simpleGraph`)**:
   In any finite `SimpleGraph V` with `s ≠ t`, the maximum number of pairwise edge-disjoint
   simple paths (`G.Path s t`, disjoint in `Sym2 V` edges) equals the minimum `s-t`
   edge-cut size.
-/

namespace NetworkFlow

open Finset

section DirectedMenger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unit-capacity integer flow network associated with a directed adjacency relation `D`. -/
def unitNetwork (D : V → V → Prop) [DecidableRel D] (s t : V) (hst : s ≠ t) :
    FlowNetwork V ℤ where
  s := s
  t := t
  hst := hst
  cap u v := if D u v then 1 else 0
  cap_nonneg u v := by dsimp only; split_ifs <;> omega

/-- Number of directed `D`-edges crossing an `s-t` cut `K` from `K.S` to `K.Sᶜ`. -/
def dirEdgeCutSize (D : V → V → Prop) [DecidableRel D] {s t : V} (K : Cut V s t) : ℕ :=
  ∑ u ∈ K.S, ∑ v ∈ K.Sᶜ, if D u v then 1 else 0

lemma unitNetwork_cutCapacity_eq (D : V → V → Prop) [DecidableRel D] {s t : V} (hst : s ≠ t)
    (K : Cut V s t) :
    (unitNetwork D s t hst).cutCapacity K = (dirEdgeCutSize D K : ℤ) := by
  simp only [FlowNetwork.cutCapacity, unitNetwork, dirEdgeCutSize, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- A simple directed `s-t` path in a directed graph `D`. -/
structure DirPath (D : V → V → Prop) (s t : V) where
  /-- The duplicate-free sequence of vertices from `s` to `t`. -/
  verts : List V
  /-- All vertices are distinct. -/
  nodup : verts.Nodup
  /-- Starts at `s`. -/
  head_eq : verts.head? = some s
  /-- Ends at `t`. -/
  last_eq : verts.getLast? = some t
  /-- Every consecutive pair is an edge of `D`. -/
  edges_adj : ∀ e ∈ pathEdges verts, D e.1 e.2

/-- Every simple `s-t` path crosses every `s-t` cut `K` in at least one directed edge. -/
lemma DirPath.exists_crossing_edge {D : V → V → Prop} {s t : V}
    (P : DirPath D s t) (K : Cut V s t) :
    ∃ e ∈ pathEdges P.verts, e.1 ∈ K.S ∧ e.2 ∈ K.Sᶜ := by
  have haux : ∀ (l : List V) (a b : V),
      l.head? = some a → l.getLast? = some b → a ∈ K.S → b ∉ K.S →
      ∃ e ∈ pathEdges l, e.1 ∈ K.S ∧ e.2 ∈ K.Sᶜ := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons x rest ih =>
      intro a b hhead hlast ha hb
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact absurd ha hb
      | cons y tail =>
        by_cases hy : y ∈ K.S
        · rcases ih y b rfl (by simpa using hlast) hy hb with ⟨e, he, h1, h2⟩
          exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
        · exact ⟨(x, y), List.mem_cons_self _ _, ha, Finset.mem_compl.mpr hy⟩
  exact haux P.verts s t P.head_eq P.last_eq K.source_mem K.sink_not_mem

/-- Upper bound: any list of pairwise edge-disjoint directed `s-t` paths has length at most
the size of any `s-t` edge cut `K`. -/
theorem dirPaths_le_cutSize {D : V → V → Prop} [DecidableRel D] {s t : V}
    (Ps : List (DirPath D s t))
    (hdisj : ∀ (i j : Fin Ps.length), i ≠ j →
      ∀ e ∈ pathEdges (Ps[i]).verts, e ∉ pathEdges (Ps[j]).verts)
    (K : Cut V s t) :
    Ps.length ≤ dirEdgeCutSize D K := by
  classical
  let cutEdges : Finset (V × V) :=
    (K.S ×ˢ K.Sᶜ).filter fun e => D e.1 e.2
  have hcard_eq : cutEdges.card = dirEdgeCutSize D K := by
    unfold cutEdges dirEdgeCutSize
    rw [Finset.card_filter, Finset.sum_product]
  have hcross : ∀ i : Fin Ps.length,
      ∃ e ∈ pathEdges (Ps[i]).verts, e.1 ∈ K.S ∧ e.2 ∈ K.Sᶜ := fun i =>
    (Ps[i]).exists_crossing_edge K
  let f : Fin Ps.length → V × V := fun i => Classical.choose (hcross i)
  have hf_mem : ∀ i : Fin Ps.length, f i ∈ pathEdges (Ps[i]).verts := fun i =>
    (Classical.choose_spec (hcross i)).1
  have hf_cut : ∀ i : Fin Ps.length, f i ∈ cutEdges := fun i => by
    have hsp := Classical.choose_spec (hcross i)
    simp only [cutEdges, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hsp.2.1, hsp.2.2⟩, (Ps[i]).edges_adj _ hsp.1⟩
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    exact hdisj i j hne (f i) (hf_mem i) (heq ▸ hf_mem j)
  calc Ps.length
      = (Finset.univ : Finset (Fin Ps.length)).card := by simp
    _ ≤ cutEdges.card :=
        Finset.card_le_card_of_injOn f (fun i _ => hf_cut i) (fun i _ j _ h => hinj h)
    _ = dirEdgeCutSize D K := hcard_eq

/-- **Unit-Capacity Skew-Symmetric Flow Decomposition**:
Any integer flow `f` of value `(k : ℤ)` on `unitNetwork D s t hst` decomposes into `k`
simple directed `s-t` paths using only edges with `f.val u v = 1`, which are pairwise
edge-disjoint even under reversal (`(u, v)` and `(v, u)` cannot appear across distinct paths). -/
theorem decompose_unit_flow {D : V → V → Prop} [DecidableRel D] {s t : V} (hst : s ≠ t)
    (k : ℕ) :
    ∀ f : Flow (unitNetwork D s t hst), f.flowValue = (k : ℤ) →
      ∃ Ps : List (DirPath D s t),
        Ps.length = k ∧
        (∀ P ∈ Ps, ∀ e ∈ pathEdges P.verts, f.val e.1 e.2 = 1) ∧
        (∀ (i j : Fin Ps.length), i ≠ j →
          ∀ e ∈ pathEdges (Ps[i]).verts,
            e ∉ pathEdges (Ps[j]).verts ∧ (e.2, e.1) ∉ pathEdges (Ps[j]).verts) := by
  induction k with
  | zero =>
    intro f _
    exact ⟨[], rfl, fun _ h => by simp at h, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro f hfval
    let N := unitNetwork D s t hst
    let PosAdj : V → V → Prop := fun u v => 0 < f.val u v
    -- First show `t` is reachable from `s` along positive-flow edges.
    have hreach : Relation.ReflTransGen PosAdj s t := by
      classical
      by_contra hnot
      let K : Cut V s t :=
        { S := Finset.univ.filter fun v => Relation.ReflTransGen PosAdj s v
          source_mem := by simp [Relation.ReflTransGen.refl]
          sink_not_mem := by simp [hnot] }
      have hle0 : f.flowValue ≤ 0 := by
        rw [f.flowValue_eq_netFlowAcross K]
        refine Finset.sum_nonpos fun u hu => Finset.sum_nonpos fun v hv => ?_
        have hu_r : Relation.ReflTransGen PosAdj s u := by simpa [K] using hu
        have hv_nr : ¬ Relation.ReflTransGen PosAdj s v := by simpa [K] using hv
        exact not_lt.mp fun hpos => hv_nr (Relation.ReflTransGen.tail hu_r hpos)
      omega
    rcases exists_walk_of_reflTransGen hreach with ⟨l, hhead, hlast, hedges⟩
    let l' := eraseLoops l
    have hnd' : l'.Nodup := eraseLoops_nodup l
    have hhead' : l'.head? = some s := by rw [eraseLoops_head?, hhead]
    have hlast' : l'.getLast? = some t := by rw [eraseLoops_getLast?, hlast]
    have hedges_eq1 : ∀ e ∈ pathEdges l', f.val e.1 e.2 = 1 := by
      intro e he
      have hpos : 0 < f.val e.1 e.2 := hedges e (eraseLoops_pathEdges_subset he)
      have hcap : f.val e.1 e.2 ≤ (if D e.1 e.2 then 1 else 0) := f.cap_le e.1 e.2
      split_ifs at hcap <;> omega
    have hedges_D : ∀ e ∈ pathEdges l', D e.1 e.2 := by
      intro e he
      have h1 := hedges_eq1 e he
      have hcap : f.val e.1 e.2 ≤ (if D e.1 e.2 then 1 else 0) := f.cap_le e.1 e.2
      by_contra hnotD
      simp only [hnotD, ↓reduceIte] at hcap
      omega
    let P : DirPath D s t := ⟨l', hnd', hhead', hlast', hedges_D⟩
    -- Subtract 1 unit of flow along `P`.
    let f' : Flow (unitNetwork D s t hst) :=
      { val := fun u v => f.val u v - pathDelta l' 1 u v
        skew := fun u v => by
          dsimp only
          rw [f.skew u v, pathDelta_skew hnd' 1 u v]
          omega
        cap_le := fun u v => by
          dsimp only
          unfold pathDelta
          by_cases huv : (u, v) ∈ pathEdges l'
          · simp only [huv, ↓reduceIte]
            rw [hedges_eq1 (u, v) huv, sub_self]
            exact (unitNetwork D s t hst).cap_nonneg u v
          · by_cases hvu : (v, u) ∈ pathEdges l'
            · simp only [huv, hvu, ↓reduceIte]
              have hv1 : f.val v u = 1 := hedges_eq1 (v, u) hvu
              have huv_neg : f.val u v = -1 := by rw [f.skew u v, hv1]
              rw [huv_neg]
              have := (unitNetwork D s t hst).cap_nonneg u v
              omega
            · simp only [huv, hvu, ↓reduceIte, sub_zero]
              exact f.cap_le u v
        conserve := fun v hvs hvt => by
          dsimp only
          rw [Finset.sum_sub_distrib, f.conserve v hvs hvt,
            sum_pathDelta hnd' hhead' hlast' (1 : ℤ) v]
          simp only [unitNetwork] at hvs hvt
          simp [hvs, hvt] }
    have hf'val : f'.flowValue = (m : ℤ) := by
      have hsub : f'.flowValue = f.flowValue - 1 := by
        simp only [Flow.flowValue, f', unitNetwork, Finset.sum_sub_distrib]
        rw [sum_pathDelta hnd' hhead' hlast' (1 : ℤ) s]
        simp [hst]
      omega
    rcases ih f' hf'val with ⟨Ps', hlen', hvals', hdisj'⟩
    have hf'eq1_imp : ∀ u v, f'.val u v = 1 →
        f.val u v = 1 ∧ (u, v) ∉ pathEdges l' ∧ (v, u) ∉ pathEdges l' := by
      intro u v h1
      dsimp only [f'] at h1
      unfold pathDelta at h1
      by_cases huv : (u, v) ∈ pathEdges l'
      · simp only [huv, ↓reduceIte] at h1
        rw [hedges_eq1 (u, v) huv] at h1
        omega
      · by_cases hvu : (v, u) ∈ pathEdges l'
        · simp only [huv, hvu, ↓reduceIte] at h1
          have hv1 : f.val v u = 1 := hedges_eq1 (v, u) hvu
          have huv_neg : f.val u v = -1 := by rw [f.skew u v, hv1]
          omega
        · simp only [huv, hvu, ↓reduceIte, sub_zero] at h1
          exact ⟨h1, huv, hvu⟩
    refine ⟨P :: Ps', by simp [hlen'], ?_, ?_⟩
    · intro Q hQ e he
      simp only [List.mem_cons] at hQ
      rcases hQ with rfl | hmem
      · exact hedges_eq1 e he
      · exact (hf'eq1_imp e.1 e.2 (hvals' Q hmem e he)).1
    · intro i j hij e he
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hj_mem : Ps'[j'] ∈ Ps' := List.getElem_mem j'.isLt
          constructor
          · intro hmem
            exact (hf'eq1_imp e.1 e.2 (hvals' _ hj_mem e hmem)).2.1 he
          · intro hmem
            exact (hf'eq1_imp e.2 e.1 (hvals' _ hj_mem (e.2, e.1) hmem)).2.2 he
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hi_mem : Ps'[i'] ∈ Ps' := List.getElem_mem i'.isLt
          have hinfo := hf'eq1_imp e.1 e.2 (hvals' _ hi_mem e he)
          exact ⟨hinfo.2.1, hinfo.2.2⟩
        | succ j' =>
          have hne' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
          exact hdisj' i' j' hne' e he

/-- **Menger's Edge-Disjoint Paths Theorem (Directed Graphs)**:
For any finite directed graph `D : V → V → Prop` with `s ≠ t`, there exists a natural number
`k`, a family of `k` pairwise edge-disjoint simple directed `s-t` paths, and an `s-t` cut `K`
of size `k` (simultaneously certifying both maximality of the paths and minimality of the cut). -/
theorem menger_edge_disjoint_directed (D : V → V → Prop) [DecidableRel D]
    (s t : V) (hst : s ≠ t) :
    ∃ (k : ℕ) (Ps : List (DirPath D s t)) (K : Cut V s t),
      Ps.length = k ∧
      dirEdgeCutSize D K = k ∧
      (∀ (i j : Fin Ps.length), i ≠ j →
        ∀ e ∈ pathEdges (Ps[i]).verts, e ∉ pathEdges (Ps[j]).verts) ∧
      (∀ K' : Cut V s t, k ≤ dirEdgeCutSize D K') := by
  let N := unitNetwork D s t hst
  rcases maxFlow_eq_minCut_int N with ⟨f, K, _, hminK, hval⟩
  let k : ℕ := dirEdgeCutSize D K
  have hfval : f.flowValue = (k : ℤ) := by
    rw [hval, unitNetwork_cutCapacity_eq]
  rcases decompose_unit_flow hst k f hfval with ⟨Ps, hlen, _, hdisj⟩
  refine ⟨k, Ps, K, hlen, rfl, fun i j hij e he => (hdisj i j hij e he).1, ?_⟩
  intro K'
  have hle : N.cutCapacity K ≤ N.cutCapacity K' := hminK K'
  rw [unitNetwork_cutCapacity_eq, unitNetwork_cutCapacity_eq] at hle
  exact Int.ofNat_le.mp hle

end DirectedMenger

section SimpleGraphMenger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convert a vertex list whose consecutive edges satisfy `G.Adj` into a `SimpleGraph.Walk`. -/
def walkOfList (G : SimpleGraph V) :
    (l : List V) → {a b : V} →
    l.head? = some a → l.getLast? = some b →
    (∀ e ∈ pathEdges l, G.Adj e.1 e.2) → G.Walk a b
  | [], _, _, hhead, _, _ => absurd hhead (by simp)
  | [x], a, b, hhead, hlast, _ => by
    have ha : x = a := by simpa using hhead
    have hb : x = b := by simpa using hlast
    subst ha; subst hb
    exact SimpleGraph.Walk.nil
  | x :: y :: rest, a, b, hhead, hlast, hedges => by
    have ha : x = a := by simpa using hhead
    subst ha
    have hxy : G.Adj x y := hedges (x, y) (List.mem_cons_self _ _)
    have htail := walkOfList G (y :: rest) rfl (by simpa using hlast)
      (fun e he => hedges e (List.mem_cons_of_mem _ he))
    exact SimpleGraph.Walk.cons hxy htail

omit [Fintype V] [DecidableEq V] in
lemma walkOfList_support (G : SimpleGraph V) :
    ∀ (l : List V) {a b : V}
      (hhead : l.head? = some a) (hlast : l.getLast? = some b)
      (hedges : ∀ e ∈ pathEdges l, G.Adj e.1 e.2),
      (walkOfList G l hhead hlast hedges).support = l
  | [], _, _, hhead, _, _ => absurd hhead (by simp)
  | [x], a, b, hhead, hlast, _ => by
    have ha : x = a := by simpa using hhead
    have hb : x = b := by simpa using hlast
    subst ha; subst hb
    rfl
  | x :: y :: rest, a, b, hhead, hlast, hedges => by
    have ha : x = a := by simpa using hhead
    subst ha
    simp only [walkOfList, SimpleGraph.Walk.support_cons]
    congr 1
    exact walkOfList_support G (y :: rest) rfl (by simpa using hlast) _

omit [Fintype V] [DecidableEq V] in
lemma walkOfList_edges (G : SimpleGraph V) :
    ∀ (l : List V) {a b : V}
      (hhead : l.head? = some a) (hlast : l.getLast? = some b)
      (hedges : ∀ e ∈ pathEdges l, G.Adj e.1 e.2),
      (walkOfList G l hhead hlast hedges).edges =
        (pathEdges l).map (fun e => s(e.1, e.2))
  | [], _, _, hhead, _, _ => absurd hhead (by simp)
  | [x], a, b, hhead, hlast, _ => by
    have ha : x = a := by simpa using hhead
    have hb : x = b := by simpa using hlast
    subst ha; subst hb
    rfl
  | x :: y :: rest, a, b, hhead, hlast, hedges => by
    have ha : x = a := by simpa using hhead
    subst ha
    simp only [walkOfList, SimpleGraph.Walk.edges_cons, pathEdges, List.map_cons]
    congr 1
    exact walkOfList_edges G (y :: rest) rfl (by simpa using hlast) _

/-- Convert a `DirPath G.Adj s t` into a `SimpleGraph.Path G s t`. -/
def DirPath.toSimpleGraphPath {G : SimpleGraph V} {s t : V} (P : DirPath G.Adj s t) :
    G.Path s t :=
  ⟨walkOfList G P.verts P.head_eq P.last_eq P.edges_adj, by
    rw [SimpleGraph.Walk.isPath_def, walkOfList_support]
    exact P.nodup⟩

/-- **Menger's Edge-Disjoint Paths Theorem (Undirected `SimpleGraph`)**:
For any finite simple graph `G : SimpleGraph V` with `s ≠ t`, there exists `k : ℕ`,
a family of `k` simple paths `Ps : List (G.Path s t)` whose undirected edge sets
(`Sym2 V`) are pairwise disjoint, and an `s-t` cut `K` whose cut-edge count equals `k`
(and is minimal among all `s-t` cuts). -/
theorem menger_edge_disjoint_simpleGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (hst : s ≠ t) :
    ∃ (k : ℕ) (Ps : List (G.Path s t)) (K : Cut V s t),
      Ps.length = k ∧
      dirEdgeCutSize G.Adj K = k ∧
      (∀ (i j : Fin Ps.length), i ≠ j →
        List.Disjoint (Ps[i]).1.edges (Ps[j]).1.edges) ∧
      (∀ K' : Cut V s t, k ≤ dirEdgeCutSize G.Adj K') := by
  let N := unitNetwork G.Adj s t hst
  rcases maxFlow_eq_minCut_int N with ⟨f, K, _, hminK, hval⟩
  let k : ℕ := dirEdgeCutSize G.Adj K
  have hfval : f.flowValue = (k : ℤ) := by
    rw [hval, unitNetwork_cutCapacity_eq]
  rcases decompose_unit_flow hst k f hfval with ⟨DPs, hlen, _, hdisj⟩
  let Ps : List (G.Path s t) := DPs.map DirPath.toSimpleGraphPath
  refine ⟨k, Ps, K, by simp [Ps, hlen], rfl, ?_, ?_⟩
  · intro i j hij e hei hej
    have hi : i.val < DPs.length := by simpa [Ps] using i.isLt
    have hj : j.val < DPs.length := by simpa [Ps] using j.isLt
    have hne : (⟨i.val, hi⟩ : Fin DPs.length) ≠ ⟨j.val, hj⟩ := by
      intro h
      apply hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have hei' : e ∈ (pathEdges (DPs[i.val]'hi).verts).map (fun p => s(p.1, p.2)) := by
      simpa [Ps, DirPath.toSimpleGraphPath, walkOfList_edges] using hei
    have hej' : e ∈ (pathEdges (DPs[j.val]'hj).verts).map (fun p => s(p.1, p.2)) := by
      simpa [Ps, DirPath.toSimpleGraphPath, walkOfList_edges] using hej
    rcases List.mem_map.mp hei' with ⟨⟨u₁, v₁⟩, hmem1, rfl⟩
    rcases List.mem_map.mp hej' with ⟨⟨u₂, v₂⟩, hmem2, heq⟩
    have hsym := Sym2.eq_iff.mp heq
    have hd := hdisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne (u₁, v₁) hmem1
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.1 hmem2
    · exact hd.2 hmem2
  · intro K'
    have hle : N.cutCapacity K ≤ N.cutCapacity K' := hminK K'
    rw [unitNetwork_cutCapacity_eq, unitNetwork_cutCapacity_eq] at hle
    exact Int.ofNat_le.mp hle

end SimpleGraphMenger

end NetworkFlow
