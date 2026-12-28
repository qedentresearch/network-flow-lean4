import NetworkFlow.MaxFlowMinCut
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Edmonds–Karp Shortest-Augmenting-Path Theorem and `O(|V||E|)` Bound

This file formalizes the Edmonds–Karp analysis over an arbitrary
`LinearOrderedAddCommGroup C` (including `ℤ`, `ℚ`, and `ℝ`):
1. `ReachIn N f k u v` and shortest-path residual distance `N.resDist f u v : ℕ∞`.
2. `AugPath.IsShortest`: shortest augmenting paths and their existence whenever `N.t`
   is residually reachable (`exists_shortest_augPath`).
3. **Edmonds–Karp Distance Monotonicity (`edmondsKarp_dist_mono`)**: augmenting along a
   shortest `s-t` path never decreases `N.resDist f N.s v` for any vertex `v`.
4. **Critical Edge Distance Jump (`critical_edge_dist_jump`)**: between any two steps where
   the same directed edge `(u, v)` is critical (saturated), `resDist · N.s u` increases by
   at least `2`.
5. **Explicit Polynomial Augmentation Bound (`edmondsKarp_augmentation_bound`)**: any trace
   of shortest-path augmentations has length at most `Fintype.card V * N.numEdges`.
6. **General Max-Flow Min-Cut (`maxFlow_eq_minCut`)**: strongly polynomial termination of
   Edmonds–Karp yields Max-Flow Min-Cut for ANY `LinearOrderedAddCommGroup C`.
-/

namespace NetworkFlow

open Finset

section ListHelpers

variable {V : Type*}

lemma pathEdges_length_of_ne_nil {l : List V} (hl : l ≠ []) :
    (pathEdges l).length + 1 = l.length := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x rest ih =>
    cases rest with
    | nil => simp [pathEdges]
    | cons y tail =>
      have h := ih (List.cons_ne_nil y tail)
      simp only [pathEdges, List.length_cons] at h ⊢
      omega

lemma suffixFrom_length_le [DecidableEq V] (x : V) (l : List V) :
    (suffixFrom x l).length ≤ l.length := by
  induction l with
  | nil => simp [suffixFrom]
  | cons y ys ih =>
    unfold suffixFrom
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ _)

lemma eraseLoops_length_le [DecidableEq V] (l : List V) :
    (eraseLoops l).length ≤ l.length := by
  induction l with
  | nil => simp [eraseLoops]
  | cons x xs ih =>
    dsimp only [eraseLoops]
    split_ifs
    · exact (suffixFrom_length_le x (eraseLoops xs)).trans (ih.trans (Nat.le_succ _))
    · exact Nat.succ_le_succ ih

/-- Splitting a vertex list at any consecutive edge `(u, v) ∈ pathEdges l` yields
prefix and suffix walks whose edge counts sum with `1` to `(pathEdges l).length`. -/
lemma split_walk_at_edge {l : List V} {s t u v : V}
    (hhead : l.head? = some s) (hlast : l.getLast? = some t)
    (he : (u, v) ∈ pathEdges l) :
    ∃ (l₁ l₂ : List V),
      l₁.head? = some s ∧ l₁.getLast? = some u ∧
      l₂.head? = some v ∧ l₂.getLast? = some t ∧
      (∀ e ∈ pathEdges l₁, e ∈ pathEdges l) ∧
      (∀ e ∈ pathEdges l₂, e ∈ pathEdges l) ∧
      (pathEdges l₁).length + 1 + (pathEdges l₂).length = (pathEdges l).length := by
  induction l generalizing s with
  | nil => simp [pathEdges] at he
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil => simp [pathEdges] at he
    | cons y tail =>
      simp only [pathEdges, List.mem_cons] at he
      rcases he with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨[u], v :: tail, rfl, rfl, rfl, by simpa using hlast, ?_, ?_, ?_⟩
        · intro e he1; simp [pathEdges] at he1
        · intro e he2; exact List.mem_cons_of_mem _ he2
        · simp [pathEdges, Nat.add_comm]
      · rcases ih rfl (by simpa using hlast) hmem with
          ⟨l₁, l₂, h1h, h1l, h2h, h2l, hs1, hs2, hlen⟩
        cases l₁ with
        | nil => simp at h1h
        | cons z zs =>
          simp only [List.head?_cons, Option.some.injEq] at h1h
          subst h1h
          refine ⟨x :: z :: zs, l₂, rfl, by simpa using h1l, h2h, h2l, ?_, ?_, ?_⟩
          · intro e he1
            simp only [pathEdges, List.mem_cons] at he1 ⊢
            rcases he1 with rfl | h1'
            · exact Or.inl rfl
            · exact Or.inr (hs1 e h1')
          · intro e he2
            exact List.mem_cons_of_mem _ (hs2 e he2)
          · simp only [pathEdges, List.length_cons] at hlen ⊢
            omega

end ListHelpers

section ShortestPaths

variable {V C : Type*} [Fintype V] [DecidableEq V] [LinearOrderedAddCommGroup C]

/-- `ReachIn N f k u v` means `v` is reachable from `u` in exactly `k` residual edges. -/
inductive ReachIn (N : FlowNetwork V C) (f : Flow N) : ℕ → V → V → Prop
  | refl (u : V) : ReachIn N f 0 u u
  | tail {k : ℕ} {u w v : V} :
      ReachIn N f k u w → N.ResidualAdj f w v → ReachIn N f (k + 1) u v

omit [DecidableEq V] in
lemma ReachIn.trans {N : FlowNetwork V C} {f : Flow N} {k₁ k₂ : ℕ} {u w v : V}
    (h1 : ReachIn N f k₁ u w) (h2 : ReachIn N f k₂ w v) :
    ReachIn N f (k₁ + k₂) u v := by
  induction h2 with
  | refl => simpa using h1
  | tail _ hstep ih => exact ReachIn.tail (ih h1) hstep

omit [DecidableEq V] in
lemma ReachIn.head {N : FlowNetwork V C} {f : Flow N} {k : ℕ} {u w v : V}
    (hstep : N.ResidualAdj f u w) (h : ReachIn N f k w v) :
    ReachIn N f (k + 1) u v := by
  have h1 : ReachIn N f 1 u w := ReachIn.tail (ReachIn.refl u) hstep
  simpa [Nat.add_comm] using h1.trans h

omit [DecidableEq V] in
lemma reachIn_of_walk {N : FlowNetwork V C} {f : Flow N} {l : List V} {u v : V}
    (hhead : l.head? = some u) (hlast : l.getLast? = some v)
    (hedges : ∀ e ∈ pathEdges l, N.ResidualAdj f e.1 e.2) :
    ReachIn N f (pathEdges l).length u v := by
  induction l generalizing u with
  | nil => simp at hhead
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ReachIn.refl x
    | cons y tail =>
      have hxy : N.ResidualAdj f x y := hedges (x, y) (List.mem_cons_self _ _)
      have htail : ReachIn N f (pathEdges (y :: tail)).length y v :=
        ih rfl (by simpa using hlast) fun e he => hedges e (List.mem_cons_of_mem _ he)
      simpa [pathEdges] using ReachIn.head hxy htail

omit [DecidableEq V] in
lemma exists_walk_of_reachIn {N : FlowNetwork V C} {f : Flow N} {k : ℕ} {u v : V}
    (h : ReachIn N f k u v) :
    ∃ l : List V, l.head? = some u ∧ l.getLast? = some v ∧
      (pathEdges l).length = k ∧ ∀ e ∈ pathEdges l, N.ResidualAdj f e.1 e.2 := by
  induction h with
  | refl a =>
    exact ⟨[a], rfl, rfl, rfl, fun _ he => by simp [pathEdges] at he⟩
  | @tail k' u' w' v' _ hstep ih =>
    rcases ih with ⟨l, hhead, hlast, hlen, hedges⟩
    refine ⟨l ++ [v'], ?_, ?_, ?_, ?_⟩
    · cases l with
      | nil => simp at hhead
      | cons a rest => simpa using hhead
    · simp
    · have hne : l ≠ [] := by
        intro hnil; rw [hnil] at hhead; simp at hhead
      have h1 := pathEdges_length_of_ne_nil hne
      have h2 := pathEdges_length_of_ne_nil (List.append_ne_nil_of_left_ne_nil hne [v'])
      simp only [List.length_append, List.length_singleton] at h2
      omega
    · have happ : ∀ (xs : List V) (w z : V), xs.getLast? = some w →
          ∀ e ∈ pathEdges (xs ++ [z]), e ∈ pathEdges xs ∨ e = (w, z) := by
        intro xs
        induction xs with
        | nil => intro w z hw; simp at hw
        | cons a rest ihr =>
          intro w z hw e he
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hw
            subst hw
            simp only [List.singleton_append, pathEdges, List.mem_singleton] at he
            exact Or.inr he
          | cons b tail =>
            simp only [List.cons_append, pathEdges, List.mem_cons] at he ⊢
            rcases he with rfl | hmem
            · exact Or.inl (Or.inl rfl)
            · rcases ihr w z (by simpa using hw) e hmem with h1 | h2
              · exact Or.inl (Or.inr h1)
              · exact Or.inr h2
      intro e he
      rcases happ l w' v' hlast e he with h1 | rfl
      · exact hedges e h1
      · exact hstep

omit [DecidableEq V] in
lemma exists_reachIn_iff_reflTransGen {N : FlowNetwork V C} {f : Flow N} {u v : V} :
    (∃ k, ReachIn N f k u v) ↔ Relation.ReflTransGen (N.ResidualAdj f) u v := by
  constructor
  · rintro ⟨k, hk⟩
    rcases exists_walk_of_reachIn hk with ⟨l, hhead, hlast, _, hedges⟩
    exact reflTransGen_of_walk hhead hlast hedges
  · intro h
    rcases exists_walk_of_reflTransGen h with ⟨l, hhead, hlast, hedges⟩
    exact ⟨(pathEdges l).length, reachIn_of_walk hhead hlast hedges⟩

lemma exists_reachIn_lt_card {N : FlowNetwork V C} {f : Flow N} {u v : V}
    (h : ∃ k, ReachIn N f k u v) :
    ∃ k < Fintype.card V, ReachIn N f k u v := by
  rcases h with ⟨k₀, hk₀⟩
  rcases exists_walk_of_reachIn hk₀ with ⟨l, hhead, hlast, _, hedges⟩
  let l' := eraseLoops l
  have hhead' : l'.head? = some u := by rw [eraseLoops_head?, hhead]
  have hlast' : l'.getLast? = some v := by rw [eraseLoops_getLast?, hlast]
  have hne' : l' ≠ [] := by intro hnil; rw [hnil] at hhead'; simp at hhead'
  have hnd' : l'.Nodup := eraseLoops_nodup l
  have hlen_le : l'.length ≤ Fintype.card V := hnd'.length_le_card
  have hedgelen : (pathEdges l').length + 1 = l'.length := pathEdges_length_of_ne_nil hne'
  refine ⟨(pathEdges l').length, by omega, reachIn_of_walk hhead' hlast' ?_⟩
  intro e he
  exact hedges e (eraseLoops_pathEdges_subset he)

/-- Shortest-path distance from `u` to `v` in the residual graph of `f`, valued in `ℕ∞`
(`⊤` if `v` is unreachable from `u`). -/
noncomputable def FlowNetwork.resDist (N : FlowNetwork V C) (f : Flow N) (u v : V) : ℕ∞ := by
  classical
  exact if h : ∃ k, ReachIn N f k u v then (Nat.find h : ℕ∞) else ⊤

omit [DecidableEq V] in
lemma FlowNetwork.resDist_self (N : FlowNetwork V C) (f : Flow N) (u : V) :
    N.resDist f u u = 0 := by
  classical
  have h : ∃ k, ReachIn N f k u u := ⟨0, ReachIn.refl u⟩
  simp only [FlowNetwork.resDist, h, ↓reduceDIte]
  have h0 : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h (ReachIn.refl u))
  simp [h0]

omit [DecidableEq V] in
lemma FlowNetwork.resDist_le_of_reachIn (N : FlowNetwork V C) (f : Flow N) {k : ℕ} {u v : V}
    (hk : ReachIn N f k u v) : N.resDist f u v ≤ k := by
  classical
  have h : ∃ j, ReachIn N f j u v := ⟨k, hk⟩
  simp only [FlowNetwork.resDist, h, ↓reduceDIte]
  exact_mod_cast Nat.find_min' h hk

omit [DecidableEq V] in
lemma FlowNetwork.reachIn_of_resDist_eq_coe (N : FlowNetwork V C) (f : Flow N) {k : ℕ} {u v : V}
    (heq : N.resDist f u v = (k : ℕ∞)) : ReachIn N f k u v := by
  classical
  unfold FlowNetwork.resDist at heq
  split_ifs at heq with h
  · have hk : Nat.find h = k := Nat.cast_injective heq
    rw [← hk]
    exact Nat.find_spec h
  · exact absurd heq (ENat.top_ne_coe k)

omit [DecidableEq V] in
lemma FlowNetwork.resDist_triangle (N : FlowNetwork V C) (f : Flow N) {s u v : V}
    (hadj : N.ResidualAdj f u v) :
    N.resDist f s v ≤ N.resDist f s u + 1 := by
  classical
  unfold FlowNetwork.resDist
  split_ifs with hv hu hu
  · have hstep : ReachIn N f (Nat.find hu + 1) s v :=
      ReachIn.tail (Nat.find_spec hu) hadj
    exact_mod_cast Nat.find_min' hv hstep
  · simp
  · exfalso
    exact hv ⟨Nat.find hu + 1, ReachIn.tail (Nat.find_spec hu) hadj⟩
  · simp

lemma FlowNetwork.resDist_lt_card_of_eq_coe (N : FlowNetwork V C) (f : Flow N) {k : ℕ} {u v : V}
    (heq : N.resDist f u v = (k : ℕ∞)) : k < Fintype.card V := by
  have hreach : ∃ j, ReachIn N f j u v := ⟨k, N.reachIn_of_resDist_eq_coe f heq⟩
  rcases exists_reachIn_lt_card hreach with ⟨j, hj_lt, hj⟩
  have hle : (k : ℕ∞) ≤ j := by
    rw [← heq]
    exact N.resDist_le_of_reachIn f hj
  have hle' : k ≤ j := by exact_mod_cast hle
  omega

omit [DecidableEq V] in
lemma FlowNetwork.exists_pred_of_resDist_eq_succ (N : FlowNetwork V C) (f : Flow N)
    {k : ℕ} {s v : V} (heq : N.resDist f s v = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ u : V, N.resDist f s u = (k : ℕ∞) ∧ N.ResidualAdj f u v := by
  have hreach : ReachIn N f (k + 1) s v := N.reachIn_of_resDist_eq_coe f heq
  cases hreach with
  | tail hsu huv =>
    rename_i u
    have hle : N.resDist f s u ≤ k := N.resDist_le_of_reachIn f hsu
    have htri : N.resDist f s v ≤ N.resDist f s u + 1 := N.resDist_triangle f huv
    rw [heq] at htri
    have hge : (k : ℕ∞) ≤ N.resDist f s u := by
      cases hdu : N.resDist f s u with
      | top => exact le_top
      | coe m =>
        rw [hdu] at htri
        have hm : k + 1 ≤ m + 1 := by exact_mod_cast htri
        exact_mod_cast Nat.le_of_succ_le_succ hm
    exact ⟨u, le_antisymm hle hge, huv⟩

/-- An augmenting path `P` is a shortest augmenting path if its edge length equals
`N.resDist f N.s N.t`. -/
def AugPath.IsShortest {N : FlowNetwork V C} {f : Flow N} (P : AugPath N f) : Prop :=
  ((pathEdges P.verts).length : ℕ∞) = N.resDist f N.s N.t

/-- Whenever `N.t` is residually reachable from `N.s`, there exists a shortest
augmenting path. -/
theorem exists_shortest_augPath {N : FlowNetwork V C} (f : Flow N)
    (hreach : N.ResidualReachable f N.t) :
    ∃ P : AugPath N f, P.IsShortest := by
  classical
  have hex : ∃ k, ReachIn N f k N.s N.t := exists_reachIn_iff_reflTransGen.mpr hreach
  let k := Nat.find hex
  have hk : ReachIn N f k N.s N.t := Nat.find_spec hex
  rcases exists_walk_of_reachIn hk with ⟨l, hhead, hlast, hlen, hedges⟩
  let l' := eraseLoops l
  have hhead' : l'.head? = some N.s := by rw [eraseLoops_head?, hhead]
  have hlast' : l'.getLast? = some N.t := by rw [eraseLoops_getLast?, hlast]
  have hnd' : l'.Nodup := eraseLoops_nodup l
  have hedges' : ∀ e ∈ pathEdges l', N.ResidualAdj f e.1 e.2 := fun e he =>
    hedges e (eraseLoops_pathEdges_subset he)
  let P : AugPath N f := ⟨l', hnd', hhead', hlast', hedges'⟩
  refine ⟨P, ?_⟩
  have hne : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  have hne' : l' ≠ [] := by intro h; rw [h] at hhead'; simp at hhead'
  have h1 := pathEdges_length_of_ne_nil hne
  have h2 := pathEdges_length_of_ne_nil hne'
  have hle_len : (pathEdges l').length ≤ k := by
    have hlen' : l'.length ≤ l.length := eraseLoops_length_le l
    omega
  have hge_len : k ≤ (pathEdges l').length :=
    Nat.find_min' hex (reachIn_of_walk hhead' hlast' hedges')
  have heq_len : (pathEdges l').length = k := le_antisymm hle_len hge_len
  simp only [AugPath.IsShortest, P, FlowNetwork.resDist, hex, ↓reduceDIte, heq_len, k]

/-- Every edge `(u, v)` along a shortest augmenting path advances `resDist` by exactly `1`,
and `resDist f N.s u` is finite and strictly less than `Fintype.card V - 1`. -/
lemma AugPath.IsShortest.edge_dist {N : FlowNetwork V C} {f : Flow N}
    {P : AugPath N f} (hP : P.IsShortest) {u v : V} (he : (u, v) ∈ pathEdges P.verts) :
    ∃ d : ℕ, N.resDist f N.s u = (d : ℕ∞) ∧ N.resDist f N.s v = ((d + 1 : ℕ) : ℕ∞) ∧
      d + 1 < Fintype.card V := by
  rcases split_walk_at_edge P.head_eq P.last_eq he with
    ⟨l₁, l₂, h1h, h1l, h2h, h2l, hs1, hs2, hlen⟩
  have hsu : ReachIn N f (pathEdges l₁).length N.s u :=
    reachIn_of_walk h1h h1l fun e he1 => P.edges_pos e (hs1 e he1)
  have hvt : ReachIn N f (pathEdges l₂).length v N.t :=
    reachIn_of_walk h2h h2l fun e he2 => P.edges_pos e (hs2 e he2)
  have hdu_le : N.resDist f N.s u ≤ (pathEdges l₁).length :=
    N.resDist_le_of_reachIn f hsu
  have hdv_le : N.resDist f N.s v ≤ ((pathEdges l₁).length + 1 : ℕ) := by
    have hsv : ReachIn N f ((pathEdges l₁).length + 1) N.s v :=
      ReachIn.tail hsu (P.edges_pos (u, v) he)
    exact N.resDist_le_of_reachIn f hsv
  have hdu_eq : N.resDist f N.s u = ((pathEdges l₁).length : ℕ∞) := by
    cases hdu : N.resDist f N.s u with
    | top =>
      rw [hdu] at hdu_le
      exact absurd hdu_le (not_le.mpr (ENat.coe_lt_top _))
    | coe a =>
      rw [hdu] at hdu_le
      have ha_le : a ≤ (pathEdges l₁).length := by exact_mod_cast hdu_le
      have hreach_a : ReachIn N f a N.s u := N.reachIn_of_resDist_eq_coe f hdu
      have hreach_t : ReachIn N f (a + 1 + (pathEdges l₂).length) N.s N.t :=
        (ReachIn.tail hreach_a (P.edges_pos (u, v) he)).trans hvt
      have hdt_le : N.resDist f N.s N.t ≤ (a + 1 + (pathEdges l₂).length : ℕ) :=
        N.resDist_le_of_reachIn f hreach_t
      rw [← hP, ← hlen] at hdt_le
      have ha_ge : (pathEdges l₁).length ≤ a := by
        have h' : (pathEdges l₁).length + 1 + (pathEdges l₂).length ≤
            a + 1 + (pathEdges l₂).length := by exact_mod_cast hdt_le
        omega
      have ha_eq : a = (pathEdges l₁).length := le_antisymm ha_le ha_ge
      rw [ha_eq]
  have hdv_eq : N.resDist f N.s v = (((pathEdges l₁).length + 1 : ℕ) : ℕ∞) := by
    cases hdv : N.resDist f N.s v with
    | top =>
      rw [hdv] at hdv_le
      exact absurd hdv_le (not_le.mpr (ENat.coe_lt_top _))
    | coe b =>
      rw [hdv] at hdv_le
      have hb_le : b ≤ (pathEdges l₁).length + 1 := by exact_mod_cast hdv_le
      have hreach_b : ReachIn N f b N.s v := N.reachIn_of_resDist_eq_coe f hdv
      have hreach_t : ReachIn N f (b + (pathEdges l₂).length) N.s N.t :=
        hreach_b.trans hvt
      have hdt_le : N.resDist f N.s N.t ≤ (b + (pathEdges l₂).length : ℕ) :=
        N.resDist_le_of_reachIn f hreach_t
      rw [← hP, ← hlen] at hdt_le
      have hb_ge : (pathEdges l₁).length + 1 ≤ b := by
        have h' : (pathEdges l₁).length + 1 + (pathEdges l₂).length ≤
            b + (pathEdges l₂).length := by exact_mod_cast hdt_le
        omega
      have hb_eq : b = (pathEdges l₁).length + 1 := le_antisymm hb_le hb_ge
      rw [hb_eq]
  exact ⟨(pathEdges l₁).length, hdu_eq, hdv_eq, N.resDist_lt_card_of_eq_coe f hdv_eq⟩

/-- **Edmonds–Karp Distance Monotonicity Theorem**:
Augmenting a flow `f` along a shortest augmenting path `P` never decreases the
shortest-path distance `N.resDist · N.s v` for any vertex `v : V`. -/
theorem edmondsKarp_dist_mono {N : FlowNetwork V C} (f : Flow N)
    (P : AugPath N f) (hP : P.IsShortest) (v : V) :
    N.resDist f N.s v ≤ N.resDist (f.augment P) N.s v := by
  suffices h : ∀ k : ℕ, ∀ w : V,
      N.resDist (f.augment P) N.s w = (k : ℕ∞) → N.resDist f N.s w ≤ k by
    cases hd : N.resDist (f.augment P) N.s v with
    | top => exact le_top
    | coe k => exact h k v hd
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hdw
    cases k with
    | zero =>
      have h0 : ReachIn N (f.augment P) 0 N.s w :=
        N.reachIn_of_resDist_eq_coe (f.augment P) hdw
      cases h0
      rw [N.resDist_self]
      exact le_rfl
    | succ m =>
      rcases N.exists_pred_of_resDist_eq_succ (f.augment P) hdw with ⟨u, hdu, huv'⟩
      have hle_u : N.resDist f N.s u ≤ m := ih m (Nat.lt_succ_self m) u hdu
      by_cases huv : N.ResidualAdj f u w
      · have htri : N.resDist f N.s w ≤ N.resDist f N.s u + 1 := N.resDist_triangle f huv
        have h1 : N.resDist f N.s u + 1 ≤ (m : ℕ∞) + 1 := add_le_add_right hle_u 1
        exact htri.trans (by simpa [Nat.cast_add] using h1)
      · have hrev : (w, u) ∈ pathEdges P.verts :=
          f.augment_residualAdj_of_not P huv huv'
        rcases hP.edge_dist hrev with ⟨d, hdw_f, hdu_f, _⟩
        rw [hdu_f] at hle_u
        have hdm : d + 1 ≤ m := by exact_mod_cast hle_u
        rw [hdw_f]
        exact_mod_cast (by omega : d ≤ m + 1)

end ShortestPaths

section AugmentationBound

variable {V C : Type*} [Fintype V] [DecidableEq V] [LinearOrderedAddCommGroup C]

/-- Active directed edges of `N`: pairs `(u, v)` with strictly positive capacity `0 < N.cap u v`. -/
def FlowNetwork.activeEdges (N : FlowNetwork V C) : Finset (V × V) :=
  Finset.univ.filter fun e => 0 < N.cap e.1 e.2

/-- Number of active directed edges `|E|` of `N`. -/
def FlowNetwork.numEdges (N : FlowNetwork V C) : ℕ :=
  N.activeEdges.card

/-- Support of all possible residual edges: pairs `(u, v)` with `0 < N.cap u v ∨ 0 < N.cap v u`. -/
def FlowNetwork.dirSupportEdges (N : FlowNetwork V C) : Finset (V × V) :=
  Finset.univ.filter fun e => 0 < N.cap e.1 e.2 ∨ 0 < N.cap e.2 e.1

omit [DecidableEq V] in
lemma FlowNetwork.mem_dirSupportEdges_of_residualAdj (N : FlowNetwork V C) (f : Flow N)
    {u v : V} (hadj : N.ResidualAdj f u v) : (u, v) ∈ N.dirSupportEdges := by
  simp only [FlowNetwork.dirSupportEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnot
  push_neg at hnot
  have h1 : N.cap u v = 0 := le_antisymm hnot.1 (N.cap_nonneg u v)
  have h2 : N.cap v u = 0 := le_antisymm hnot.2 (N.cap_nonneg v u)
  have hf1 : f.val u v ≤ 0 := h1 ▸ f.cap_le u v
  have hf2 : -f.val u v ≤ 0 := by
    rw [← f.skew v u]
    exact h2 ▸ f.cap_le v u
  have hf0 : f.val u v = 0 := le_antisymm hf1 (neg_nonpos.mp hf2)
  have hrc : N.residualCap f u v = 0 := by simp [FlowNetwork.residualCap, h1, hf0]
  unfold FlowNetwork.ResidualAdj at hadj
  rw [hrc] at hadj
  exact lt_irrefl (0 : C) hadj

lemma FlowNetwork.dirSupportEdges_card_le (N : FlowNetwork V C) :
    N.dirSupportEdges.card ≤ 2 * N.numEdges := by
  have hsub : N.dirSupportEdges ⊆
      N.activeEdges ∪ N.activeEdges.image Prod.swap := by
    intro e he
    simp only [FlowNetwork.dirSupportEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_union, FlowNetwork.activeEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    rcases he with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨(e.2, e.1), h2, rfl⟩
  calc N.dirSupportEdges.card
      ≤ (N.activeEdges ∪ N.activeEdges.image Prod.swap).card := Finset.card_le_card hsub
    _ ≤ N.activeEdges.card + (N.activeEdges.image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ N.activeEdges.card + N.activeEdges.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * N.numEdges := by simp [FlowNetwork.numEdges, two_mul]

/-- A finite execution trace of `len` Edmonds–Karp shortest-path augmentations on `N`. -/
structure EkTrace (N : FlowNetwork V C) where
  /-- Number of shortest-path augmentations performed. -/
  len : ℕ
  /-- The sequence of flows `flow 0, flow 1, ..., flow len`. -/
  flow : Fin (len + 1) → Flow N
  /-- The shortest augmenting path chosen at each step `i < len`. -/
  path : (i : Fin len) → AugPath N (flow i.castSucc)
  /-- Every chosen augmenting path is a shortest augmenting path. -/
  isShortest : ∀ i : Fin len, (path i).IsShortest
  /-- Each step updates the flow via `Flow.augment`. -/
  step : ∀ i : Fin len, flow i.succ = (flow i.castSucc).augment (path i)

/-- Distance monotonicity across arbitrary steps `i ≤ j` of an Edmonds–Karp trace. -/
lemma EkTrace.dist_mono {N : FlowNetwork V C} (T : EkTrace N) {i j : Fin (T.len + 1)}
    (hij : i ≤ j) (v : V) :
    N.resDist (T.flow i) N.s v ≤ N.resDist (T.flow j) N.s v := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i ≤ j at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hmid : i + d < T.len := by omega
    have h1 : N.resDist (T.flow ⟨i, hi⟩) N.s v ≤ N.resDist (T.flow ⟨i + d, by omega⟩) N.s v :=
      ih (by omega) (by omega)
    have h2 : N.resDist (T.flow ⟨i + d, by omega⟩) N.s v ≤
        N.resDist (T.flow ⟨i + d + 1, hj⟩) N.s v := by
      have hstep := T.step ⟨i + d, hmid⟩
      change T.flow ⟨i + d + 1, hj⟩ =
        (T.flow ⟨i + d, by omega⟩).augment (T.path ⟨i + d, hmid⟩) at hstep
      rw [hstep]
      exact edmondsKarp_dist_mono _ _ (T.isShortest ⟨i + d, hmid⟩) v
    exact h1.trans h2

/-- Helper: if a predicate `P` is false at `a` and true at `b` with `a < b`, then there exists
an index `r` with `a ≤ r < b` where `¬ P r` and `P (r + 1)`. -/
private lemma exists_first_transition {P : ℕ → Prop} {a b : ℕ} (hab : a < b)
    (ha : ¬ P a) (hb : P b) :
    ∃ r, a ≤ r ∧ r < b ∧ ¬ P r ∧ P (r + 1) := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hm : P m
    · by_cases ham : a = m
      · subst ham; exact absurd hm ha
      · rcases ih (by omega) hm with ⟨r, har, hrm, hnr, hr1⟩
        exact ⟨r, har, by omega, hnr, hr1⟩
    · exact ⟨m, by omega, Nat.lt_succ_self m, hm, hb⟩

/-- **Critical Edge Distance Jump Lemma**:
If the same directed edge `(u, v)` is critical (on `T.path` and saturated immediately after)
at step `i` and again on `T.path` at a later step `j > i`, then `resDist · N.s u` increases
by at least `2` between step `i` and step `j`. -/
theorem EkTrace.critical_edge_dist_jump {N : FlowNetwork V C} (T : EkTrace N)
    {i j : Fin T.len} (hij : i < j) {u v : V}
    (hi_mem : (u, v) ∈ pathEdges (T.path i).verts)
    (hi_sat : ¬ N.ResidualAdj (T.flow i.succ) u v)
    (hj_mem : (u, v) ∈ pathEdges (T.path j).verts)
    {di dj : ℕ}
    (hdi : N.resDist (T.flow i.castSucc) N.s u = (di : ℕ∞))
    (hdj : N.resDist (T.flow j.castSucc) N.s u = (dj : ℕ∞)) :
    di + 2 ≤ dj := by
  have hj_adj : N.ResidualAdj (T.flow j.castSucc) u v := (T.path j).edges_pos (u, v) hj_mem
  let Q : ℕ → Prop := fun k =>
    ∃ hk : k < T.len + 1, N.ResidualAdj (T.flow ⟨k, hk⟩) u v
  have hQ_not : ¬ Q (i.val + 1) := by
    rintro ⟨_, hadj⟩
    exact hi_sat hadj
  have hQ_yes : Q j.val := ⟨by omega, hj_adj⟩
  have hij_val : i.val + 1 ≤ j.val := hij
  have hij_lt : i.val + 1 < j.val := by
    rcases Nat.eq_or_lt_of_le hij_val with heq | hlt
    · exfalso
      exact hQ_not (heq ▸ hQ_yes)
    · exact hlt
  rcases exists_first_transition hij_lt hQ_not hQ_yes with ⟨r, hir, hrj, hQr_not, hQr_yes⟩
  have hr_lt : r < T.len := by omega
  let rf : Fin T.len := ⟨r, hr_lt⟩
  have hnot_r : ¬ N.ResidualAdj (T.flow rf.castSucc) u v := fun hadj =>
    hQr_not ⟨by omega, hadj⟩
  have hpos_r1 : N.ResidualAdj (T.flow rf.succ) u v := by
    rcases hQr_yes with ⟨_, hadj⟩
    exact hadj
  rw [T.step rf] at hpos_r1
  have hrev_r : (v, u) ∈ pathEdges (T.path rf).verts :=
    (T.flow rf.castSucc).augment_residualAdj_of_not (T.path rf) hnot_r hpos_r1
  rcases (T.isShortest i).edge_dist hi_mem with ⟨di', hdi', hdv_i, _⟩
  have hdi_eq : di' = di := by
    rw [hdi] at hdi'
    exact Nat.cast_injective hdi'.symm
  rw [hdi_eq] at hdv_i
  rcases (T.isShortest rf).edge_dist hrev_r with ⟨dr, hdv_r, hdu_r, _⟩
  have hm1 : N.resDist (T.flow i.castSucc) N.s v ≤ N.resDist (T.flow rf.castSucc) N.s v :=
    T.dist_mono (show i.castSucc ≤ rf.castSucc by change i.val ≤ r; omega) v
  rw [hdv_i, hdv_r] at hm1
  have h1 : di + 1 ≤ dr := by exact_mod_cast hm1
  have hm2 : N.resDist (T.flow rf.castSucc) N.s u ≤ N.resDist (T.flow j.castSucc) N.s u :=
    T.dist_mono (show rf.castSucc ≤ j.castSucc by change r ≤ j.val; omega) u
  rw [hdu_r, hdj] at hm2
  have h2 : dr + 1 ≤ dj := by exact_mod_cast hm2
  omega

/-- **Edmonds–Karp Polynomial Augmentation Bound (`≤ |V| * |E|`)**:
Every sequence of shortest-path augmentations on a flow network `N` performs at most
`Fintype.card V * N.numEdges` augmentations (in fact at most
`(Fintype.card V / 2) * N.dirSupportEdges.card`). -/
theorem edmondsKarp_augmentation_bound {N : FlowNetwork V C} (T : EkTrace N) :
    T.len ≤ Fintype.card V * N.numEdges := by
  classical
  have hcrit : ∀ i : Fin T.len,
      ∃ e : V × V, e ∈ pathEdges (T.path i).verts ∧ ¬ N.ResidualAdj (T.flow i.succ) e.1 e.2 := by
    intro i
    rw [T.step i]
    exact (T.flow i.castSucc).augment_exists_saturated (T.path i)
  let critEdge : Fin T.len → V × V := fun i => Classical.choose (hcrit i)
  have hcrit_mem : ∀ i : Fin T.len, critEdge i ∈ pathEdges (T.path i).verts := fun i =>
    (Classical.choose_spec (hcrit i)).1
  have hcrit_sat : ∀ i : Fin T.len,
      ¬ N.ResidualAdj (T.flow i.succ) (critEdge i).1 (critEdge i).2 := fun i =>
    (Classical.choose_spec (hcrit i)).2
  have hcrit_supp : ∀ i : Fin T.len, critEdge i ∈ N.dirSupportEdges := fun i =>
    N.mem_dirSupportEdges_of_residualAdj (T.flow i.castSucc)
      ((T.path i).edges_pos _ (hcrit_mem i))
  have hfiber : ∀ e ∈ N.dirSupportEdges,
      (Finset.univ.filter fun i : Fin T.len => critEdge i = e).card ≤ Fintype.card V / 2 := by
    intro e _
    let S := Finset.univ.filter fun i : Fin T.len => critEdge i = e
    have hdist_spec : ∀ i : Fin T.len,
        ∃ d : ℕ, N.resDist (T.flow i.castSucc) N.s (critEdge i).1 = (d : ℕ∞) ∧
          d + 1 < Fintype.card V := by
      intro i
      rcases (T.isShortest i).edge_dist (hcrit_mem i) with ⟨d, hdu, _, hlt⟩
      exact ⟨d, hdu, hlt⟩
    let distU : Fin T.len → ℕ := fun i => Classical.choose (hdist_spec i)
    have hdistU_eq : ∀ i : Fin T.len,
        N.resDist (T.flow i.castSucc) N.s (critEdge i).1 = (distU i : ℕ∞) := fun i =>
      (Classical.choose_spec (hdist_spec i)).1
    have hdistU_lt : ∀ i : Fin T.len, distU i + 1 < Fintype.card V := fun i =>
      (Classical.choose_spec (hdist_spec i)).2
    let fMap : Fin T.len → ℕ := fun i => distU i / 2
    have hmaps : Set.MapsTo fMap (S : Set (Fin T.len)) (Finset.range (Fintype.card V / 2) : Set ℕ) := by
      intro i _
      simp only [Finset.mem_coe, Finset.mem_range, fMap]
      have hlt := hdistU_lt i
      omega
    have hinj : Set.InjOn fMap (S : Set (Fin T.len)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have hjump : distU i + 2 ≤ distU j :=
          T.critical_edge_dist_jump hlt
            (hi ▸ hcrit_mem i) (hi ▸ hcrit_sat i) (hj ▸ hcrit_mem j)
            (hi ▸ hdistU_eq i) (hj ▸ hdistU_eq j)
        simp only [fMap] at heq
        omega
      · rfl
      · exfalso
        have hjump : distU j + 2 ≤ distU i :=
          T.critical_edge_dist_jump hgt
            (hj ▸ hcrit_mem j) (hj ▸ hcrit_sat j) (hi ▸ hcrit_mem i)
            (hj ▸ hdistU_eq j) (hi ▸ hdistU_eq i)
        simp only [fMap] at heq
        omega
    calc S.card
        ≤ (Finset.range (Fintype.card V / 2)).card := Finset.card_le_card_of_injOn fMap hmaps hinj
      _ = Fintype.card V / 2 := Finset.card_range _
  have hsum : T.len = ∑ e ∈ N.dirSupportEdges,
      (Finset.univ.filter fun i : Fin T.len => critEdge i = e).card := by
    rw [← Finset.card_biUnion]
    · have hunion : N.dirSupportEdges.biUnion
          (fun e => Finset.univ.filter fun i : Fin T.len => critEdge i = e) = Finset.univ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨critEdge i, hcrit_supp i, rfl⟩
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro e₁ _ e₂ _ hne
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  calc T.len
      = ∑ e ∈ N.dirSupportEdges,
          (Finset.univ.filter fun i : Fin T.len => critEdge i = e).card := hsum
    _ ≤ ∑ _e ∈ N.dirSupportEdges, (Fintype.card V / 2) := Finset.sum_le_sum hfiber
    _ = N.dirSupportEdges.card * (Fintype.card V / 2) := by simp
    _ ≤ (2 * N.numEdges) * (Fintype.card V / 2) :=
        Nat.mul_le_mul_right _ N.dirSupportEdges_card_le
    _ = N.numEdges * (2 * (Fintype.card V / 2)) := by
        rw [Nat.mul_comm 2 N.numEdges, Nat.mul_assoc]
    _ ≤ N.numEdges * Fintype.card V := Nat.mul_le_mul_left _ (Nat.mul_div_le _ 2)
    _ = Fintype.card V * N.numEdges := Nat.mul_comm _ _

/-- Transport an `AugPath` across a flow equality. -/
def AugPath.transport {N : FlowNetwork V C} {f₁ f₂ : Flow N}
    (h : f₁ = f₂) (P : AugPath N f₁) : AugPath N f₂ :=
  h ▸ P

omit [DecidableEq V] in
lemma AugPath.transport_isShortest {N : FlowNetwork V C} {f₁ f₂ : Flow N}
    (h : f₁ = f₂) (P : AugPath N f₁) :
    (P.transport h).IsShortest ↔ P.IsShortest := by
  subst h; rfl

lemma Flow.augment_transport {N : FlowNetwork V C} {f₁ f₂ : Flow N}
    (h : f₁ = f₂) (P : AugPath N f₁) :
    f₂.augment (P.transport h) = f₁.augment P := by
  subst h; rfl

/-- Helper sequence of flows obtained by appending `fNew` to `T.flow`. -/
def EkTrace.snocFlow {N : FlowNetwork V C} (T : EkTrace N) (fNew : Flow N) :
    Fin (T.len + 2) → Flow N :=
  fun i => if h : i.val ≤ T.len then T.flow ⟨i.val, by omega⟩ else fNew

lemma EkTrace.snocFlow_castSucc_lt {N : FlowNetwork V C} (T : EkTrace N) (fNew : Flow N)
    {i : Fin (T.len + 1)} (h : i.val < T.len) :
    T.snocFlow fNew i.castSucc = T.flow (⟨i.val, h⟩ : Fin T.len).castSucc := by
  simp [EkTrace.snocFlow, show i.val ≤ T.len by omega]

lemma EkTrace.snocFlow_castSucc_eq {N : FlowNetwork V C} (T : EkTrace N) (fNew : Flow N)
    {i : Fin (T.len + 1)} (h : ¬ i.val < T.len) :
    T.snocFlow fNew i.castSucc = T.flow (Fin.last T.len) := by
  have hi : i.val = T.len := by omega
  simp [EkTrace.snocFlow, hi, Fin.last]

lemma EkTrace.snocFlow_succ_lt {N : FlowNetwork V C} (T : EkTrace N) (fNew : Flow N)
    {i : Fin (T.len + 1)} (h : i.val < T.len) :
    T.snocFlow fNew i.succ = T.flow (⟨i.val, h⟩ : Fin T.len).succ := by
  simp [EkTrace.snocFlow, show i.val + 1 ≤ T.len by omega]

lemma EkTrace.snocFlow_succ_eq {N : FlowNetwork V C} (T : EkTrace N) (fNew : Flow N)
    {i : Fin (T.len + 1)} (h : ¬ i.val < T.len) :
    T.snocFlow fNew i.succ = fNew := by
  have hi : i.val = T.len := by omega
  simp [EkTrace.snocFlow, hi]

/-- Extend an Edmonds–Karp trace by one shortest-path augmentation step. -/
def EkTrace.snoc {N : FlowNetwork V C} (T : EkTrace N)
    (P : AugPath N (T.flow (Fin.last T.len))) (hP : P.IsShortest) : EkTrace N where
  len := T.len + 1
  flow := T.snocFlow ((T.flow (Fin.last T.len)).augment P)
  path i :=
    if h : i.val < T.len then
      (T.path ⟨i.val, h⟩).transport (T.snocFlow_castSucc_lt _ h).symm
    else
      P.transport (T.snocFlow_castSucc_eq _ h).symm
  isShortest i := by
    dsimp only
    split_ifs with h
    · exact (AugPath.transport_isShortest _ _).mpr (T.isShortest ⟨i.val, h⟩)
    · exact (AugPath.transport_isShortest _ _).mpr hP
  step i := by
    dsimp only
    split_ifs with h
    · rw [T.snocFlow_succ_lt _ h, Flow.augment_transport]
      exact T.step ⟨i.val, h⟩
    · rw [T.snocFlow_succ_eq _ h, Flow.augment_transport]

/-- Starting from any Edmonds–Karp trace `T`, extending by shortest augmenting paths
terminates in at most `Fintype.card V * N.numEdges - T.len` steps with a maximum flow. -/
theorem exists_maxFlow_from_ekTrace {N : FlowNetwork V C} (T : EkTrace N) :
    ∃ T' : EkTrace N, (T'.flow (Fin.last T'.len)).IsMaxFlow ∧
      T'.len ≤ Fintype.card V * N.numEdges := by
  classical
  let f := T.flow (Fin.last T.len)
  by_cases hreach : N.ResidualReachable f N.t
  · rcases exists_shortest_augPath f hreach with ⟨P, hP⟩
    have hbound1 : (T.snoc P hP).len ≤ Fintype.card V * N.numEdges :=
      edmondsKarp_augmentation_bound (T.snoc P hP)
    exact exists_maxFlow_from_ekTrace (T.snoc P hP)
  · refine ⟨T, ?_, edmondsKarp_augmentation_bound T⟩
    rw [isMaxFlow_iff_isEmpty_augPath]
    refine ⟨fun P => hreach ((nonempty_augPath_iff_reachable f).mp ⟨P⟩)⟩
termination_by Fintype.card V * N.numEdges - T.len
decreasing_by
  have h1 : T.len + 1 ≤ Fintype.card V * N.numEdges := hbound1
  change Fintype.card V * N.numEdges - (T.len + 1) < Fintype.card V * N.numEdges - T.len
  omega

/-- The trivial zero-length Edmonds–Karp trace starting at `Flow.zero N`. -/
def EkTrace.zero (N : FlowNetwork V C) : EkTrace N where
  len := 0
  flow _ := Flow.zero N
  path i := Fin.elim0 i
  isShortest i := Fin.elim0 i
  step i := Fin.elim0 i

/-- **General Max-Flow Min-Cut Theorem (Arbitrary `LinearOrderedAddCommGroup C`)**:
By strongly polynomial termination of Edmonds–Karp (`≤ |V| * |E|` augmentations),
every finite capacitated flow network over ANY `LinearOrderedAddCommGroup C`
(including `ℤ`, `ℚ`, and `ℝ`) admits a maximum flow and a minimum `s-t` cut of equal value. -/
theorem maxFlow_eq_minCut (N : FlowNetwork V C) :
    ∃ (f : Flow N) (K : Cut V N.s N.t),
      f.IsMaxFlow ∧ K.IsMinCut N ∧ f.flowValue = N.cutCapacity K := by
  rcases exists_maxFlow_from_ekTrace (EkTrace.zero N) with ⟨T, hmax, _⟩
  let f := T.flow (Fin.last T.len)
  rcases (isMaxFlow_iff_exists_eq_cutCapacity f).mp hmax with ⟨K, hK⟩
  exact ⟨f, K, hmax, K.isMinCut_of_eq_flowValue f hK, hK⟩

end AugmentationBound

end NetworkFlow
