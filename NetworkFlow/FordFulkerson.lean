import NetworkFlow.MaxFlowMinCut
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring

/-!
# Constructive Ford–Fulkerson Termination, Flow Integrality, and Rational Networks

This file proves:
1. **Constructive Ford–Fulkerson Termination (`fordFulkerson`)**: For integer-capacitated
   networks `FlowNetwork V ℤ`, repeated augmentation terminates in at most
   `(N.cutCapacity (Cut.sourceCut N)).toNat` steps, yielding a maximum flow and
   a matching minimum cut (`maxFlow_eq_minCut_int`).
2. **Flow Integrality (`exists_nat_maxFlow`)**: For natural-number capacities `c : V → V → ℕ`,
   there exists a maximum flow taking values in `ℕ` everywhere.
3. **Rational Max-Flow Min-Cut (`maxFlow_eq_minCut_rat`)**: By clearing the common
   denominator `D = ∏ u, ∏ v, (N.cap u v).den`, rational networks reduce to integer networks.
-/

namespace NetworkFlow

open Finset

section IntegerFordFulkerson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct an integer-capacitated flow network from natural-number capacities. -/
def FlowNetwork.ofNatCap (s t : V) (hst : s ≠ t) (c : V → V → ℕ) : FlowNetwork V ℤ where
  s := s
  t := t
  hst := hst
  cap u v := (c u v : ℤ)
  cap_nonneg u v := Int.natCast_nonneg (c u v)

/-- Residual gap to the source cut capacity, used as the well-founded termination measure
for integer Ford–Fulkerson. -/
def ffMeasure (N : FlowNetwork V ℤ) (f : Flow N) : ℕ :=
  (N.cutCapacity (Cut.sourceCut N) - f.flowValue).toNat

lemma ffMeasure_augment_lt (N : FlowNetwork V ℤ) (f : Flow N) (P : AugPath N f) :
    ffMeasure N (f.augment P) < ffMeasure N f := by
  unfold ffMeasure
  have hle1 : f.flowValue ≤ N.cutCapacity (Cut.sourceCut N) :=
    f.flowValue_le_cutCapacity (Cut.sourceCut N)
  have hle2 : (f.augment P).flowValue ≤ N.cutCapacity (Cut.sourceCut N) :=
    (f.augment P).flowValue_le_cutCapacity (Cut.sourceCut N)
  have hpos : 0 < P.bottleneck := P.bottleneck_pos
  have hlt : N.cutCapacity (Cut.sourceCut N) - (f.augment P).flowValue <
      N.cutCapacity (Cut.sourceCut N) - f.flowValue := by
    rw [f.augment_flowValue P]
    exact sub_lt_sub_left (lt_add_of_pos_right f.flowValue hpos) _
  omega

/-- Auxiliary Ford–Fulkerson loop starting from any feasible integer flow `f`,
terminating by well-founded recursion on `ffMeasure N f`. -/
noncomputable def fordFulkersonAux (N : FlowNetwork V ℤ) (f : Flow N) : Flow N := by
  classical
  exact if h : Nonempty (AugPath N f) then
    fordFulkersonAux N (f.augment (Classical.choice h))
  else
    f
termination_by ffMeasure N f
decreasing_by
  exact ffMeasure_augment_lt N f (Classical.choice h)

/-- The flow returned by `fordFulkersonAux` admits no augmenting path. -/
lemma fordFulkersonAux_isEmpty_augPath (N : FlowNetwork V ℤ) (f : Flow N) :
    IsEmpty (AugPath N (fordFulkersonAux N f)) := by
  classical
  unfold fordFulkersonAux
  split_ifs with h
  · exact fordFulkersonAux_isEmpty_augPath N (f.augment (Classical.choice h))
  · exact not_nonempty_iff.mp h
termination_by ffMeasure N f
decreasing_by
  exact ffMeasure_augment_lt N f (Classical.choice h)

/-- The Ford–Fulkerson algorithm on an integer-capacitated flow network, starting from
the zero flow. -/
noncomputable def fordFulkerson (N : FlowNetwork V ℤ) : Flow N :=
  fordFulkersonAux N (Flow.zero N)

/-- `fordFulkerson N` is a maximum flow. -/
theorem fordFulkerson_isMaxFlow (N : FlowNetwork V ℤ) :
    (fordFulkerson N).IsMaxFlow :=
  (isMaxFlow_iff_isEmpty_augPath (fordFulkerson N)).mpr
    (fordFulkersonAux_isEmpty_augPath N (Flow.zero N))

/-- **Max-Flow Min-Cut Theorem (Integer Capacities)**:
Every integer-capacitated network admits a maximum integer flow and a minimum `s-t` cut
with equal value. -/
theorem maxFlow_eq_minCut_int (N : FlowNetwork V ℤ) :
    ∃ (f : Flow N) (K : Cut V N.s N.t),
      f.IsMaxFlow ∧ K.IsMinCut N ∧ f.flowValue = N.cutCapacity K := by
  have hmax : (fordFulkerson N).IsMaxFlow := fordFulkerson_isMaxFlow N
  rcases (isMaxFlow_iff_exists_eq_cutCapacity (fordFulkerson N)).mp hmax with ⟨K, hK⟩
  exact ⟨fordFulkerson N, K, hmax, K.isMinCut_of_eq_flowValue (fordFulkerson N) hK, hK⟩

/-- **Flow Integrality Theorem**:
For any natural-number capacity function `c : V → V → ℕ`, there exists a natural-number
flow `g : V → V → ℕ` respecting `c` and flow conservation whose net value equals the
minimum `s-t` cut capacity. -/
theorem exists_nat_maxFlow (s t : V) (hst : s ≠ t) (c : V → V → ℕ) :
    ∃ (g : V → V → ℕ) (K : Cut V s t),
      (∀ u v, g u v ≤ c u v) ∧
      (∀ v, v ≠ s → v ≠ t → ∑ u : V, g v u = ∑ u : V, g u v) ∧
      ((∑ v : V, (g s v : ℤ)) - ∑ v : V, (g v s : ℤ)) =
        (FlowNetwork.ofNatCap s t hst c).cutCapacity K := by
  let N := FlowNetwork.ofNatCap s t hst c
  rcases maxFlow_eq_minCut_int N with ⟨f, K, _, _, hval⟩
  let fpos := f.toNonnegFlow
  let g : V → V → ℕ := fun u v => (fpos.val u v).toNat
  have hg_cast : ∀ u v, (g u v : ℤ) = fpos.val u v := fun u v =>
    Int.toNat_of_nonneg (fpos.nonneg u v)
  refine ⟨g, K, ?_, ?_, ?_⟩
  · intro u v
    have hle : (g u v : ℤ) ≤ (c u v : ℤ) := by
      rw [hg_cast u v]
      exact fpos.cap_le u v
    exact Int.ofNat_le.mp hle
  · intro v hvs hvt
    have hcons : ∑ u : V, (g v u : ℤ) = ∑ u : V, (g u v : ℤ) := by
      simp_rw [hg_cast]
      exact fpos.conserve v hvs hvt
    have hcast : ((∑ u : V, g v u : ℕ) : ℤ) = ((∑ u : V, g u v : ℕ) : ℤ) := by
      simpa [Nat.cast_sum] using hcons
    exact Int.ofNat.inj hcast
  · simp_rw [hg_cast]
    change fpos.flowValue = N.cutCapacity K
    rw [f.toNonnegFlow_flowValue, hval]

end IntegerFordFulkerson

section RationalFordFulkerson

variable {V : Type*} [Fintype V]

/-- Common denominator of all capacities in a rational flow network. -/
def ratCommonDen (N : FlowNetwork V ℚ) : ℕ :=
  ∏ u : V, ∏ v : V, (N.cap u v).den

lemma ratCommonDen_pos (N : FlowNetwork V ℚ) : 0 < ratCommonDen N := by
  apply Nat.pos_of_ne_zero
  unfold ratCommonDen
  rw [Finset.prod_ne_zero_iff]
  intro u _
  rw [Finset.prod_ne_zero_iff]
  intro v _
  exact (N.cap u v).den_nz

lemma dvd_ratCommonDen (N : FlowNetwork V ℚ) (u v : V) :
    (N.cap u v).den ∣ ratCommonDen N := by
  unfold ratCommonDen
  have h1 : (N.cap u v).den ∣ ∏ w : V, (N.cap u w).den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  have h2 : (∏ w : V, (N.cap u w).den) ∣ ∏ x : V, ∏ w : V, (N.cap x w).den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
  exact h1.trans h2

/-- Integer-scaled capacity `(D * N.cap u v)` as an integer, where `D = ratCommonDen N`. -/
def scaledIntCap (N : FlowNetwork V ℚ) (u v : V) : ℤ :=
  (N.cap u v).num * ((ratCommonDen N / (N.cap u v).den : ℕ) : ℤ)

lemma scaledIntCap_cast (N : FlowNetwork V ℚ) (u v : V) :
    (scaledIntCap N u v : ℚ) = (ratCommonDen N : ℚ) * N.cap u v := by
  unfold scaledIntCap
  have hdvd : (N.cap u v).den ∣ ratCommonDen N := dvd_ratCommonDen N u v
  have hden_ne : ((N.cap u v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (N.cap u v).den_nz
  have hdiv : ((ratCommonDen N / (N.cap u v).den : ℕ) : ℚ) * ((N.cap u v).den : ℚ) =
      (ratCommonDen N : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hnum : (N.cap u v) * ((N.cap u v).den : ℚ) = ((N.cap u v).num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den (N.cap u v)]
    exact div_mul_cancel₀ _ hden_ne
  apply mul_right_cancel₀ hden_ne
  push_cast
  calc
    ((N.cap u v).num : ℚ) * ((ratCommonDen N / (N.cap u v).den : ℕ) : ℚ) * ((N.cap u v).den : ℚ)
        = ((N.cap u v).num : ℚ) * (((ratCommonDen N / (N.cap u v).den : ℕ) : ℚ) * ((N.cap u v).den : ℚ)) := by
          rw [mul_assoc]
    _ = ((N.cap u v).num : ℚ) * (ratCommonDen N : ℚ) := by rw [hdiv]
    _ = (ratCommonDen N : ℚ) * ((N.cap u v).num : ℚ) := by rw [mul_comm]
    _ = (ratCommonDen N : ℚ) * (N.cap u v * ((N.cap u v).den : ℚ)) := by rw [hnum]
    _ = (ratCommonDen N : ℚ) * N.cap u v * ((N.cap u v).den : ℚ) := by rw [mul_assoc]

/-- Integer network obtained by scaling a rational network `N` by `ratCommonDen N`. -/
def scaleRatToInt (N : FlowNetwork V ℚ) : FlowNetwork V ℤ where
  s := N.s
  t := N.t
  hst := N.hst
  cap := scaledIntCap N
  cap_nonneg u v := by
    have hq : (0 : ℚ) ≤ (scaledIntCap N u v : ℚ) := by
      rw [scaledIntCap_cast]
      exact mul_nonneg (Nat.cast_nonneg _) (N.cap_nonneg u v)
    exact_mod_cast hq

/-- **Max-Flow Min-Cut Theorem (Rational Capacities)**:
Every rational-capacitated network admits a maximum rational flow and a minimum `s-t` cut
with equal value (obtained constructively by clearing denominators and running integer
Ford–Fulkerson). -/
theorem maxFlow_eq_minCut_rat [DecidableEq V] (N : FlowNetwork V ℚ) :
    ∃ (f : Flow N) (K : Cut V N.s N.t),
      f.IsMaxFlow ∧ K.IsMinCut N ∧ f.flowValue = N.cutCapacity K := by
  let D : ℚ := (ratCommonDen N : ℚ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (ratCommonDen_pos N)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  rcases maxFlow_eq_minCut_int (scaleRatToInt N) with ⟨fInt, K, _, _, hval⟩
  let fRat : Flow N :=
    { val := fun u v => (fInt.val u v : ℚ) / D
      skew := fun u v => by
        dsimp only
        rw [fInt.skew u v]
        simp [neg_div]
      cap_le := fun u v => by
        dsimp only
        rw [div_le_iff₀ hD_pos]
        have hle : (fInt.val u v : ℚ) ≤ (scaledIntCap N u v : ℚ) := by
          exact_mod_cast fInt.cap_le u v
        rw [scaledIntCap_cast N u v] at hle
        simpa [D, mul_comm] using hle
      conserve := fun v hvs hvt => by
        dsimp only
        rw [← Finset.sum_div]
        have hsum : ∑ u : V, (fInt.val v u : ℚ) = 0 := by
          exact_mod_cast fInt.conserve v hvs hvt
        rw [hsum, zero_div] }
  have hval_rat : fRat.flowValue = N.cutCapacity K := by
    have h1 : fRat.flowValue = (fInt.flowValue : ℚ) / D := by
      simp [Flow.flowValue, fRat, scaleRatToInt, Finset.sum_div]
    have h2 : ((scaleRatToInt N).cutCapacity K : ℚ) = D * N.cutCapacity K := by
      simp only [FlowNetwork.cutCapacity, scaleRatToInt, Int.cast_sum, D]
      simp_rw [scaledIntCap_cast N, ← Finset.mul_sum]
    rw [h1, hval, h2, mul_div_cancel_left₀ _ hD_ne]
  exact ⟨fRat, K, fRat.isMaxFlow_of_eq_cutCapacity K hval_rat,
    K.isMinCut_of_eq_flowValue fRat hval_rat, hval_rat⟩

end RationalFordFulkerson

end NetworkFlow
