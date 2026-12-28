# Network Flow Theory in Lean 4 (`NetworkFlowFormal`)

A modular Lean 4 formalization of classical network flow theory targeting `mathlib4` (`leanprover/lean4:v4.16.0`, **2,399 LOC** across 6 library modules, **0 `sorry` / `axiom` / `admit`**).

## Modules

| File | LOC | Main Formalized Results |
| :--- | :---: | :--- |
| [`NetworkFlow/Basic.lean`](NetworkFlow/Basic.lean) | 256 | `FlowNetwork`, skew-symmetric `Flow`, `NonnegFlow` equivalence, `Cut`, flow–cut identity, weak duality (`flowValue f ≤ cutCapacity K`) |
| [`NetworkFlow/Residual.lean`](NetworkFlow/Residual.lean) | 353 | Residual capacity graph, augmenting paths, bottleneck augmentation, saturation lemma |
| [`NetworkFlow/FordFulkerson.lean`](NetworkFlow/FordFulkerson.lean) | 242 | Ford–Fulkerson termination & integrality over `ℕ` / `ℤ` / `ℚ` |
| [`NetworkFlow/MaxFlowMinCut.lean`](NetworkFlow/MaxFlowMinCut.lean) | 309 | Max-Flow Min-Cut equivalence (`maxFlow_minCut_tfae`) and exact equality |
| [`NetworkFlow/EdmondsKarp.lean`](NetworkFlow/EdmondsKarp.lean) | 796 | Shortest augmenting paths (BFS distance monotonicity, critical-edge distance jump, $O(|V||E|)$ augmentation bound, Max-Flow Min-Cut over `ℝ`) |
| [`NetworkFlow/Menger.lean`](NetworkFlow/Menger.lean) | 398 | Unit-flow path decomposition and edge-disjoint Menger's theorem (directed & `SimpleGraph`) |
| [`AuditCheck.lean`](AuditCheck.lean) | 24 | `#print axioms` audit across all main theorems + `#lint in NetworkFlow` |

## Building Locally

Requires [elan](https://github.com/leanprover/elan) (which reads `lean-toolchain` = `leanprover/lean4:v4.16.0`):

```bash
lake exe cache get
lake build
lake env lean AuditCheck.lean
```

## License & Attribution
Licensed under Apache-2.0 (compatible with `leanprover-community/mathlib4`).  
**Witness Research** · Founded by Aarav Shah · `witnessresearchlive@gmail.com`
