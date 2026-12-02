import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover

/- Local stash (no PR): oneside 6x6 mask 829702313, size 15. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_meta_76502_size15 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      Monotone2 C ∧
      ReadsBack 12 C ∧
      C.size ≤ 15 ∧
      Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit (829702313 : ℕ) (6 * i.val + j.val)) C := by
  let c : Circuit := ⟨[
    ⟨.or, [6, 10]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [2, 17]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [3, 20]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.or, [16, 22]⟩,
    ⟨.and, [18, 24]⟩,
    ⟨.or, [23, 25]⟩], 26⟩
  refine ⟨c, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, c]
  · decide
  · decide +kernel
