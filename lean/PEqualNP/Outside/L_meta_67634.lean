import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67634

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_67634

theorem PEqualNP.Outside.L_meta_67634 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42520705284 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67634.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67634.C]
  · decide
  · decide
