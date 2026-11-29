import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67032

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_67032

theorem PEqualNP.Outside.L_meta_67032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29170211958 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67032.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67032.C]
  · decide
  · decide
