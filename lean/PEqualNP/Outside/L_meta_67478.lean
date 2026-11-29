import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67478

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 28]⟩], 30⟩

end PEqualNP.Outside.L_meta_67478

theorem PEqualNP.Outside.L_meta_67478 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65982827284 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67478.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67478.C]
  · decide
  · decide
