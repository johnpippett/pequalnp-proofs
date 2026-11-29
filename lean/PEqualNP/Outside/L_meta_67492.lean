import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67492

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_67492

theorem PEqualNP.Outside.L_meta_67492 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46674624474 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67492.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67492.C]
  · decide
  · decide
