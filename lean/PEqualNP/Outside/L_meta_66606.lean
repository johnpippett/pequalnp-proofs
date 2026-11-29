import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66606

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 27]⟩], 29⟩

end PEqualNP.Outside.L_meta_66606

theorem PEqualNP.Outside.L_meta_66606 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7010788759 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66606.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66606.C]
  · decide
  · decide
