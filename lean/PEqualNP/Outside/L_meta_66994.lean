import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66994

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 29]⟩], 31⟩

end PEqualNP.Outside.L_meta_66994

theorem PEqualNP.Outside.L_meta_66994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31847744207 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66994.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66994.C]
  · decide
  · decide
