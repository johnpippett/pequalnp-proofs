import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66342

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 27]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 28]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_66342

theorem PEqualNP.Outside.L_meta_66342 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31111093746 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66342.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66342.C]
  · decide
  · decide
