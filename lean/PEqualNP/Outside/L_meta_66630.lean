import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66630

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 27]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 30]⟩], 32⟩

end PEqualNP.Outside.L_meta_66630

theorem PEqualNP.Outside.L_meta_66630 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54952137962 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66630.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66630.C]
  · decide
  · decide
