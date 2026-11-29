import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67236

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 27]⟩], 29⟩

end PEqualNP.Outside.L_meta_67236

theorem PEqualNP.Outside.L_meta_67236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60573113152 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67236.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67236.C]
  · decide
  · decide
