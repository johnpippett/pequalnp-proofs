import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67904

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_67904

theorem PEqualNP.Outside.L_meta_67904 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38547847391 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67904.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67904.C]
  · decide
  · decide
