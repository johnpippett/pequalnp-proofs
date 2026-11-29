import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66482

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [27, 28]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 31]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_66482

theorem PEqualNP.Outside.L_meta_66482 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8402758131 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66482.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66482.C]
  · decide
  · decide
