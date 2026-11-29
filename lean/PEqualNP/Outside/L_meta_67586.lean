import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67586

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_67586

theorem PEqualNP.Outside.L_meta_67586 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1775833196 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67586.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67586.C]
  · decide
  · decide
