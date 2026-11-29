import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67982

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_67982

theorem PEqualNP.Outside.L_meta_67982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38053069580 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67982.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67982.C]
  · decide
  · decide
