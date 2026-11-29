import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66710

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_66710

theorem PEqualNP.Outside.L_meta_66710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56306129148 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66710.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66710.C]
  · decide
  · decide
