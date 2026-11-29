import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69068

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_69068

theorem PEqualNP.Outside.L_meta_69068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64946959826 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69068.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_69068.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
