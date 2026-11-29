import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69070

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 26]⟩], 32⟩

end PEqualNP.Outside.L_meta_69070

theorem PEqualNP.Outside.L_meta_69070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28080100572 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69070.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_69070.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
