import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68364

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [25, 27]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 29]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 28]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 31]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 33]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [35, 34]⟩], 36⟩

end PEqualNP.Outside.L_meta_68364

theorem PEqualNP.Outside.L_meta_68364 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40230549415 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68364.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_68364.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
