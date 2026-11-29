import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74797

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [11, 18]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [17, 21]⟩, ⟨GateOp.not, [23]⟩, ⟨GateOp.or, [15, 24]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983914 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74797

theorem PEqualNP.Outside.L_meta_74797 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983914 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74797.witness, PEqualNP.Outside.L_meta_74797.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74797.witness_represents⟩
