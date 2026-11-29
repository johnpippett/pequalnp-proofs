import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73591

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [17, 0]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.and, [20, 18]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.and, [23, 16]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755685 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73591

theorem PEqualNP.Outside.L_meta_73591 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755685 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73591.witness, PEqualNP.Outside.L_meta_73591.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73591.witness_represents⟩
