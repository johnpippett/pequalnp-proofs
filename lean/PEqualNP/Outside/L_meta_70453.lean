import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70453

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [9, 6]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [8, 18]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 12]⟩, ⟨GateOp.or, [21, 16]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031970 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70453

theorem PEqualNP.Outside.L_meta_70453 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031970 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70453.witness, PEqualNP.Outside.L_meta_70453.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70453.witness_represents⟩
