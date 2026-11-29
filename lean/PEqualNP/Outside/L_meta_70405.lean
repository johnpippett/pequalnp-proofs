import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70405

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [3, 9]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998049 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70405

theorem PEqualNP.Outside.L_meta_70405 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998049 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70405.witness, PEqualNP.Outside.L_meta_70405.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70405.witness_represents⟩
