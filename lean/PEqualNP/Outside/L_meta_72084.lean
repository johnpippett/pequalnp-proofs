import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72084

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [16, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609863 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72084

theorem PEqualNP.Outside.L_meta_72084 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609863 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72084.witness, PEqualNP.Outside.L_meta_72084.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72084.witness_represents⟩
