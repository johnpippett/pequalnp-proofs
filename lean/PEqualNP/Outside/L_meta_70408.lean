import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70408

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [6, 9]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [21, 17]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998115 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70408

theorem PEqualNP.Outside.L_meta_70408 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998115 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70408.witness, PEqualNP.Outside.L_meta_70408.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70408.witness_represents⟩
