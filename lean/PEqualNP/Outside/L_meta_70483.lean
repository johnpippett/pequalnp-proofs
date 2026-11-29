import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70483

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [15, 7]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [17, 11]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096416 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70483

theorem PEqualNP.Outside.L_meta_70483 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096416 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70483.witness, PEqualNP.Outside.L_meta_70483.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70483.witness_represents⟩
