import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71826

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [6, 3]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.and, [21, 19]⟩, ⟨GateOp.or, [22, 10]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495854 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71826

theorem PEqualNP.Outside.L_meta_71826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495854 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71826.witness, PEqualNP.Outside.L_meta_71826.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71826.witness_represents⟩
