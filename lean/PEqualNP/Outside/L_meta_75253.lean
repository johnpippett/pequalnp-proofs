import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75253

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.or, [19, 22]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213867 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75253

theorem PEqualNP.Outside.L_meta_75253 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213867 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75253.witness, PEqualNP.Outside.L_meta_75253.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75253.witness_represents⟩
