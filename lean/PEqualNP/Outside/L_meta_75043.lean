import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75043

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [4, 4]⟩, ⟨GateOp.and, [6, 6]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [19, 10]⟩, ⟨GateOp.or, [20, 5]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873569 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75043

theorem PEqualNP.Outside.L_meta_75043 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873569 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75043.witness, PEqualNP.Outside.L_meta_75043.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75043.witness_represents⟩
