import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75100

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.not, [18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006887 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75100

theorem PEqualNP.Outside.L_meta_75100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006887 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75100.witness, PEqualNP.Outside.L_meta_75100.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75100.witness_represents⟩
