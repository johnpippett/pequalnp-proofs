import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71892

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.and, [19, 21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560293 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71892

theorem PEqualNP.Outside.L_meta_71892 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560293 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71892.witness, PEqualNP.Outside.L_meta_71892.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71892.witness_represents⟩
