import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72288

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [8, 8]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [19, 9]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [22, 16]⟩, ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.not, [25]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.and, [23, 26]⟩], 28⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72288

theorem PEqualNP.Outside.L_meta_72288 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72288.witness, PEqualNP.Outside.L_meta_72288.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72288.witness_represents⟩
