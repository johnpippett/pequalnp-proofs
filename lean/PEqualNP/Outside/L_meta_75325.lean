import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75325

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [6, 6]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.not, [26]⟩, ⟨GateOp.and, [19, 27]⟩], 28⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33484527 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75325

theorem PEqualNP.Outside.L_meta_75325 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33484527 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75325.witness, PEqualNP.Outside.L_meta_75325.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75325.witness_represents⟩
