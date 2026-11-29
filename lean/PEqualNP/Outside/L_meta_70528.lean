import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70528

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [17, 1]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16225377 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70528

theorem PEqualNP.Outside.L_meta_70528 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16225377 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70528.witness, PEqualNP.Outside.L_meta_70528.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70528.witness_represents⟩
