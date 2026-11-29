import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70080

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739457 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70080

theorem PEqualNP.Outside.L_meta_70080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739457 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70080.witness, PEqualNP.Outside.L_meta_70080.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70080.witness_represents⟩
