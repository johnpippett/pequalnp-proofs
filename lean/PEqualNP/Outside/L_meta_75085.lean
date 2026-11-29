import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75085

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [14, 4]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [22, 18]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004707 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75085

theorem PEqualNP.Outside.L_meta_75085 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004707 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75085.witness, PEqualNP.Outside.L_meta_75085.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75085.witness_represents⟩
