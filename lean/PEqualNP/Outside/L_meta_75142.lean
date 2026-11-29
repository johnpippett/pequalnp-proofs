import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75142

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072423 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75142

theorem PEqualNP.Outside.L_meta_75142 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072423 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75142.witness, PEqualNP.Outside.L_meta_75142.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75142.witness_represents⟩
