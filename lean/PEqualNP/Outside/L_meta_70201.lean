import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70201

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771040 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70201

theorem PEqualNP.Outside.L_meta_70201 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771040 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70201.witness, PEqualNP.Outside.L_meta_70201.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70201.witness_represents⟩
