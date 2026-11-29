import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70141

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 11]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790115 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70141

theorem PEqualNP.Outside.L_meta_70141 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790115 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70141.witness, PEqualNP.Outside.L_meta_70141.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70141.witness_represents⟩
