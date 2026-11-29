import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70378

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.and, [20, 9]⟩, ⟨GateOp.or, [19, 20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15963232 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70378

theorem PEqualNP.Outside.L_meta_70378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15963232 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70378.witness, PEqualNP.Outside.L_meta_70378.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70378.witness_represents⟩
