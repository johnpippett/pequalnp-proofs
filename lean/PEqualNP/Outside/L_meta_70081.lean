import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70081

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739458 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70081

theorem PEqualNP.Outside.L_meta_70081 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739458 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70081.witness, PEqualNP.Outside.L_meta_70081.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70081.witness_represents⟩
