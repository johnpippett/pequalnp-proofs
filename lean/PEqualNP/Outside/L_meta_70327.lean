import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70327

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [5, 5]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [4, 5]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14003431 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70327

theorem PEqualNP.Outside.L_meta_70327 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14003431 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70327.witness, PEqualNP.Outside.L_meta_70327.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70327.witness_represents⟩
