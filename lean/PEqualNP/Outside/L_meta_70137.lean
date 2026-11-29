import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70137

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.and, [16, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789127 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70137

theorem PEqualNP.Outside.L_meta_70137 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789127 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70137.witness, PEqualNP.Outside.L_meta_70137.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70137.witness_represents⟩
