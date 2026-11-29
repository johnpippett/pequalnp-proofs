import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70396

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [15, 7]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [19, 16]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15994977 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70396

theorem PEqualNP.Outside.L_meta_70396 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15994977 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70396.witness, PEqualNP.Outside.L_meta_70396.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70396.witness_represents⟩
