import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70113

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [5, 17]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [20, 12]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787937 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70113

theorem PEqualNP.Outside.L_meta_70113 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787937 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70113.witness, PEqualNP.Outside.L_meta_70113.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70113.witness_represents⟩
