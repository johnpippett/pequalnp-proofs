import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71748

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [21, 19]⟩, ⟨GateOp.or, [11, 23]⟩, ⟨GateOp.and, [22, 24]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495555 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71748

theorem PEqualNP.Outside.L_meta_71748 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495555 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71748.witness, PEqualNP.Outside.L_meta_71748.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71748.witness_represents⟩
