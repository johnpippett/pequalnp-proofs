import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75166

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.or, [18, 17]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080679 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75166

theorem PEqualNP.Outside.L_meta_75166 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080679 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75166.witness, PEqualNP.Outside.L_meta_75166.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75166.witness_represents⟩
