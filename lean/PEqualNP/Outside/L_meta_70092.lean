import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70092

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.and, [18, 15]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740514 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70092

theorem PEqualNP.Outside.L_meta_70092 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740514 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70092.witness, PEqualNP.Outside.L_meta_70092.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70092.witness_represents⟩
