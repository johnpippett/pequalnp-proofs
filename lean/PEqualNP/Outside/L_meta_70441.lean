import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70441

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [15, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030883 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70441

theorem PEqualNP.Outside.L_meta_70441 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030883 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70441.witness, PEqualNP.Outside.L_meta_70441.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70441.witness_represents⟩
