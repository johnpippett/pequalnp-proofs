import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70039

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706561 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70039

theorem PEqualNP.Outside.L_meta_70039 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706561 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70039.witness, PEqualNP.Outside.L_meta_70039.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70039.witness_represents⟩
