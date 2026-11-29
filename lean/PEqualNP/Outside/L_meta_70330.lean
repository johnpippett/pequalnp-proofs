import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70330

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [17, 0]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [21, 10]⟩, ⟨GateOp.and, [22, 21]⟩, ⟨GateOp.or, [24, 11]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117539 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70330

theorem PEqualNP.Outside.L_meta_70330 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117539 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70330.witness, PEqualNP.Outside.L_meta_70330.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70330.witness_represents⟩
