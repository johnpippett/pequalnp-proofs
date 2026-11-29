import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70042

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [18, 2]⟩, ⟨GateOp.and, [19, 17]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706594 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70042

theorem PEqualNP.Outside.L_meta_70042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706594 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70042.witness, PEqualNP.Outside.L_meta_70042.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70042.witness_represents⟩
