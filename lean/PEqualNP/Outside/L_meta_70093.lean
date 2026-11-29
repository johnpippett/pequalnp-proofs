import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70093

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740515 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70093

theorem PEqualNP.Outside.L_meta_70093 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740515 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70093.witness, PEqualNP.Outside.L_meta_70093.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70093.witness_represents⟩
