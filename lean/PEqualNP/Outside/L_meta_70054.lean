import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70054

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [16, 5]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706726 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70054

theorem PEqualNP.Outside.L_meta_70054 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706726 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70054.witness, PEqualNP.Outside.L_meta_70054.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70054.witness_represents⟩
