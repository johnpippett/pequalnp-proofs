import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70153

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [19, 10]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11766816 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70153

theorem PEqualNP.Outside.L_meta_70153 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11766816 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70153.witness, PEqualNP.Outside.L_meta_70153.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70153.witness_represents⟩
