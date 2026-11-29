import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70467

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.and, [18, 13]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065733 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70467

theorem PEqualNP.Outside.L_meta_70467 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065733 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70467.witness, PEqualNP.Outside.L_meta_70467.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70467.witness_represents⟩
