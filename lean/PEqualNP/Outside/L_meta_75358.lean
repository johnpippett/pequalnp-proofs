import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75358

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [14, 6]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541743 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75358

theorem PEqualNP.Outside.L_meta_75358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541743 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75358.witness, PEqualNP.Outside.L_meta_75358.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75358.witness_represents⟩
