import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74839

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [8, 8]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.and, [22, 21]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057643 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74839

theorem PEqualNP.Outside.L_meta_74839 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057643 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74839.witness, PEqualNP.Outside.L_meta_74839.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74839.witness_represents⟩
