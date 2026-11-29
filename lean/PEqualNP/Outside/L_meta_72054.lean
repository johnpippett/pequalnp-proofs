import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72054

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [1, 19]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [18, 22]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609633 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72054

theorem PEqualNP.Outside.L_meta_72054 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609633 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72054.witness, PEqualNP.Outside.L_meta_72054.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72054.witness_represents⟩
