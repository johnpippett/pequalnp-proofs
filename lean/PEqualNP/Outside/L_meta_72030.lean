import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72030

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [19, 3]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [17, 21]⟩, ⟨GateOp.or, [22, 20]⟩, ⟨GateOp.or, [23, 16]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607750 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72030

theorem PEqualNP.Outside.L_meta_72030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607750 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72030.witness, PEqualNP.Outside.L_meta_72030.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72030.witness_represents⟩
