import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74905

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [18, 4]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.and, [22, 17]⟩, ⟨GateOp.or, [23, 16]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080997 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74905

theorem PEqualNP.Outside.L_meta_74905 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080997 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74905.witness, PEqualNP.Outside.L_meta_74905.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74905.witness_represents⟩
