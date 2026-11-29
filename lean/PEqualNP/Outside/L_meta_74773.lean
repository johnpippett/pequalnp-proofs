import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74773

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [12, 1]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.and, [10, 18]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983851 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74773

theorem PEqualNP.Outside.L_meta_74773 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983851 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74773.witness, PEqualNP.Outside.L_meta_74773.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74773.witness_represents⟩
