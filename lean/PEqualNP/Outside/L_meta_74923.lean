import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74923

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [19, 16]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081063 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74923

theorem PEqualNP.Outside.L_meta_74923 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081063 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74923.witness, PEqualNP.Outside.L_meta_74923.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74923.witness_represents⟩
