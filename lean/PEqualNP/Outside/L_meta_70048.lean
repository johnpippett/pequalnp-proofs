import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70048

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [8, 18]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706690 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70048

theorem PEqualNP.Outside.L_meta_70048 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706690 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70048.witness, PEqualNP.Outside.L_meta_70048.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70048.witness_represents⟩
