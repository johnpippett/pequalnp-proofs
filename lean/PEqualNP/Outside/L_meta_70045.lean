import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70045

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 14]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706627 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70045

theorem PEqualNP.Outside.L_meta_70045 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706627 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70045.witness, PEqualNP.Outside.L_meta_70045.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70045.witness_represents⟩
