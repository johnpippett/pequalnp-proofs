import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70003

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672834 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70003

theorem PEqualNP.Outside.L_meta_70003 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672834 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70003.witness, PEqualNP.Outside.L_meta_70003.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70003.witness_represents⟩
