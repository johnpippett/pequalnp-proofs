import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70198

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771009 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70198

theorem PEqualNP.Outside.L_meta_70198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771009 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70198.witness, PEqualNP.Outside.L_meta_70198.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70198.witness_represents⟩
