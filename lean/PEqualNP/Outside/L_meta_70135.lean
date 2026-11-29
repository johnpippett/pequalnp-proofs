import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70135

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [18, 11]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.and, [5, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789093 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70135

theorem PEqualNP.Outside.L_meta_70135 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789093 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70135.witness, PEqualNP.Outside.L_meta_70135.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70135.witness_represents⟩
