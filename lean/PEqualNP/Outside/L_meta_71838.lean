import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71838

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 1]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.and, [18, 14]⟩, ⟨GateOp.or, [5, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497893 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71838

theorem PEqualNP.Outside.L_meta_71838 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497893 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71838.witness, PEqualNP.Outside.L_meta_71838.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71838.witness_represents⟩
