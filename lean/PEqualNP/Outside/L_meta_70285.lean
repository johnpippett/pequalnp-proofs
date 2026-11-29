import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70285

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.and, [17, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951780 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70285

theorem PEqualNP.Outside.L_meta_70285 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951780 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70285.witness, PEqualNP.Outside.L_meta_70285.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70285.witness_represents⟩
