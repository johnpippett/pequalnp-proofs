import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75037

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [16, 6]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810211 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75037

theorem PEqualNP.Outside.L_meta_75037 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810211 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75037.witness, PEqualNP.Outside.L_meta_75037.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75037.witness_represents⟩
