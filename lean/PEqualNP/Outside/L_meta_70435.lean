import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70435

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.and, [20, 9]⟩, ⟨GateOp.and, [1, 1]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030816 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70435

theorem PEqualNP.Outside.L_meta_70435 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030816 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70435.witness, PEqualNP.Outside.L_meta_70435.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70435.witness_represents⟩
