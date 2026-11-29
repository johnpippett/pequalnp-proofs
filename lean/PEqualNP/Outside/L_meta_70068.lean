import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70068

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [15, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739296 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70068

theorem PEqualNP.Outside.L_meta_70068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739296 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70068.witness, PEqualNP.Outside.L_meta_70068.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70068.witness_represents⟩
