import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70125

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.and, [16, 17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788064 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70125

theorem PEqualNP.Outside.L_meta_70125 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788064 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70125.witness, PEqualNP.Outside.L_meta_70125.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70125.witness_represents⟩
