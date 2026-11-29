import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70132

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789089 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70132

theorem PEqualNP.Outside.L_meta_70132 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789089 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70132.witness, PEqualNP.Outside.L_meta_70132.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70132.witness_represents⟩
