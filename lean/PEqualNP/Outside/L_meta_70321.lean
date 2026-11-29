import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70321

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [17, 0]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.and, [22, 19]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14000358 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70321

theorem PEqualNP.Outside.L_meta_70321 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14000358 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70321.witness, PEqualNP.Outside.L_meta_70321.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70321.witness_represents⟩
