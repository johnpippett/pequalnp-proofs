import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75079

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33002595 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75079

theorem PEqualNP.Outside.L_meta_75079 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33002595 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75079.witness, PEqualNP.Outside.L_meta_75079.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75079.witness_represents⟩
